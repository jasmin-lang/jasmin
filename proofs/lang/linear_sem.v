(* * Semantics of the linear language *)

(* ** Imports and settings *)
From ITree Require Import
     Basics
     ITree
     ITreeFacts
     Events.Exception
     Interp.Recursion
     MonadState.
Import Basics.Monads.

From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat ssralg eqtype.
From Coq Require Import ZArith Utf8.
Import Relations.
Require oseq.
Require Import while it_sems_core psem fexpr fexpr_sem compiler_util label one_varmap linear it_sems_one_varmap mix_to_small_steps.
Require Import xrutt xrutt_facts.

Import Memory.

Local Open Scope seq_scope.

#[local] Existing Instance withsubword.
#[local] Existing Instance do_enforce_defined_variables.

Section SEM.

Context
  {asm_op syscall_state : Type}
  {ep : EstateParams syscall_state}
  {spp : SemPexprParams}
  {sip : SemInstrParams asm_op syscall_state}
  {ovm_i : one_varmap_info}
  {vinfo : veneer_info}
  {lbll: label_layout}
  (P : lprog).

Definition get_label (i : linstr) : option label :=
  if li_i i is Llabel ExternalLabel lbl then Some lbl else None.

Definition label_in_lcmd (body: lcmd) : seq label :=
  pmap get_label body.

Definition label_in_lprog : seq remote_label :=
  [seq (f.1, lbl) | f <- lp_funcs P, lbl <- label_in_lcmd (lfd_body f.2) ].

Notation labels := label_in_lprog.

(* --------------------------------------------------------------------------- *)
(* Semantic                                                                    *)

Record lstate := Lstate
  { lscs : syscall_state_t;
    lmem : mem;
    lvm  : Vm.t;
    lfn : funname;
    lpc  : nat; }.

Definition to_estate (s:lstate) : estate := Estate s.(lscs) s.(lmem) s.(lvm).
Definition of_estate (s:estate) fn pc := Lstate s.(escs) s.(emem) s.(evm) fn pc.
Definition setpc (s:lstate) pc :=  Lstate s.(lscs) s.(lmem) s.(lvm) s.(lfn) pc.
Definition setc (s:lstate) fn := Lstate s.(lscs) s.(lmem) s.(lvm) fn s.(lpc).
Definition setcpc (s:lstate) fn pc := Lstate s.(lscs) s.(lmem) s.(lvm) fn pc.
Definition lset_estate' (ls : lstate) (s : estate) : lstate :=
  Eval hnf in of_estate s ls.(lfn) ls.(lpc).
Definition lset_estate
  (ls : lstate) (scs : syscall_state) (m : mem) (vm : Vm.t) : lstate :=
  Eval hnf in lset_estate' ls {| escs := scs; emem := m; evm := vm; |}.
Definition lset_mem_vm (ls : lstate) (m : mem) (vm : Vm.t) : lstate :=
  Eval hnf in lset_estate ls (lscs ls) m vm.
Definition lset_mem (ls : lstate) (m : mem) : lstate :=
  Eval hnf in lset_mem_vm ls m (lvm ls).
Definition lset_vm (ls : lstate) (vm : Vm.t) : lstate :=
  Eval hnf in lset_mem_vm ls (lmem ls) vm.
Definition lnext_pc (ls : lstate) : lstate :=
  Eval hnf in setpc ls (lpc ls).+1.

Lemma to_estate_of_estate es fn pc:
  to_estate (of_estate es fn pc) = es.
Proof. by case: es. Qed.

Lemma of_estate_to_estate ls :
  of_estate (to_estate ls) (lfn ls) (lpc ls) = ls.
Proof. by case: ls. Qed.


(* The [lsem] relation defines the semantics of a linear command
as the reflexive transitive closure of the [lsem1] relation that
describes the execution of the first instruction.

Therefore, [lsem s] represents all states reachable from [s].
A maximal execution (i.e., terminated without error) is caracterized by the fact that
the reached state has no instruction left to execute.
*)
Definition eval_jump d s :=
  let: (fn, lbl) := d in
  Let body :=
    if get_fundef (lp_funcs P) fn is Some fd then
      ok (lfd_body fd)
    else type_error
  in
  Let pc := find_label lbl body in
  ok (setcpc s fn pc.+1).

Definition find_instr (s:lstate) :=
  let%opt fd := get_fundef (lp_funcs P) s.(lfn) in
  oseq.onth (lfd_body fd) s.(lpc).

Definition get_label_after_pc (s:lstate) :=
  if find_instr (lnext_pc s) is Some i then
    if li_i i is Llabel ExternalLabel l then ok l
    else type_error
  else type_error.

Definition sem_fopn_args (p : fopn_args) (s: estate) :=
  let: (xs,o,es) := p in
  (* a declassify emits an event: it has no exec semantics *)
  Let _ := assert (~~ is_Odeclassify o) ErrSemUndef in
  Let args := sem_rexprs s es in
  Let res := exec_sopn o args in
  write_lexprs xs res s.

Definition sem_fopns_args := foldM sem_fopn_args.

Definition fn_is_export (fn : funname) : bool :=
  if get_fundef P.(lp_funcs) fn is Some fd then fd.(lfd_export) else false.

(* The effect of an operation on the state. *)
Definition eval_opn (xs : lexprs) (o : sopn) (es : rexprs) (s1 : lstate) : exec lstate :=
  let s := to_estate s1 in
  Let args := sem_rexprs s es in
  Let res := exec_sopn o args in
  Let s' := write_lexprs xs res s in
  ok (lnext_pc (lset_estate' s1 s')).

Definition eval_instr (i : linstr) (s1: lstate) : exec lstate :=
  match li_i i with
  | Lopn xs o es =>
    (* a declassify is handled in istep *)
    Let _ := assert (~~ is_Odeclassify o) ErrSemUndef in
    eval_opn xs o es s1
  | Lsyscall o =>
    let sig := syscall_sig o in
    Let ves := get_vars s1.(lvm) sig.(scs_vin) in
    Let: (scs, m, vs) :=
      exec_syscall (semCallParams := sCP_stack) s1.(lscs) s1.(lmem) o ves
    in
    let s :=
      {|
        escs := scs;
        emem := m;
        evm := vm_after_syscall s1.(lvm);
      |}
    in
    Let s' := write_lvals [::] s (to_lvals sig.(scs_vout)) vs in
    ok (lnext_pc (lset_estate' s1 s'))
  | Lcall None d =>
    Let _ := assert (~~ fn_is_export d.1) ErrSemUndef in
    let vrsp := v_var (vid (lp_rsp P)) in
    Let sp := get_var s1.(lvm) vrsp >>= to_pointer in
    let nsp := (sp - wrepr Uptr (wsize_size Uptr))%R in
    Let vm := set_var s1.(lvm) vrsp (Vword nsp) in
    Let lbl := get_label_after_pc s1 in
    Let p := rencode_label labels (lfn s1, lbl) in
    Let m := write s1.(lmem) Aligned nsp p in
    (* The callee is entered through a veneer that destroys [call_kill]; the
       return address has already been recorded (here, in memory), so it
       survives.  See [one_varmap.veneer_info]. *)
    eval_jump d (lset_mem_vm s1 m (kill_vars call_kill vm))
  | Lcall (Some r) d =>
    Let _ := assert (~~ fn_is_export d.1) ErrSemUndef in
    Let lbl := get_label_after_pc s1 in
    Let p := rencode_label labels (lfn s1, lbl) in
    Let vm := set_var s1.(lvm) r (Vword p) in
    (* Same as above; [r] is not in [call_kill], which merge_varmaps checks. *)
    eval_jump d (lset_vm s1 (kill_vars call_kill vm))
  | Lret =>
    let vrsp := v_var (vid (lp_rsp P)) in
    Let sp := get_var s1.(lvm) vrsp >>= to_pointer in
    let nsp := (sp + wrepr Uptr (wsize_size Uptr))%R in
    Let p  := read s1.(lmem) Aligned sp Uptr in
    Let vm := set_var s1.(lvm) vrsp (Vword nsp) in
    Let d := rdecode_label labels p in
    eval_jump d (lset_vm s1 vm)
  | Lalign   => ok (lnext_pc s1)
  | Llabel _ _ => ok (lnext_pc s1)
  | Lgoto d => eval_jump d s1
  | Ligoto e =>
    Let p := sem_rexpr s1.(lmem) s1.(lvm) e >>= to_pointer in
    Let d := rdecode_label labels p in
    eval_jump d s1
  | LstoreLabel x lbl =>
    Let p := rencode_label labels (lfn s1, lbl) in
    Let vm := set_var s1.(lvm) x (Vword p) in
    ok (lnext_pc (lset_vm s1 vm))
  | Lcond e lbl =>
    Let b := sem_fexpr s1.(lvm) e >>= to_bool in
    if b then
      eval_jump (s1.(lfn),lbl) s1
    else ok (lnext_pc s1)
  end.

Definition step (s: lstate) : exec lstate :=
  if find_instr s is Some i then
    eval_instr i s
  else type_error.

Definition ls_export_initial scs m vm fn :=
  {|
    lscs := scs;
    lmem := m;
    lvm := vm;
    lfn := fn;
    lpc := 0;
  |}.

(* ----------------------------------------------------------------- *)
(* ITree based Semantics                                             *)

Definition lsem_body (cond : lstate -> bool) s :=
  if cond s then Let s := step s in ok (inl s)
  else ok (inr s).

Fixpoint lsem_body_n cond n s :=
  match n with
  | 0 => ok (inl s)
  | S n =>
    Let ins := lsem_body cond s in
    match ins with
    | inl s => lsem_body_n cond n s
    | inr s => ok (inr s)
    end
  end.

Lemma lsem_body_n_add cond n m s :
  lsem_body_n cond (n + m) s =
  Let ins := lsem_body_n cond n s in
  match ins with
  | inl s => lsem_body_n cond m s
  | inr s => ok (inr s)
  end.
Proof.
  elim: n s => /= [ | n ih] s.
  + by case: (lsem_body cond s).
  by case: (lsem_body cond s) => // -[].
Qed.

Definition lsem_n cond (s:lstate) (s':lstate) :=
  exists n, lsem_body_n cond n s = ok (inl s').

Lemma lsem_n_trans s2 s1 s3 cond :
  lsem_n cond s1 s2 -> lsem_n cond s2 s3 -> lsem_n cond s1 s3.
Proof.
  move=> [n1 hn1] [n2 hn2]; exists (n1 + n2).
  by rewrite lsem_body_n_add hn1 /=.
Qed.

Lemma lsem_n_step s2 s1 s3 (cond : lstate -> bool) :
  cond s1 ->
  step s1 = ok s2 ->
  lsem_n cond s2 s3 ->
  lsem_n cond s1 s3.
Proof.
  move=> hcont hstep [n hn].
  by exists n.+1; rewrite /= /lsem_body hcont hstep /=.
Qed.

Definition endpc fn s :=
  if fn == lfn s then
    if get_fundef (lp_funcs P) fn is Some fd then lpc s != size (lfd_body fd)
    else false
  else true.

Definition untilpc (pc:funname * nat) s :=
  pc != (lfn s, lpc s).

Lemma lsem_n_endpc_step s2 s1 s3 fn :
  step s1 = ok s2 ->
  lsem_n (endpc fn) s2 s3 ->
  lsem_n (endpc fn) s1 s3.
Proof.
  move=> hstep; apply lsem_n_step => //.
  move: hstep; rewrite /step /find_instr /endpc.
  case: eqP => // ->; case: get_fundef => // fd.
  case heq : oseq.onth => [i|//] _.
  by apply/eqP => h; have := onth_size heq; rewrite h ltnn.
Qed.

Section SMALL_STEP.

Context {E E0} {wE : with_Error E E0} {sD : Declassify_subevent E0}.

Import MonadNotation.
Local Open Scope monad_scope.

(* The declassify arguments of an instruction that is a declassify, with its
   destinations, operation and operands. *)
Definition is_Ldeclassify (i : linstr) :
  option (declassify_args * lexprs * sopn * rexprs) :=
  if li_i i is Lopn xs o es then
    let%opt d := is_Odeclassify o in Some (d, xs, o, es)
  else None.

Definition next_is_Ldeclassify (s : lstate) :
  option (declassify_args * lexprs * sopn * rexprs) :=
  let%opt i := find_instr s in is_Ldeclassify i.

(* A declassify emits its event, computed in the state before the step, then
   has the effect of the operation on the state. *)
Definition lexec_declassify
  (d : declassify_args) (xs : lexprs) (o : sopn) (es : rexprs) (s : lstate) :
  itree E lstate :=
  vs <- iresult (sem_rexprs (to_estate s) es);;
  e <- iresult (event_of_opn d (lmem s) vs);;
  trigger_declassify e;;
  iresult (eval_opn xs o es s).

Definition istep (s: lstate) : itree E lstate :=
  if next_is_Ldeclassify s is Some (d, xs, o, es) then lexec_declassify d xs o es s
  else iresult (step s).

Definition ilsem (cond : lstate -> bool) (s:lstate) :=
  while cond istep s.

Definition ilsem_exportcall (fn: funname) (es:estate) :=
  let s := (ls_export_initial (escs es) (emem es) (evm es) fn) in
  fd <-ioget ErrType (get_fundef P.(lp_funcs) fn);;
  _ <- iresult (assert (lfd_export fd) ErrSemUndef);;
  s' <- ilsem (endpc fn) s;;
  let vm' := s'.(lvm) in
  _ <- iresult (assert (all (fun x => value_eqb (evm es).[x] vm'.[x]) (Sv.elements callee_saved)) ErrSemUndef);;
  Ret (to_estate s').

Lemma step_next_is_Ldeclassify s s' :
  step s = ok s' ->
  next_is_Ldeclassify s = None.
Proof.
  rewrite /step /next_is_Ldeclassify /is_Ldeclassify.
  case: find_instr => [[? []]|] //= xs o es.
  by rewrite /eval_instr /=; case: is_Odeclassify.
Qed.

(* A run of the exec semantics is a run of the ITree semantics. *)
Lemma i_lsem_body cond s r :
  lsem_body cond s = ok r ->
  while_body cond istep s ≅ Ret r.
Proof.
  rewrite /while_body /lsem_body; case: ifP => h /=; last by move=> [<-]; reflexivity.
  t_xrbindP=> s' /[dup] /step_next_is_Ldeclassify hd hs <-.
  by rewrite /istep hd hs bind_ret_l; reflexivity.
Qed.

Lemma i_lsem_body_n cond n s r :
  lsem_body_n cond n.+1 s = ok r ->
  iter_n (while_body cond istep) n s ≈ Ret r.
Proof.
  rewrite /=; elim: n s => /= [ | n hn] s.
  + case h: (lsem_body cond s) => [ins | //] /=.
    rewrite (i_lsem_body h).
    by case: ins {h} => ? [<-]; reflexivity.
  case h: (lsem_body cond s) => [ins | //] /=.
  rewrite (i_lsem_body h) bind_ret_l.
  case: ins {h} => s' /=; last by move=> [<-]; reflexivity.
  by move=> /hn <-; apply/eqit_Tau_l; reflexivity.
Qed.

Lemma unfold_lsem cond s :
  ilsem cond s ≈
    (ins <- while_body cond istep s;;
     match ins with
     | inl s' => ilsem cond s'
     | inr s'  => Ret s'
     end)%itree.
Proof.
  rewrite {1}/ilsem {1}/while unfold_iter.
  apply eqit_bind; first reflexivity.
  move=> [] s'; last reflexivity.
  apply eqit_Tau_l; reflexivity.
Qed.

Lemma lsem_n_ilsem s2 s1 cond :
  lsem_n cond s1 s2 ->
  ilsem cond s1 ≈ ilsem cond s2.
Proof.
  move=> [n]; elim: n s1 => [ | n ih] s1 /=; t_xrbindP.
  + by move=> <-; reflexivity.
  move=> [ s1' | //] hstep /ih <-.
  rewrite unfold_lsem (i_lsem_body hstep) /= bind_ret_l; reflexivity.
Qed.

Lemma eq_ilsem cond1 cond2 s:
  cond1 =1 cond2 ->
  ilsem cond1 s ≈ ilsem cond2 s.
Proof.
  move=> hcond; apply eutt_iter' with eq => //.
  move=> {}s _ <-; rewrite /while_body hcond; reflexivity.
Qed.

End SMALL_STEP.

Section MIX_STEP.

Import MonadNotation.
Local Open Scope monad_scope.

Context {E E0} {wE : with_Error E E0} {sD : Declassify_subevent E0}.

Definition is_call (s : lstate) :=
  if find_instr s is Some i then
    if li_i i is Lcall _ d then Some d.1
    else None
  else None.

Definition check_call (s s'' : lstate) :=
  (lfn s'' == lfn s) && (lpc s'' == (lpc s).+2). (* We jump the call and the label after the call *)

Definition mix_ilstep s :=
  s' <- istep (E:=CallE funname lstate +' E) s;;
  match is_call s with
  | Some fn =>
    s'' <- trigger_inl1 (Call fn s');;
    if check_call s s'' then Ret s''
    else throw ErrSemUndef
  | None => Ret s'
  end.

Definition mix_ilsteps cond s :=
  while cond mix_ilstep s.

Definition in_fn fn s :=
  (fn == s.(lfn)) && endpc fn s.

Definition handle_call_cond fn :=
  if fn_is_export fn then endpc fn else in_fn fn.

Definition handle_call (T : Type) (c : CallE funname lstate T) :=
  match c in (CallE _ _ T0) return (itree (CallE funname lstate +' E) T0) with
  | Call fn s => mix_ilsteps (handle_call_cond fn) s
  end.

(* intepreter of recCall events for functions, giving us the recursive
   semantics of functions *)
Definition mix_ilsem_fun (fn : funname) (ls : lstate) : itree E lstate :=
  mrec handle_call (Call fn ls).

Definition mix_ilsem cond s :=
  interp_mrec handle_call (mix_ilsteps cond s).

Definition mix_ilsem_exportcall (fn: funname) (es:estate) :=
  let s := (ls_export_initial (escs es) (emem es) (evm es) fn) in
  fd <-ioget ErrType (get_fundef P.(lp_funcs) fn);;
  _ <- iresult (assert (lfd_export fd) ErrSemUndef);;
  s' <- mix_ilsem_fun fn s;;
  let vm' := s'.(lvm) in
  _ <- iresult (assert (all (fun x => value_eqb (evm es).[x] vm'.[x]) (Sv.elements callee_saved)) ErrSemUndef);;
  Ret (to_estate s').

Lemma mix_ilsteps_eq cond s : mix_ilsteps cond s ≈ mix_steps istep is_call check_call cond s.
Proof.
  apply eutt_iter' with eq => // {}s _ <-.
  rewrite /while_body; case: ifP => _; last by apply eqit_Ret; constructor.
  apply eutt_clo_bind with eq; last by move=> ? _ <-; apply eqit_Ret; constructor.
  rewrite /mix_ilstep /mix_step.
  apply eutt_clo_bind with eq; last by move=> ? _ <-; reflexivity.
  have hres T (r : exec T) :
    iresult (E := CallE funname lstate +' E) r ≈ translate inr1 (iresult r).
  + rewrite /iresult; case: r => [x | e] /=; first by rewrite translate_ret; reflexivity.
    by rewrite translate_vis; apply eqit_Vis => -[].
  rewrite /istep; case: next_is_Ldeclassify => [[[[d xs] o] es]|]; last by apply hres.
  rewrite /lexec_declassify !translate_bind.
  apply eutt_clo_bind with eq; first by apply hres.
  move=> vs _ <-; rewrite translate_bind; apply eutt_clo_bind with eq; first by apply hres.
  move=> e _ <-; rewrite translate_bind; apply eutt_clo_bind with eq; last by move=> *; apply hres.
  rewrite /trigger_declassify translate_trigger.
  reflexivity.
Qed.

Lemma mix_ilsem_ilsem fn s :
  xrutt.xrutt (core_logics.errcutoff (is_error wE)) core_logics.nocutoff rutt_extras.RPre_eq rutt_extras.RPost_eq
    eq (mix_ilsem (endpc fn) s) (ilsem (endpc fn) s).
Proof.
  have -> : mix_ilsem (endpc fn) s ≈ mix_sem istep handle_call_cond is_call check_call (endpc fn) s.
  + apply Proper_interp_mrec.
    + by move=> _ [] fn' {}s /=; apply mix_ilsteps_eq.
    by apply mix_ilsteps_eq.
  have -> : ilsem (endpc fn) s ≈ ss_sem istep (endpc fn) s by reflexivity.
  apply: mix_sem_ss_sem => {}s; rewrite /istep.
  case h: next_is_Ldeclassify => [[[[d xs] o] es]|].
  + have -> : is_call s = None.
    + by move: h; rewrite /next_is_Ldeclassify /is_call; case: find_instr => // -[? []].
    apply eutt_clo_bind with eq; first reflexivity.
    move=> vs _ <-; apply eutt_clo_bind with eq; first reflexivity.
    move=> e _ <-; apply eutt_clo_bind with eq; first reflexivity.
    move=> _ _ _; case: eval_opn => [s'|err]; last by apply eqit_Vis => -[].
    by apply eqit_Ret.
  clear h; case h: step => [s'|e]; last by apply eqit_Vis => -[].
  apply eqit_Ret; split => //.
  case h': is_call => [fn'|//] s''.
  rewrite /handle_call_cond.
  suff -> : fn_is_export fn' = false.
  - by move=> /andP [/eqP ->]; rewrite /endpc eqxx; case: eqP => [->|].
  move: h' h.
  rewrite /step /is_call /eval_instr.
  by case: find_instr => [[ii [] // [x|] [fn'' lbl]] | //] /= [<-];
    t_xrbindP=> /negPf ->.
Qed.

Lemma unfold_mix_ilsteps cond s :
  mix_ilsteps cond s ≈
    (ins <- while_body cond mix_ilstep s;;
     match ins with
     | inl s' => mix_ilsteps cond s'
     | inr s'  => Ret s'
     end)%itree.
Proof.
  rewrite {1}/mix_ilsteps {1}/while unfold_iter.
  apply eqit_bind; first reflexivity.
  move=> [] s'; last reflexivity.
  apply eqit_Tau_l; reflexivity.
Qed.

Lemma mix_ilsem_exportcall_ilsem_exportcall fn s :
  xrutt.xrutt
    (core_logics.errcutoff (is_error wE)) core_logics.nocutoff
    rutt_extras.RPre_eq rutt_extras.RPost_eq
    eq
    (mix_ilsem_exportcall fn s) (ilsem_exportcall fn s).
Proof.
rewrite /mix_ilsem_exportcall /ilsem_exportcall.
apply (xrutt_bind (RR := (fun fd fd' => fd = fd' /\ get_fundef P.(lp_funcs) fn = Some fd))).
- case: get_fundef => [fd|] /=; first by apply xrutt_Ret.
  apply: xrutt_Vis => //=; by exists erefl.
move=> fd ? [<- ok_fn].
apply: (xrutt_bind (RR := (fun _ _ => lfd_export fd))).
- case: lfd_export => /=; first by apply xrutt_Ret.
  apply: xrutt_Vis => //=; by exists erefl.
move=> [] [] hfn.
apply: (xrutt_bind (RR := eq)); last first.
- move=> s' _ <-; apply: (xrutt_bind (RR := eq)).
  - case: all => /=; first by apply xrutt_Ret.
    apply: xrutt_Vis => //=; by exists erefl.
  by move=> [] [] _; apply xrutt_Ret.
rewrite /mix_ilsem_fun /mrec /= /handle_call_cond /fn_is_export.
rewrite ok_fn hfn.
exact: mix_ilsem_ilsem.
Qed.


End MIX_STEP.

End SEM.

(* Arguments lsem_split_start {_ _ _ _ _ _}. *)

(* [simpl] unfolds [eval_opn]: the exec step of an operation reduces to its
   effect on the state. *)
Arguments eval_opn {_ _ _ _} _ _ _ _ /.
