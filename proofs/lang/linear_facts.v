From Coq Require Import Relations Lia Utf8.

From ITree Require Import
  ITree
  ITreeFacts
  Basics.HeterogeneousRelations
  Interp.Recursion
  Eq.Rutt
  Eq.RuttFacts.

From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype.

Require Import
  while
  fexpr_facts
  label
  linear
  linear_sem
  one_varmap
  psem
  psem_facts
  hoare_logic
.

Set SsrOldRewriteGoalsOrder.  (* change Set to Unset when porting the file, then remove the line when requiring MathComp >= 2.6 *)

Notation nify := (addnE, rwR2 (@leP), rwR2 (@andP), rwR1 (@negP)).

Ltac simpl_size :=
  do ?(rewrite !(size_cat, size_rcons) /=);
  rewrite /= ?nify.

Section WITH_PARAMS.

#[local] Existing Instance withsubword.
#[local] Existing Instance do_enforce_defined_variables.

Context
  {asm_op syscall_state : Type}
  {ep : EstateParams syscall_state}
  {spp : SemPexprParams}
  {sip : SemInstrParams asm_op syscall_state}
  {ovm_i : one_varmap_info} {vinfo : veneer_info}
  {lbll: label_layout}
.

Lemma setpc_id ls :
  setpc ls (lpc ls) = ls.
Proof. by case: ls. Qed.

Lemma setpc_lset_estate ls pc scs m vm :
  lset_estate (setpc ls pc) scs m vm
  = setpc (lset_estate ls scs m vm) pc.
Proof. done. Qed.

Lemma lnext_pc_setpc ls n :
  lnext_pc (setpc ls n) = setpc ls n.+1.
Proof. done. Qed.

Lemma setcpc_setpc ls fn n n' :
  setcpc (setpc ls n') fn n = setcpc ls fn n.
Proof. done. Qed.

Lemma lfn_lset_estate ls scs m vm :
  lfn (lset_estate ls scs m vm) = lfn ls.
Proof. done. Qed.


Lemma label_in_lcmd_cat lc1 lc2 :
  label_in_lcmd (lc1 ++ lc2) = label_in_lcmd lc1 ++ label_in_lcmd lc2.
Proof. by rewrite /label_in_lcmd pmap_cat. Qed.

Lemma find_labelE lbl c :
  find_label lbl c =
  if c is i :: c'
  then
    if is_label lbl i
    then ok O
    else Let r := find_label lbl c' in ok r.+1
  else type_error.
Proof.
  case: c => // i c; rewrite /find_label /=.
  case: (is_label lbl i) => //.
  rewrite ltnS.
  by case: ifP.
Qed.

Lemma find_label_cat_hd lbl c1 c2:
  ~~ has (is_label lbl) c1 ->
  find_label lbl (c1 ++ c2)
  = Let pc := find_label lbl c2 in ok (size c1 + pc).
Proof.
  rewrite /find_label find_cat size_cat => /negbTE ->.
  by rewrite ltn_add2l;case:ifP.
Qed.

Definition is_linear_of (lp : lprog) (fn : funname) (lc : lcmd) : Prop :=
  exists2 fd,
    get_fundef (lp_funcs lp) fn = Some fd
    & lfd_body fd = lc.

Lemma label_in_lfundef p fn body (lbl: label) :
  lbl \in label_in_lcmd body ->
  is_linear_of p fn body ->
  (fn, lbl) \in label_in_lprog p.
Proof.
  move=> hin [fd ok_fd ?]; subst body.
  apply/flattenP => /=.
  exists [seq (fn, lbl) | lbl <- label_in_lcmd (lfd_body fd) ];
    last by apply/map_f: hin.
  apply/in_map.
  by exists (fn, fd); first exact: get_fundef_in'.
Qed.

Lemma find_instrE lp ls body :
  is_linear_of lp (lfn ls) body ->
  find_instr lp ls = oseq.onth body (lpc ls).
Proof. by rewrite /find_instr => - [] fd /= -> ->. Qed.

Lemma find_instr_skip' lp fn pre pos :
  is_linear_of lp fn (pre ++ pos) ->
  forall ls n,
    lpc ls = size pre + n ->
    lfn ls = fn ->
    find_instr lp ls = oseq.onth pos n.
Proof.
  move=> h ls n hpc hfn.
  rewrite -hfn in h.
  rewrite (find_instrE h) !oseq.onth_nth map_cat nth_cat size_map.
  by rewrite hpc lt_nm_n sub_nmn.
Qed.

Lemma find_instr_skip lp fn pre pos :
  is_linear_of lp fn (pre ++ pos) ->
  forall ls n,
    lfn ls = fn ->
    find_instr lp (setpc ls (size pre + n)) = oseq.onth pos n.
Proof. by eauto using find_instr_skip'. Qed.

Lemma find_instr_skip0 lp fn pre pos :
  is_linear_of lp fn (pre ++ pos) ->
  forall ls,
    lpc ls = size pre ->
    lfn ls = fn ->
    find_instr lp ls = oseq.onth pos 0.
Proof. rewrite -(addn0 (size pre)). by eauto using find_instr_skip'. Qed.

Lemma eval_jumpE lp fn body :
  is_linear_of lp fn body ->
  forall lbl s,
    eval_jump lp (fn, lbl) s
    = Let pc := find_label lbl body in ok (setcpc s fn pc.+1).
Proof. by case => ? /= -> ->. Qed.

Lemma eval_jumpP lp fn lfd lbl lbl' :
  get_fundef (lp_funcs lp) fn = Some lfd ->
  find_label lbl (lfd_body lfd) = ok lbl' ->
  eval_jump lp (fn, lbl) = fun ls => ok (setcpc ls fn lbl'.+1).
Proof. by rewrite /eval_jump => -> /= ->. Qed.

Section MEM_EQUIV.

Lemma eval_jump_mem_eq lp r s1 s2 :
  eval_jump lp r s1 = ok s2 ->
  lmem s1 = lmem s2.
Proof.
  case: r => fn lbl /=.
  case: get_fundef => [lfd|//] /=.
  by t_xrbindP=> _ _ <- /=.
Qed.

Lemma eval_opn_mem_equiv xs o es s1 s2 :
  eval_opn xs o es s1 = ok s2 ->
  mem_equiv (lmem s1) (lmem s2).
Proof.
  rewrite /eval_opn; t_xrbindP=> ? _ ? _ ? hw <- /=.
  split.
  + exact: write_lexprs_stack_stable hw.
  exact: write_lexprs_validw hw.
Qed.

Lemma eval_instr_mem_equiv lp i s1 s2 :
  eval_instr lp i s1 = ok s2 ->
  mem_equiv (lmem s1) (lmem s2).
Proof.
Opaque eval_jump.
  rewrite /eval_instr.
  case: i => [ii []] /=.
  + by move=> xs o es; apply: rbindP => _ _; apply: eval_opn_mem_equiv.
    + t_xrbindP=> ?? _ [[??]?] /(exec_syscallSs (rscs := _)) heq1.
    t_xrbindP=> ? hw <- /=.
    apply (mem_equiv_trans heq1).
    split.
    + exact: write_lvals_stack_stable hw.
    exact: write_lvals_validw hw.
  + move=> [p|].
    + by t_xrbindP=> _ _ _ _ _ _ _ _ /eval_jump_mem_eq /= <-.
    t_xrbindP=> ??? _ _ _ _ _ w _ ? hw /eval_jump_mem_eq /= <-.
    split.
    + exact: Memory.write_mem_stable hw.
    by move=> ???; rewrite (write_validw_eq hw).
  + by t_xrbindP=> _ _ _ _ _ _ _ _ /eval_jump_mem_eq /= <-.
  + by move=> [<-] /=.
  + by move=> _ _ [<-] /=.
  + by move=> _ /eval_jump_mem_eq /= <-.
  + by t_xrbindP=> _ _ _ _ _ r _ /eval_jump_mem_eq <-.
  + by t_xrbindP=> _ _ _ _ _ _ <- /=.
  t_xrbindP=> ?? b ? _ _.
  case: b.
  + by move=> /eval_jump_mem_eq <-.
  by move=> [<-] /=.
Transparent eval_jump.
Qed.


Lemma lsem1_mem_equiv lp s1 s2 :
  step lp s1 = ok s2 ->
  mem_equiv (lmem s1) (lmem s2).
Proof.
  rewrite /step.
  case: find_instr => [i|//].
  exact: eval_instr_mem_equiv.
Qed.

Lemma lsem_n_0 lp cond s :
  lsem_n lp cond s s.
Proof. by exists 0. Qed.

Lemma lsem_n_eval_lin lp n i s2 s1 s3 c1 c2 fn :
  is_linear_of lp fn (c1 ++ c2) ->
  lfn s1 = fn ->
  lpc s1 = size c1 + n ->
  oseq.onth c2 n = Some i ->
  eval_instr lp i s1 = ok s2 ->
  lsem_n lp (endpc lp fn) s2 s3 ->
  lsem_n lp (endpc lp fn) s1 s3.
Proof.
  move=> hlin hfn hpc hi hev; apply lsem_n_endpc_step => //.
  by rewrite /step (find_instr_skip' hlin hpc) // hi.
Qed.

Lemma lsem_n_eval_lin1 lp n i s1 s2 c1 c2 fn :
  is_linear_of lp fn (c1 ++ c2) ->
  lfn s1 = fn ->
  lpc s1 = size c1 + n ->
  oseq.onth c2 n = Some i ->
  eval_instr lp i s1 = ok s2 ->
  lsem_n lp (endpc lp fn) s1 s2.
Proof.
  move=> hlin hfn hpc hi hev.
  apply: lsem_n_eval_lin hlin hfn hpc hi hev (lsem_n_0 lp (endpc lp fn) s2).
Qed.

Lemma lsem_n_step_end lp fn s2 s1 s3 :
  lsem_n lp (endpc lp fn) s1 s2 ->
  step lp s2 = ok s3 ->
  lsem_n lp (endpc lp fn) s1 s3.
Proof.
  move=> hsem hstep.
  apply: (lsem_n_trans hsem).
  apply (lsem_n_endpc_step hstep).
  apply lsem_n_0.
Qed.

Lemma endpc_untilpc lp fn fd :
  get_fundef (lp_funcs lp) fn = Some fd ->
  endpc lp fn =1 untilpc (fn, size (lfd_body fd)).
Proof.
  rewrite /endpc /untilpc => -> s0; case: eqP.
  + move=> -> /=; case: eqP.
    + by move=> ->; rewrite eqxx.
    by move=> h; symmetry; apply /eqP => /= -[] h1; apply h; rewrite h1.
  by move=> h; symmetry; apply /eqP => -[].
Qed.

Section ITREE.

Context {E E0: Type -> Type} {wE: with_Error E E0} {sD : Declassify_subevent E0}.

Lemma ilsem_mem_equiv lp cond m :
  khoare (iE0 := trivial_invEvent E0) (iEr := invErrT)
    (fun s => mem_equiv m (lmem s))
    (ilsem lp cond)
    (fun s => mem_equiv m (lmem s)).
Proof.
  apply khoare_iter.
  rewrite /while_body => s hmem /=.
  case: ifP => _; last by apply core_logics.lutt_Ret.
  apply core_logics.lutt_bind with (fun s => mem_equiv m (lmem s)); last by move=> *; apply core_logics.lutt_Ret.
  have hres T (r : exec T) (Q : T -> Prop) :
    (forall x, r = ok x -> Q x) ->
    core_logics.lutt (E:=E)
      (preInv (iE0 := trivial_invEvent E0) (iEr := invErrT))
      (postInv (iE0 := trivial_invEvent E0)) Q (iresult r).
  + case: r => [x | e] /= hQ; first by apply core_logics.lutt_Ret; apply hQ.
    apply core_logics.lutt_Vis => //=.
    by rewrite /preInv /= /Subevent.subevent /= /CategoryOps.resum /= /fromErr mid12.
  rewrite /istep; case: next_is_Ldeclassify => [[[[d xs] o] es]|]; last first.
  + by apply hres => s' heq; apply: mem_equiv_trans (lsem1_mem_equiv heq).
  apply core_logics.lutt_bind with PredT; first by apply hres.
  move=> vs _; apply core_logics.lutt_bind with PredT; first by apply hres.
  move=> e _; apply core_logics.lutt_bind with PredT.
  + apply core_logics.lutt_trigger => //.
    by rewrite /preInv -/(subevent_withError wE sD e) subevent_withErrorP.
  by move=> _ _; apply hres => s' heq; apply: mem_equiv_trans (eval_opn_mem_equiv heq).
Qed.

End ITREE.

End MEM_EQUIV.

Lemma sem_fopns_args_cat s lc1 lc2 :
  sem_fopns_args s (lc1 ++ lc2) =
  Let s' := sem_fopns_args s lc1 in sem_fopns_args s' lc2.
Proof. apply foldM_cat. Qed.

Lemma sem_fopn_args_eval_instr ls s' lp a ii :
  sem_fopn_args a (to_estate ls) = ok s' ->
  let: ls' := lnext_pc (lset_estate' ls s') in
  eval_instr lp (li_of_fopn_args ii a) ls = ok ls'.
Proof.
  move: a => [[les op] res].
  rewrite /sem_fopn_args /eval_instr /= /to_estate /=.
  by t_xrbindP=> -> ? -> /= ? -> /= ->.
Qed.

(* An instruction that has an exec semantics is not a declassify. *)
Lemma eval_instr_is_Ldeclassify lp i ls ls' :
  eval_instr lp i ls = ok ls' ->
  is_Ldeclassify i = None.
Proof.
  rewrite /eval_instr /is_Ldeclassify; case: li_i => //= xs o es.
  by case: is_Odeclassify.
Qed.

Lemma lsem_body_weak lp (cond1 cond2:lstate -> bool) s1 s2 :
  (forall s, cond1 s -> cond2 s) ->
  lsem_body lp cond1 s1 = ok (inl s2) -> lsem_body lp cond2 s1 = ok (inl s2).
Proof. by rewrite /lsem_body => /(_ s1); case: cond1 => // ->. Qed.

Lemma lsem_n_weak lp (cond1 cond2:lstate -> bool) s1 s2 :
  (forall s, cond1 s -> cond2 s) ->
  lsem_n lp cond1 s1 s2 -> lsem_n lp cond2 s1 s2.
Proof.
  move=> hcond [n hsem]; exists n.
  elim: n s1 hsem => //= n ih s1.
  have /(_ lp s1) := lsem_body_weak hcond.
  by case: lsem_body => //= -[] // ? /(_ _ erefl) -> /= /ih.
Qed.

Definition pc_between fn pcs pce (s:lstate) :=
  if lfn s == fn then pcs <= lpc s < pce
  else false.

Lemma pc_between_weak fn pcs1 pce1 pcs2 pce2 s :
  pcs2 <= pcs1 -> pce1 <= pce2 ->
  pc_between fn pcs1 pce1 s -> pc_between fn pcs2 pce2 s.
Proof.
  rewrite /pc_between; case: ifP => // _ hs he /andP [] hle hlt.
  by rewrite (leq_trans hs hle) /= (leq_trans hlt he).
Qed.


(* ----------------------------------------------------------------------- *)
(* Some properties about the compilation scheme and mix_ilstep             *)

Context {E E0: Type -> Type} {wE: with_Error E E0} {sD : Declassify_subevent E0}.
Context (lp : lprog).

Lemma mix_ilsteps_0 p1 cond ls : ~~cond ls -> mix_ilsteps p1 cond ls ≅ Ret ls.
Proof. by rewrite /mix_ilsteps while.unfold_while => /negbTE ->; reflexivity. Qed.

Definition pc_between_c fn (P l : lcmd) :=
  pc_between fn (size P) (size P + size l).

Lemma mix_ilsteps_split pcs' pce' pcs pce fn ls :
  pcs <= pcs' -> pce' <= pce ->
  mix_ilsteps lp (pc_between fn pcs pce) ls ≅
  ITree.bind (mix_ilsteps lp (pc_between fn pcs' pce') ls)
       (mix_ilsteps lp (pc_between fn pcs pce)).
Proof.
  move=> h1 h2; apply while.split_while_imp.
  rewrite /pc_between => i.
  case: ifP => // _ /andP [h1' h2'].
  by rewrite (leq_trans h1 h1') (leq_trans h2' h2).
Qed.

Lemma mix_ilsteps_split_c P' Q' P Q fn ls :
  size P <= size P' -> size P' + size Q' <= size P + size Q ->
  mix_ilsteps lp (pc_between_c fn P Q) ls ≅
  ITree.bind (mix_ilsteps lp (pc_between_c fn P' Q') ls)
       (mix_ilsteps lp (pc_between_c fn P Q)).
Proof. by move=> h1 h2; apply mix_ilsteps_split. Qed.

Lemma mix_ilsteps_b0 fn ls pcs pce :
  lfn ls = fn ->
  lpc ls = pce ->
  mix_ilsteps lp (pc_between fn pcs pce) ls ≅ Ret ls.
Proof.
  move=> hfn hpc; apply mix_ilsteps_0.
  rewrite /pc_between hfn hpc eqxx ?nify; lia.
Qed.

Definition is_Lcall i := if i is Lcall _ d then Some d.1 else None.

(* FIXME: move this *)
Lemma onth_nth_size {T: Type} (x0: T) s i :
  i < size s ->
  oseq.onth s i = Some (nth x0 s i).
Proof.
  elim: i s => [ | i ih] [ | x s] //=; apply ih.
Qed.

Notation Lilabel := (linear.Llabel InternalLabel).
Definition dummy_linstr := MkLI dummy_instr_info Lalign.

(* The first step of a run: a declassify emits its event and has the effect of
   its operation; any other instruction has its exec semantics. *)
Lemma step_mix_ilsteps_eq_itree fn P Q pcs pce ls  :
  let: i := nth dummy_linstr Q 0 in
  is_linear_of lp fn (P ++ Q) ->
  lfn ls = fn -> lpc ls = size P ->
  pcs <= size P < pce ->
  0 < size Q ->
  mix_ilsteps lp (pc_between fn pcs pce) ls ≅
  if is_Ldeclassify i is Some (d, xs, o, es) then
    ITree.bind (lexec_declassify d xs o es ls)
      (λ ls2, Tau (mix_ilsteps lp (pc_between fn pcs pce) ls2))
  else
    match eval_instr lp i ls with
    | Ok ls2 =>
      if is_Lcall (li_i i) is Some fn' then
         ITree.bind (trigger_inl1 (mix_to_small_steps.Call fn' ls2))
          (λ ls3, if check_call ls ls3 then Tau (mix_ilsteps lp (pc_between fn pcs pce) ls3)
                  else Exception.throw ErrSemUndef)
      else Tau (mix_ilsteps lp (pc_between fn pcs pce) ls2)
    | Error e => Exception.throw e
    end.
Proof.
  rewrite {1}/mix_ilsteps while.unfold_while => C hfn hpc hsz h0Q.
  have -> : pc_between fn pcs pce ls.
  + by rewrite /pc_between hfn eqxx hpc.
  rewrite {1}/mix_ilstep /istep /next_is_Ldeclassify /is_call /step.
  rewrite (find_instr_skip0 C) => //.
  rewrite (onth_nth_size dummy_linstr) //=.
  case hd: is_Ldeclassify => [[[[d xs] o] es]|].
  + have -> : li_i (nth dummy_linstr Q 0) = Lopn xs o es.
    + move: hd; rewrite /is_Ldeclassify; case: li_i => // ???.
      by case: is_Odeclassify => // ? [_ -> -> ->].
    rewrite bind_bind; apply eqit_bind; first reflexivity.
    by move=> ls2; rewrite bind_ret_l; reflexivity.
  case: eval_instr => [ls2 | e] /=; last by rewrite !bind_throw; reflexivity.
  rewrite bind_ret_l; case: li_i {hd} => /= *;
   try by rewrite bind_ret_l; reflexivity.
  rewrite bind_bind; apply eqit_bind; first reflexivity.
  move=> ?; case: ifP => _.
  + rewrite bind_ret_l; reflexivity.
  rewrite bind_throw; reflexivity.
Qed.

Lemma step_mix_ilsteps fn P Q pcs pce ls  :
  let: i := nth dummy_linstr Q 0 in
  is_linear_of lp fn (P ++ Q) ->
  lfn ls = fn -> lpc ls = size P ->
  pcs <= size P < pce ->
  0 < size Q ->
  mix_ilsteps lp (pc_between fn pcs pce) ls ≈
  if is_Ldeclassify i is Some (d, xs, o, es) then
    ITree.bind (lexec_declassify d xs o es ls)
      (mix_ilsteps lp (pc_between fn pcs pce))
  else
    match eval_instr lp i ls with
    | Ok ls2 =>
      if is_Lcall (li_i i) is Some fn' then
         ITree.bind (trigger_inl1 (mix_to_small_steps.Call fn' ls2))
          (λ ls3, if check_call ls ls3 then mix_ilsteps lp (pc_between fn pcs pce) ls3
                  else Exception.throw ErrSemUndef)
      else mix_ilsteps lp (pc_between fn pcs pce) ls2
    | Error e => Exception.throw e
    end.
Proof.
  move=> C hfn hpc hsz h0Q; rewrite (step_mix_ilsteps_eq_itree C) //=.
  case: is_Ldeclassify => [[[[d xs] o] es]|].
  + apply eqit_bind; first reflexivity.
    by move=> ls2; apply eqit_Tau_l; reflexivity.
  case: eval_instr => [ls' | ?]; last reflexivity.
  case: is_Lcall; last by apply eqit_Tau_l; reflexivity.
  move=> fn'; apply eqit_bind; first reflexivity.
  move=> ls''; case: ifP => _; last reflexivity.
  by apply eqit_Tau_l; reflexivity.
Qed.

(* A sequence of operations that has an exec semantics emits no event. *)
Lemma sem_fopns_args_mix_ilsteps fn P Q ii lc pcs pce ls s' :
  is_linear_of lp fn (P ++ map (li_of_fopn_args ii) lc ++ Q) ->
  lfn ls = fn ->
  lpc ls = size P ->
  pcs = size P ->
  pce = size P + size lc ->
  sem_fopns_args (to_estate ls) lc = ok s' ->
  mix_ilsteps lp (pc_between fn pcs pce) ls ≈ Ret (of_estate s' fn pce).
Proof.
  move=> + ? + ??; subst fn pcs pce.
  elim: lc P ls => /= [ | a lc hrec] P ls.
  + rewrite addn0 => _ <- [<-]; rewrite mix_ilsteps_0.
    + rewrite of_estate_to_estate; reflexivity.
    rewrite /pc_between /= eqxx; simpl_size; lia.
  move=> C hpc; t_xrbindP=> s1 hs1 hs'.
  rewrite (step_mix_ilsteps C) //; last by simpl_size; lia.
  have /= he := sem_fopn_args_eval_instr lp ii hs1.
  rewrite (eval_instr_is_Ldeclassify he) he.
  move: C; rewrite -addSnnS -cat_rcons => C.
  rewrite (mix_ilsteps_split (pcs' := (size P).+1) (pce' := (size P).+1 + size lc)) //.
  have := hrec _ (lnext_pc (lset_estate' ls s1)) C; rewrite size_rcons => -> //=; first last.
  + by case: (s1) hs'.
  + by rewrite hpc.
  rewrite bind_ret_l mix_ilsteps_b0 //; reflexivity.
Qed.

(* A run of a sequence of operations, declassify or not, stops after the last
   one. *)
Lemma fopns_args_mix_ilsteps_end fn P Q ii lc ls :
  let: li := map (li_of_fopn_args ii) lc in
  is_linear_of lp fn (P ++ li ++ Q) ->
  lfn ls = fn ->
  lpc ls = size P ->
  eutt (fun ls1 ls2 => [/\ ls1 = ls2, lfn ls1 = fn & lpc ls1 = size P + size li])
    (mix_ilsteps lp (pc_between_c fn P li) ls)
    (mix_ilsteps lp (pc_between_c fn P li) ls).
Proof.
  rewrite /pc_between_c size_map => + ?; subst fn.
  elim: lc P ls => /= [ | [[xs o] es] lc hrec] P ls C hpc.
  + by rewrite mix_ilsteps_b0 // ?addn0 //; apply eqit_Ret.
  have hnext s1 :
    let: ls1 := lnext_pc (lset_estate' ls s1) in
    eutt (fun ls1 ls2 => [/\ ls1 = ls2, lfn ls1 = lfn ls & lpc ls1 = size P + (size lc).+1])
      (mix_ilsteps lp (pc_between (lfn ls) (size P) (size P + (size lc).+1)) ls1)
      (mix_ilsteps lp (pc_between (lfn ls) (size P) (size P + (size lc).+1)) ls1).
  + move: C; rewrite -addSnnS -cat_rcons => C.
    rewrite (mix_ilsteps_split (pcs' := (size P).+1) (pce' := (size P).+1 + size lc)) //.
    have := hrec _ (lnext_pc (lset_estate' ls s1)) C; rewrite size_rcons /= hpc => /(_ erefl) h.
    apply: eqit_bind' h _ => ls1 _ [<- hfn1 hpc1].
    by rewrite mix_ilsteps_b0 //; apply eqit_Ret.
  rewrite (step_mix_ilsteps C) //; last by simpl_size; lia.
  rewrite /is_Ldeclassify /eval_instr /=.
  set k := mix_ilsteps _ _.
  set post := fun _ _ => _.
  have hopn :
    eutt post
      (ITree.bind (iresult (eval_opn xs o es ls)) k)
      (ITree.bind (iresult (eval_opn xs o es ls)) k).
  + rewrite /eval_opn.
    case: fexpr_sem.sem_rexprs => [vs /= | ?]; last by rewrite bind_throw; apply eqit_Vis => -[].
    case: exec_sopn => [vs' /= | ?]; last by rewrite bind_throw; apply eqit_Vis => -[].
    case: fexpr_sem.write_lexprs => [s' /= | ?]; last by rewrite bind_throw; apply eqit_Vis => -[].
    by rewrite bind_ret_l; apply hnext.
  case: is_Odeclassify => [d|] /=.
  + rewrite /lexec_declassify !bind_bind.
    apply eqit_bind' with eq; first reflexivity.
    move=> vs _ <-; rewrite !bind_bind.
    apply eqit_bind' with eq; first reflexivity.
    move=> e _ <-; rewrite !bind_bind.
    apply eqit_bind' with eq; first reflexivity.
    by move=> _ _ _.
  move: hopn; rewrite /eval_opn.
  by case: (Let _ := fexpr_sem.sem_rexprs _ _ in _) => [ls2 | err] /=; rewrite ?bind_ret_l ?bind_throw.
Qed.

End WITH_PARAMS.
