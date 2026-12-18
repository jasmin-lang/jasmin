From ITree Require Import
  ITree
  ITreeFacts
  Basics.HeterogeneousRelations
  Interp.Recursion
  Eq.Rutt
  Eq.RuttFacts.

From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype.
From mathcomp Require Import fintype finfun ssralg.
From Coq Require Import Relation_Operators.
Require Import
  while
  compiler_util
  psem
  psem_facts
  it_sems_core
  label
  lea_proof
  one_varmap it_sems_one_varmap
  linear
  linear_sem
  linear_facts
  fexpr
  fexpr_sem.
Require Import
  arch_decl
  arch_decl_facts
  arch_extra
  arch_sem
  safety_cond_facts
  sem_params_of_arch_extra.
Require Export asm_gen.
Require Import relational_logic.
Import Utf8.
Import oseq.

Set SsrOldRewriteGoalsOrder.  (* change Set to Unset when porting the file, then remove the line when requiring MathComp >= 2.6 *)

Section ASM_EXTRA.

#[local] Existing Instance withsubword.

Context {syscall_state : Type} {sc_sem : syscall_sem syscall_state}
        `{asm_e : asm_extra} {call_conv: calling_convention}
         {asm_scsem : asm_syscall_sem} {vregs : veneer_regs_info}
         {avs : asm_veneer_sem} {lbll: label_layout}.

(* The registers a veneer destroys are the same on both sides of the
   translation, by construction and not by assumption: [call_kill], the set
   of variables the linear semantics undefines at the entry of an internal
   call, is [veneer_regs] -- the registers the assembly semantics havocs
   there -- mapped through [to_var] (asm_gen.veneer_i).  Nothing else is
   assumed about a veneer. *)
Lemma call_kill_regs_only x :
  Sv.In x call_kill -> exists r : reg, x = to_var r.
Proof. by move=> /sv_of_listP /in_map [r _ ->]; exists r. Qed.

Lemma veneer_kill_outside (m : asmmem) (r : reg) :
  ~~ Sv.mem (to_var r) call_kill ->
  (veneer_kill m).(asm_reg) r = m.(asm_reg) r.
Proof.
  move=> h; apply: veneer_kill_reg_notin; apply: contra h => /InP hin.
  by apply/Sv_memP/sv_of_listP/in_map; exists r.
Qed.

(* -------------------------------------------------------------------- *)
Lemma xreg_of_varI {ii x y} :
  xreg_of_var ii x = ok y →
  match y with
  | Reg r => of_var x = Some r
  | Regx r => of_var x = Some r
  | XReg r => of_var x = Some r
  | _ => False
  end.
Proof.
  rewrite /xreg_of_var.
  case heqxr: (to_xreg x) => [ r | ]; first by move=> [<-].
  case heqrx: (to_reg x) => [ r | ]; first by move=> [<-].
  by case heqr: (to_regx x) => [ r | // ]; move=> [<-].
Qed.

(* -------------------------------------------------------------------- *)
Definition of_rbool (v : rflagv) :=
  if v is Def b then Vbool b else undef_b.

(* -------------------------------------------------------------------- *)
Definition eqflags (m: estate) (rf: rflagmap) : Prop :=
  ∀ (f: rflag), value_uincl (evm m).[to_var f] (of_rbool (rf f)).

Variant disj_rip rip :=
  | Drip of
    (∀ (r:reg_t), to_var r <> rip) &
    (∀ (r:regx_t), to_var r <> rip) &
    (∀ (r:xreg_t), to_var r <> rip) &
    (∀ (f:rflag_t), to_var f <> rip).

Variant lom_eqv rip (m : estate) (lom : asmmem) :=
  | MEqv of
      escs m = asm_scs lom
    & emem m = asm_mem lom
    & (evm m).[rip] = Vword lom.(asm_rip)
    & disj_rip rip
    & (∀ r, value_uincl (evm m).[to_var r] (Vword (asm_reg lom r)))
    & (∀ r, value_uincl (evm m).[to_var r] (Vword (asm_regx lom r)))
    & (∀ r, value_uincl (evm m).[to_var r] (Vword (asm_xreg lom r)))
    & eqflags m (asm_flag lom).

(* -------------------------------------------------------------------- *)
Definition value_of_bool (b: exec bool) : exec value :=
  match b with
  | Ok b => ok (Vbool b)
  | Error ErrAddrUndef => ok undef_b
  | Error e => Error e
  end.

Lemma value_of_bool_bool eb b :
  value_of_bool eb = ok (Vbool b)
  -> eb = ok b.
Proof.
  case: eb.
  - by move=> ? [<-].
  by move=> [].
Qed.

Lemma value_uincl_to_bool_value_of_bool ve ve' eb b :
  value_uincl ve ve'
  -> to_bool ve = ok b
  -> value_of_bool eb = ok ve'
  -> eb = ok b.
Proof.
  move=> hincl hto_bool hof_bool.
  have ? := to_boolI hto_bool; subst ve.
  have ? := value_uinclE hincl; subst ve'.
  exact: value_of_bool_bool hof_bool.
Qed.

(* Equivalent to [value_uincl_to_bool_value_of_bool], but stated as it is used
   in proofs. *)
Lemma value_of_bool_uincl ve eb b :
  to_bool ve = ok b
  -> (exists2 ve', value_of_bool eb = ok ve' & value_uincl ve ve')
  -> eb = ok b.
Proof.
  move=> hto_bool [ve' hof_bool hincl].
  exact: value_uincl_to_bool_value_of_bool hincl hto_bool hof_bool.
Qed.

Lemma value_of_bool_to_bool_of_rbool x :
  value_of_bool (to_bool (of_rbool x)) = ok (of_rbool x).
Proof. by case: x. Qed.

(* -------------------------------------------------------------------- *)
Section WDB.
Context {wdb: enforce_defined_variables}.

Lemma getreg rip r v s xs :
  lom_eqv rip s xs →
  get_var s.(evm) (to_var r) = ok v →
  value_uincl v (Vword (xs.(asm_reg) r)).
Proof. by case => _ _ _ _ eqv _ _ _ /get_varP [-> _ _]. Qed.

Lemma ofgetreg rip x r v s xs :
  lom_eqv rip s xs →
  of_var x = Some r →
  get_var s.(evm) x = ok v →
  value_uincl v (Vword (xs.(asm_reg) r)).
Proof. move=> lom h; have <- := of_varI h; apply: getreg lom. Qed.

(* -------------------------------------------------------------------- *)
Lemma getregx rip r v s xs :
  lom_eqv rip s xs →
  get_var s.(evm) (to_var r) = ok v →
  value_uincl v (Vword (xs.(asm_regx) r)).
Proof. by case => _ _ _ _ _ eqv' _ _ /get_varP [-> _ _]. Qed.

Lemma ofgetregx rip x r v s xs :
  lom_eqv rip s xs →
  of_var x = Some r →
  get_var s.(evm) x = ok v →
  value_uincl v (Vword (xs.(asm_regx) r)).
Proof. move=> lom h; have <- := of_varI h; apply: getregx lom. Qed.

(* -------------------------------------------------------------------- *)
Lemma getxreg rip r v s xs :
  lom_eqv rip s xs →
  get_var (evm s) (to_var r) = ok v →
  value_uincl v (Vword (asm_xreg xs r)).
Proof. by case => _ _ _ _ _ _ eqv _ /get_varP [-> _ _]. Qed.

Lemma ofgetxreg rip x r v s xs :
  lom_eqv rip s xs →
  of_var x = Some r →
  get_var (evm s) x = ok v →
  value_uincl v (Vword (asm_xreg xs r)).
Proof. move=> lom h; have <- := of_varI h; apply: getxreg lom. Qed.

(* -------------------------------------------------------------------- *)

Lemma getflag rip f v s xs :
  lom_eqv rip s xs →
  get_var (evm s) (to_var f) = ok v →
  value_uincl v (of_rbool (asm_flag xs f)).
Proof. by case => _ _ _ _ _ _ _ eqf /get_varP [-> _ _]. Qed.

Lemma xgetflag_ex ii m rf x f v :
  eqflags m rf →
  of_var_e ii x = ok f →
  get_var (evm m) x = ok v →
  value_uincl v (of_rbool (rf f)).
Proof. by move => eqm /of_var_eI <- /get_varP [ -> _ _ ]. Qed.

Corollary xgetflag ii m rf x f v b :
  eqflags m rf →
  of_var_e ii x = ok f →
  get_var (evm m) x = ok v →
  to_bool v = ok b →
  rf f = Def b.
Proof.
move => eqm ok_f ok_v /to_boolI ?; subst v.
by have /value_uinclE := xgetflag_ex eqm ok_f ok_v; case: (rf _) => //= ? [] <-.
Qed.


(* -------------------------------------------------------------------- *)
Lemma lom_rip rip s xs :
  lom_eqv rip s xs →
  get_var (evm s) rip = ok (Vword (asm_rip xs)).
Proof. by rewrite /get_var orbC => -[_ _ -> *] /=. Qed.

End WDB.
(* -------------------------------------------------------------------- *)

Context
  (agparams : asm_gen_params).

Notation assemble_cond := (agp_assemble_cond agparams).
#[local] Existing Instance do_enforce_defined_variables.

Lemma xscale_ok ii z sc :
  scale_of_z ii z = ok sc ->
  wunsigned (word_of_scale sc) = z.
Proof.
  case: z => //.
  case => [ [] | [] | ] //.
  case => //.
  case => //.
  all: move => /ok_inj <-.
  all: rewrite wunsigned_repr_small //.
  all: split => //.
  all: apply: Z.lt_le_trans (wbase_m (wsize_le_U8 Uptr)).
  all: done.
Qed.

Lemma assemble_leaP rip ii sz sz' (w:word sz') lea adr m s:
  (sz ≤ Uptr)%CMP →
  (sz ≤ sz')%CMP →
  lom_eqv rip m s →
  sem_lea sz (evm m) lea = ok (zero_extend sz w) →
  assemble_lea ii lea = ok adr →
  zero_extend sz (decode_reg_addr s adr) = zero_extend sz w.
Proof.
  move=> hsz64 hsz lom hsem; rewrite /assemble_lea.
  t_xrbindP => ob hob oo hoo sc hsc <- /=.
  rewrite /decode_reg_addr /=.
  move: hsem; rewrite /sem_lea.
  apply rbindP => wb hwb; apply rbindP => wo hwo heq.
  have <- := ok_inj heq.
  rewrite !(wadd_zero_extend, wmul_zero_extend) // GRing.addrA.
  congr (_ + _ + _ * _)%R.
  + by rewrite zero_extend_wrepr.
  + case: lea_base hob hwb => /= [vo | [<-] [<-] /=]; last by apply zero_extend0.
    t_xrbindP => r /of_var_eP h <- v /= /(ofgetreg lom h) + h1.
    by have [? [? [-> /word_uincl_truncate h2 /h2 /truncate_wordP []]]] := to_wordI h1.
  + by rewrite -(xscale_ok hsc).
  case: lea_offset hoo hwo => /= [vo | [<-] [<-] /=]; last by apply zero_extend0.
  t_xrbindP => r /of_var_eP h <- v /= /(ofgetreg lom h) + h1.
  by have [? [? [-> /word_uincl_truncate h2 /h2 /truncate_wordP []]]] := to_wordI h1.
Qed.

Lemma assemble_lea_checkedP rip ii sz sz' (w:word sz') pp_fe lea adr m s:
  (sz ≤ Uptr)%CMP →
  (sz ≤ sz')%CMP →
  lom_eqv rip m s →
  sem_lea sz (evm m) lea = ok (zero_extend sz w) →
  assemble_lea_checked ii pp_fe lea = ok adr →
  zero_extend sz (decode_addr s adr) = zero_extend sz w.
Proof.
  move=> hsz64 hsz low hsem; rewrite /assemble_lea_checked.
  t_xrbindP=> {}adr /map_errP ok_adr <- /=.
  exact: (assemble_leaP hsz64 hsz low hsem ok_adr).
Qed.

Lemma addr_of_fexprP rip ii sz sz' (w: word sz') e adr m s:
  (sz ≤ sz')%CMP →
  lom_eqv rip m s →
  sem_fexpr m.(evm) e = ok (Vword w) ->
  addr_of_fexpr rip ii sz e = ok adr ->
  zero_extend sz (decode_addr s adr) = zero_extend sz w.
Proof.
  rewrite /addr_of_fexpr => hsz lom he.
  t_xrbindP => hsz64.
  case heq: mk_lea_rec => [lea | //].
  assert (hsemlea := mk_lea_recP hsz64 hsz heq he).
  case hb: lea_base => [b | ]; last by apply (assemble_lea_checkedP hsz64 hsz lom hsemlea).
  case: eqP => [ | _]; last by apply (assemble_lea_checkedP hsz64 hsz lom hsemlea).
  t_xrbindP => hbrip.
  case ho: lea_offset => [ // | ] _ <- /=.
  move: hsemlea; rewrite /sem_lea ho hb /= hbrip (lom_rip lom) /= truncate_word_le //= => /ok_inj <-.
  by rewrite GRing.mulr0 GRing.addr0 GRing.addrC wadd_zero_extend // zero_extend_wrepr.
Qed.

Lemma addr_of_xpexprP rip m s ii p r vp wp:
  lom_eqv rip m s →
  addr_of_fexpr rip ii Uptr p = ok r ->
  sem_fexpr m.(evm) p = ok vp ->
  to_pointer vp = ok wp ->
  decode_addr s r = (wp)%R.
Proof.
  move => eqm ha hp /to_wordI' [sz' [w' [hle ??]]]. subst vp wp.
  have := addr_of_fexprP hle eqm hp ha.
  by rewrite !zero_extend_u.
Qed.

Definition rip_slice_fexpr (k : rip_imm_kind) (f : fexpr) : fexpr :=
  if k is RipLo16 then flo16 Uptr f else fhi16 Uptr f.

Lemma is_zeroext16E e f : is_zeroext16 e = Some f -> e = flo16 Uptr f.
Proof.
  rewrite /is_zeroext16 /flo16.
  case: e => // o1 e1; case: o1 => // ws1 ws2; case: ws2 => //.
  case: e1 => // o2 g; case: o2 => // ws3 ws4; case: ws3 => //.
  by case: ifP => // /andP [] /eqP -> /eqP -> [<-].
Qed.

Lemma is_shr16E e f :
  is_shr16 e = Some f -> e = Fapp2 (Olsr Uptr) f (fconst U8 16).
Proof.
  rewrite /is_shr16 /fconst.
  case: e => // o1 g1 g2; case: o1 => // ws1.
  case: g2 => // o2 g3; case: o2 => // ws2; case: ws2 => //.
  case: g3 => // z.
  by case: ifP => // /andP [] /eqP -> /Z.eqb_eq -> [<-].
Qed.

Lemma is_rip_sliceE e k f :
  is_rip_slice e = Some (k, f) -> e = Rexpr (rip_slice_fexpr k f).
Proof.
  rewrite /is_rip_slice /rip_slice_fexpr /fhi16.
  case: e => // g; case h1: is_zeroext16 => [g' | //].
  case h2: is_shr16 => [h | ] [<- <-].
  + by rewrite (is_zeroext16E h1) (is_shr16E h2).
  by rewrite (is_zeroext16E h1).
Qed.

Lemma rip_slice_semP vm k f v :
  sem_fexpr vm (rip_slice_fexpr k f) = ok v ->
  exists sz (w : word sz),
    [/\ (Uptr <= sz)%CMP, sem_fexpr vm f = ok (Vword w)
      & v = Vword (rip_imm k (zero_extend Uptr w)) ].
Proof.
  rewrite /rip_slice_fexpr /flo16 /fhi16 /fconst /rip_imm /hi16 /lo16 /=.
  case: k => /=.
  + t_xrbindP => v1 v2 hf; rewrite /sem_sop1 /=.
    t_xrbindP => w hw <- w1 [<-] <-.
    have [sz [w' [hle ? ?]]] := to_wordI' hw; subst v2 w.
    by exists sz, w'; split=> //; rewrite truncate_word_u.
  rewrite /sem_sop2 /sem_sop1 /=; t_xrbindP => v1 v2 v3 hf w hw.
  move=> ?; rewrite truncate_word_u => /ok_inj ? ?; subst.
  move=> ?; rewrite /= truncate_word_u => /ok_inj ? ?; subst.
  move=> ?; rewrite /= truncate_word_u => /ok_inj ? ?; subst.
  have [sz [w' [hle ? ?]]] := to_wordI' hw; subst v3 w.
  by exists sz, w'.
Qed.

Lemma is_rip_sliceP rip ii m s e k f a v :
  lom_eqv rip m s ->
  is_rip_slice e = Some (k, f) ->
  sem_rexpr m.(emem) m.(evm) e = ok v ->
  assemble_rip_imm rip ii k f = ok a ->
  exists2 ofs, a = ImmRip k ofs & v = Vword (rip_imm k (s.(asm_rip) + ofs)).
Proof.
  move=> lom /is_rip_sliceE -> /= /rip_slice_semP [sz [w [hle hf ->]]].
  rewrite /assemble_rip_imm; t_xrbindP => adr hadr.
  case: adr hadr => // ofs hadr [<-].
  exists ofs => //.
  have := addr_of_fexprP hle lom hf hadr.
  by rewrite /decode_addr zero_extend_u => ->.
Qed.

Lemma arg_of_rexpr_mem_norip is_input al rip ii ws e a :
  arg_of_rexpr agparams is_input (AK_mem al) rip ii (lword ws) e = ok a ->
  (if a is ImmRip _ _ then false else true) ->
  is_rip_slice e = None.
Proof.
  rewrite /= /assemble_word_load; case: is_rip_slice => [[k f] | //].
  rewrite /assemble_rip_imm; t_xrbindP => adr _.
  by case: adr => // ? [<-].
Qed.

Variant check_sopn_argI rip ii args e : arg_desc -> ltype -> Prop :=
| CSA_Implicit i ty :
       is_implicit i e
    -> check_sopn_argI (ADImplicit i) ty

| CSA_Explicit is_input k n o a a' ty :
       onth args n = Some a
    -> arg_of_rexpr agparams is_input k rip ii ty e = ok a'
    -> compat_imm ty a a'
    -> check_oreg o a
    -> check_sopn_argI (ADExplicit k n o) ty.

Lemma check_sopn_argP rip ii args e sp :
  check_sopn_arg agparams rip ii args e sp ->
  check_sopn_argI rip ii args e sp.1 sp.2.
Proof.
case: sp => -[i|k n o] ty; first by apply: CSA_Implicit.
rewrite /check_sopn_arg /=; case Enth: onth => [a|] //.
case E: arg_of_rexpr => [a'|] // /andP[??].
by apply: (CSA_Explicit (is_input := true) (a := a) (a' := a')).
Qed.

Lemma var_of_flagP rip m s f v ty vt:
  lom_eqv rip m s
  -> get_var (evm m) (to_var f) = ok v
  -> of_val ty v = ok vt
  -> exists2 v' : value,
      Let b := st_get_rflag s f in ok (Vbool b) = ok v'
      & of_val ty v' = ok vt.
Proof.
  move=> lom h; rewrite /st_get_rflag.
  have [b ?]:= get_varE h; subst v.
  have /value_uinclE <- := getflag lom h.
  move=> /of_valE; case: (asm_flag s f) => //= ?[]? <-; subst => /=; eauto.
Qed.

Lemma var_of_regP rip E m s r v ty vt:
  lom_eqv rip m s
  -> get_var (evm m) (to_var r) = ok v
  -> of_val ty v = ok vt
  -> exists2 v' : value,
      Ok E (Vword ((asm_reg s) r)) = ok v'
      & of_val ty v' = ok vt.
Proof. move=> lom /(getreg lom) hg /(of_value_uincl hg) <-; eauto. Qed.

Lemma var_of_regP_eq rip m s (r:reg_t) v vt:
  lom_eqv rip m s
  -> get_var (evm m) (to_var r) = ok v
  -> to_pointer v = ok vt
  -> asm_reg s r = vt.
Proof.
  move=> lom /(getreg lom) /of_value_uincl h1 /(h1 (cword Uptr)) /=.
  by rewrite truncate_word_u => -[].
Qed.

Lemma is_implicitP i e :
  is_implicit i e →
  ∃ vi, e = Rexpr (Fvar {| v_var := var_of_implicit_arg i ; v_info := vi |}).
Proof. by case: e => //- [] // [] x vi //= /eqP ->; exists vi. Qed.

Section EVAL_ASSEMBLE_COND.

Definition get_rf (rf : rflagmap) (x : rflag) : exec bool :=
  if rf x is Def b then ok b else undef_error.

Definition get_rf_to_bool_of_rbool rf x :
  get_rf rf x = to_bool (of_rbool (rf x)).
Proof.
  rewrite /get_rf. by case: (rf x).
Qed.

Definition assemble_cond_spec :=
  forall ii m rr rf e c v,
    (∀ r, value_uincl (evm m).[to_var r] (Vword (rr r))) ->
    eqflags m rf
    -> agp_assemble_cond agparams ii e = ok c
    -> sem_fexpr m.(evm) e = ok v
    -> exists2 v',
         value_of_bool (eval_cond rr (get_rf rf) c) = ok v' & value_uincl v v'.

Context
  (eval_assemble_cond : assemble_cond_spec).

Lemma check_sopn_arg_sem_eval rip m s ii args e ad ty v vt :
  lom_eqv rip m s
  -> check_sopn_arg agparams rip ii args e (ad,ty)
  -> sem_rexpr m.(emem) m.(evm) e = ok v
  -> of_val (eval_ltype ty) v = ok vt
  -> exists2 v', eval_arg_in_v s args ad ty = ok v'
     & of_val (eval_ltype ty) v' = ok vt.
Proof using eval_assemble_cond.
  move=> eqm /check_sopn_argP /= h.
  case: h vt.
  + move=> i {}ty /is_implicitP[] vi -> vt /=.
    case: i => /= [f | r]; first by apply: var_of_flagP eqm.
    by apply: var_of_regP eqm.
  move=> is_input k n o a a' [ | ws] //= ->.
  + case: e; first by [].
    t_xrbindP => e _ <- c hac <-.
    rewrite /compat_imm orbF => /eqP <- -> /= b hb.
    case: eqm => ???? eqr ?? eqf.
    have [v'] := eval_assemble_cond eqr eqf hac hb.
    rewrite /eval_cond_mem; case: eval_cond => /=;
      last by case=> // [[<-]] /[swap] /to_boolI ->.
    move=> b' [<-] {hb}; case: v => // [b1 | [] //] -> ?.
    by exists b'.
  move=> haw hcomp -> /=.
  case: k haw => /=.
  + case: e; first by [].
    t_xrbindP=> e _ <- adr hadr ? w he /to_wordI' [ws' [w' [hws ? ->]]].
    subst a' v.
    move: hcomp; rewrite /compat_imm orbF => /eqP ?; subst a => /=.
    rewrite (addr_of_fexprP hws eqm he hadr); eexists; first reflexivity.
    by rewrite /= truncate_word_u.
  move=> al'; rewrite /assemble_word_load.
  case hsl: is_rip_slice => [[rk g] | ].
  + (* [e] denotes a half of a global address. *)
    move=> haw vt hv.
    have [ofs ? ?] := is_rip_sliceP eqm hsl hv haw; subst a' v.
    move: hcomp; rewrite /compat_imm orbF => /eqP ?; subst a.
    move=> /truncate_wordP [hle ->].
    eexists; first reflexivity.
    by rewrite /= truncate_word_u.
  clear hsl; case: e => //=.
  + move=> al sz p; t_xrbindP => /eqP <- ok_al' r hr ?; subst a'.
    move: hcomp; rewrite /compat_imm orbF => /eqP <-.
    move=> w1 wp' vp' hp hp' wr hwr <- /= htr.
    have -> := addr_of_xpexprP eqm hr hp hp'.
    by case: eqm => ? <- ??????; rewrite (aligned_le_read ok_al' hwr) /=; eauto.
  case => //.
  + move=> x.
    move=> /xreg_of_varI; case: a' hcomp => // r;
      rewrite /compat_imm orbF => /eqP <- {a} h; have /= <- := of_varI h =>
      w ok_v /to_wordI[? [? [? ok_w]]];
      (eexists; first reflexivity); apply: (word_uincl_truncate _ ok_w); subst.
    + exact: getreg eqm ok_v.
    + exact: getregx eqm ok_v.
    exact: getxreg eqm ok_v.
  case => //= w' [] //= z.
  t_xrbindP => /eqP _ h; move: hcomp; rewrite -h /compat_imm /eval_asm_arg => -/orP [/eqP <- | ].
  + move=> w [] <- /truncate_wordP [hsz ->].
    eexists; first reflexivity.
    by rewrite /to_word truncate_word_u sign_extend_truncate.
  case: a => // sz' w2 /eqP heq2 w [] <- /truncate_wordP [hsz ->].
  eexists; first reflexivity.
  rewrite -heq2.
  by rewrite /to_word truncate_word_u sign_extend_truncate.
Qed.

End EVAL_ASSEMBLE_COND.

(* word_uincl_update_u256 *)
Lemma word_extend_CLEAR sz szo (w : word sz) (old : word szo) :
  word_extend MSB_CLEAR old w = zero_extend szo w.
Proof. by rewrite /word_extend /= /arch_sem.mask_word wandC wand0 wxor0. Qed.

Lemma word_uincl_word_extend sz sz' szo (w: word sz) (w': word sz') fl (old:word szo) :
  (sz' <= szo)%CMP ->
  word_uincl w w' →
  word_uincl w (word_extend fl old w').
Proof.
  move=> hsz' /[dup] /andP[hsz_sz' /eqP ->] h.
  case: fl.
  + (* MSB_CLEAR *)
    rewrite word_extend_CLEAR; apply: (word_uincl_trans h).
    by apply: word_uincl_zero_extR.
  (* MSB_MERGE *)
  have hsz := cmp_le_trans hsz_sz' hsz'.
  apply/andP; split => //; rewrite /word_extend /arch_sem.mask_word.
  rewrite -wxor_zero_extend // -wand_zero_extend //.
  rewrite zero_extend_wshl // zero_extend_idem // wshl_ovf; last first.
  + by apply/leP; case: (sz) (sz') hsz_sz'=> -[].
  + by [].
  by rewrite wandC wand0 wxor0.
Qed.

Lemma word_extend_big sz szo f (w : word sz) (old : word szo) :
  ~(sz <= szo)%CMP ->
  (word_extend f old w) = zero_extend szo w.
Proof.
  move=> h; case: f; first by rewrite word_extend_CLEAR.
  rewrite /word_extend /arch_sem.mask_word wshl_ovf; last first.
  + by apply/leP; case: (sz) (szo) h => -[].
  + by [].
  by rewrite wandC wand0 wxor0.
Qed.

Lemma lom_eqv_write_var f rip s xs (x : var_i) sz (w : word sz) s' r :
  lom_eqv rip s xs
  -> write_var x (Vword w) s = ok s'
  -> to_var r = x
  -> lom_eqv rip s' (mem_write_reg f r w xs).
Proof.
  case => eqscs eqm ok_rip [dr drx dx df] eqr eqrx eqx eqf.
  case: x => x xi /=.
  rewrite /mem_write_reg => /write_varP [-> hdb htr] ?; subst x.
  constructor => //=.
  + by rewrite Vm.setP_neq //; apply /eqP.
  + move=> r'; rewrite Vm.setP /RegMap.set ffunE eq_sym.
    have -> : (to_var r' == to_var r) = (r' == r ::>).
    + by apply/eqtype.inj_eq/inj_to_var.
    case: eqP => [<- /= | hne]; last by apply eqr.
    case: ifPn => hsz /=.
    + by apply word_uincl_word_extend => //; apply cmp_lt_le.
    by rewrite word_extend_big //;apply /negP.
  + move=> r'; rewrite Vm.setP_neq; first by apply eqrx.
    by apply/eqP/to_var_reg_neq_regx.
  + move=> r'; rewrite Vm.setP_neq; first by apply eqx.
    by apply/eqP/to_var_reg_neq_xreg.
  by move=> ?; rewrite Vm.setP_neq.
Qed.

Lemma not_in_call_kill (x : var) :
  (forall r : reg, to_var r <> x) -> ~~ Sv.mem x call_kill.
Proof.
  by move=> hx; apply/negP => /Sv_memP /call_kill_regs_only [r /esym]; apply: hx.
Qed.

Lemma lom_eqv_veneer_kill rip scs m vm xs :
  lom_eqv rip {| escs := scs; emem := m; evm := vm |} xs ->
  lom_eqv rip {| escs := scs; emem := m; evm := kill_vars call_kill vm |} (veneer_kill xs).
Proof.
  case => /= eqscs eqm ok_rip hdisj eqr eqrx eqx eqf.
  case: (hdisj) => dr drx dx df.
  have hflag : forall (f : rflag_t) (r : reg), to_var r <> to_var f by move=> f r [].
  constructor => //=.
  + by rewrite kill_varsE (negbTE (not_in_call_kill dr)) ok_rip.
  + move=> r; rewrite kill_varsE.
    case hmem: (Sv.mem (to_var r) call_kill); last first.
    + by rewrite veneer_kill_outside ?hmem //; apply eqr.
    by apply: value_uincl_undef.
  + move=> r; rewrite kill_varsE.
    have hne : forall r' : reg, to_var r' <> to_var r.
    + by move=> r'; apply: to_var_reg_neq_regx.
    by rewrite (negbTE (not_in_call_kill hne)); apply eqrx.
  + move=> r; rewrite kill_varsE.
    have hne : forall r' : reg, to_var r' <> to_var r.
    + by move=> r'; apply: to_var_reg_neq_xreg.
    by rewrite (negbTE (not_in_call_kill hne)); apply eqx.
  by move=> f; rewrite /= kill_varsE (negbTE (not_in_call_kill (hflag f))); apply eqf.
Qed.

Lemma lom_eqv_write_reg rip msbf r s xs ws ws0 (w : word ws0) :
  lom_eqv rip s xs ->
  (ws0 = ws \/ msbf = MSB_CLEAR) ->
  lom_eqv
    rip
    (with_vm s (evm s).[to_var r <- Vword (zero_extend ws w)])
    (mem_write_reg msbf r w xs).
Proof.
  move=> [hscs h1 hrip hnrip h2 h3 h4 h5] h.
  constructor => //=.

  - rewrite /get_var Vm.setP_neq //. apply/eqP. by move: hnrip => [].

  - move=> r'.
    rewrite /RegMap.set ffunE.
    case: eqP => [-> | hne].
    + rewrite Vm.setP_eq => /=.
      case: h => h;  subst;
        first rewrite zero_extend_u;
        last rewrite word_extend_CLEAR;
        case: ifP => /= hsz.
      * exact: word_uincl_word_extend.
      * by rewrite word_extend_big // hsz.
      * rewrite -(zero_extend_idem _ hsz). exact: (word_uincl_zero_ext _ hsz).
      rewrite zero_extend_idem; first done.
      apply: cmp_lt_le.
      by rewrite -cmp_nle_lt hsz.

    rewrite Vm.setP_neq; first exact: h2.
    apply/eqP => ?.
    apply hne.
    exact: inj_to_var.

  - move=> r'.
    rewrite Vm.setP_neq; first exact: h3.
    rewrite /to_var /= /rtype /=; apply/eqP => -[].
    exact: inj_toI_reg_regx.

  - move=> r'; rewrite Vm.setP_neq //; apply/eqP; apply to_var_reg_neq_xreg.

  by move=> f; rewrite Vm.setP_neq.
Qed.

Lemma compile_lval rip ii msb_flag loargs ad ty (vt:sem_olt ty) m m' s lv1 e1:
  lom_eqv rip m s ->
  check_arg_dest ad ty ->
  write_lexpr lv1 (oto_val vt) m = ok m' ->
  rexpr_of_lexpr lv1 = e1 ->
  check_sopn_dest agparams rip ii loargs e1 (ad, ty) ->
  exists s', mem_write_val msb_flag loargs (ad, ty) (oto_val vt) s = ok s' /\ lom_eqv rip m' s'.
Proof.
  move=> hlom; case:(hlom) => [hscs h1 hrip hnrip h2 h3 h4 h5]; case: ad => [ai _ | k n o]; rewrite /check_sopn_dest /=.
  case: ai => [f | r].
  + case: lv1 => //=; first by move=> ???? <-.
    t_xrbindP => x vm hvm <- <- /is_implicitP[] xi [] ?; subst x.
    case: ty vt hvm => //= vt /set_varP [_ htr ->]; rewrite /mem_write_val /=.
    have -> /= :
      match match vt with Some b => Vbool b | None => undef_b end with
      | Vbool b => ok (Some b)
      | Vundef cbool _ => ok None
      | _ => type_error
      end = ok vt.
    + by case: vt htr.
    eexists; split; first reflexivity.
    constructor => //=.
    + by case:hlom => ? ? hget hd _ _ _; rewrite Vm.setP_neq //; apply/eqP; case: hd.
    1-3: by move=> r; rewrite Vm.setP_neq.
    move=> f'; rewrite /RflagMap.set /= ffunE Vm.setP eq_sym.
    have -> : (to_var f' == to_var f) = (f' == f ::>).
    + by apply/eqtype.inj_eq/inj_to_var.
    case: eqP => [<- | hne] //.
    by move: (vm_truncate_valE htr) => {htr}; case: vt  => [ b | ] [+ ->].
  + case: lv1 => //=; first by move=> ???? <-.
    move=> x hw <- /is_implicitP [] xi [] ?; subst x.
    case: ty vt hw=> //; first by case.
    move=> ws vt hw.
    have /(_ r erefl) := lom_eqv_write_var msb_flag hlom hw.
    rewrite /mem_write_val /= truncate_word_u /=; eauto.
  case heq1: onth => [a | //].
  case heq3: k => [ // | al ].
  case heq2: arg_of_rexpr => [ a' | //] hty hw he1 /andP[] /eqP ? hc; subst a'.
  rewrite /mem_write_val /mem_write_ty.
  case: lv1 hw he1 heq2=> //=; cycle 1.
  + move=> [x xii] hw <-; rewrite /arg_of_rexpr.
    case: ty hty vt hw => //= sz _ vt hw.
    rewrite truncate_word_u /= heq1 hc => /xreg_of_varI {heq1 hc}.
    case: a => // r h; have {h}/=h := of_varI h; subst x.
    + have hw' : write_var {| v_var := to_var r; v_info := xii|} (Vword vt) m = ok m' by done.
      have /(_ r erefl) := lom_eqv_write_var msb_flag hlom hw'; eauto.
    + move: hw; t_xrbindP => vm /set_varP [_ htr ->] <-.
      eexists; split; first reflexivity.
      constructor => //=.
      + by case:hlom => ? ? hget hd _ _ _ _;rewrite Vm.setP_neq //; apply/eqP; case: hd.
      + move=> r'; rewrite Vm.setP_neq //.
        by apply/eqP/nesym/to_var_reg_neq_regx.
      + move=> r'; rewrite Vm.setP /RegMap.set ffunE eq_sym.
        have -> : (to_var r' == to_var r) = (r' == r ::>).
        + by apply/eqtype.inj_eq/inj_to_var.
        case: eqP => [<- /= | hne]; last by apply h3.
        case: ifPn => hsz /=.
        + by apply word_uincl_word_extend => //; apply cmp_lt_le.
        by rewrite word_extend_big //;apply /negP.
      + move=> r'; rewrite Vm.setP_neq //.
        by apply/eqP/to_var_regx_neq_xreg.
      by move=> f; rewrite Vm.setP_neq.
    move: hw; t_xrbindP => vm /set_varP [_ htr ->] <-.
    eexists; split; first reflexivity.
    constructor => //=.
    + by case:hlom => ? ? hget hd _ _ _ _;rewrite Vm.setP_neq //; apply /eqP; case: hd.
    + move=> r'; rewrite Vm.setP_neq //.
      by apply/eqP/nesym/to_var_reg_neq_xreg.
    + move=> r'; rewrite Vm.setP_neq //.
      by apply/eqP/nesym/to_var_regx_neq_xreg.
    + move=> r'; rewrite Vm.setP /RegMap.set ffunE eq_sym.
      have -> : (to_var r' == to_var r) = (r' == r ::>).
      + by apply/eqtype.inj_eq/inj_to_var.
      case: eqP => [<- /= | hne]; last by apply h4.
      case: ifPn => hsz /=.
      + by apply word_uincl_word_extend => //; apply cmp_lt_le.
      by rewrite word_extend_big //;apply /negP.
    by move=> f; rewrite Vm.setP_neq.
  move=> al' sz /= e; t_xrbindP.
  move=> ?? he hofs w hw m1 hm1 ??; subst m' e1.
  case: ty hty vt hw => //= sz' _ vt hw.
  rewrite /assemble_word_load /=; t_xrbindP => /eqP ? hal; subst sz'.
  move: hw; rewrite truncate_word_u => -[?]; subst vt.
  move => adr hadr ?; subst a => /=.
  rewrite /= heq1 hc /= /mem_write_mem -h1.
  have -> := addr_of_xpexprP hlom hadr he hofs.
  rewrite (aligned_le_write hal hm1) /=; eexists; split; first by reflexivity.
  by constructor.
Qed.

Lemma compile_lvals rip ii m lvs m' s loargs
  id_out id_tout (vt:sem_ltuple id_tout) msb_flag:
  size id_out = size id_tout ->
  write_lexprs lvs (list_ltuple vt) m = ok m' ->
  lom_eqv rip m s ->
  check_sopn_dests agparams rip ii loargs lvs (zip id_out id_tout) ->
  all2 check_arg_dest id_out id_tout ->
  exists2 s',
    mem_write_vals msb_flag s loargs id_out id_tout (list_ltuple vt) = ok s' & lom_eqv rip m' s'.
Proof.
  elim : id_out id_tout lvs vt m s.
  + by move=> [] //= []//= _ m s _ [<-] hleq _; exists s.
  move=> ad ads hrec []// ty tys lvs vt m s [] heqs.
  have [vt1 [vtn ->]] /=: exists (vt1: sem_olt ty) (vtn: sem_ltuple tys),
    list_ltuple vt = oto_val vt1 :: list_ltuple vtn.
  + move=>{heqs}; case: tys vt => /=.
    + by move=> vt; exists vt, tt.
    by move=> ty2 tys vt; exists vt.1, vt.2.
  rewrite /write_lvals /=.
  case: lvs => //= lv1 lvs; t_xrbindP => m1 hw1 hwn hlo /=.
  rewrite /check_sopn_dests /= => h /andP [] hca hcall.
  case/andP: h => hce1 hces.
  rewrite /mem_write_vals /=.
  have [s1 [-> /= h2]]:= compile_lval msb_flag hlo hca hw1 erefl hce1.
  exact: (hrec _  _ _ _ _ heqs hwn h2 _ hcall).
Qed.

(* ------------------------------------------------------------------------ *)

Lemma compile_asm_opn_aux (condspec : assemble_cond_spec) rip ii (loargs : seq asm_arg) op m s args lvs xs ys m' :
  let id := instr_desc op in
  let csa := check_sopn_args agparams rip ii loargs args in
  let csd := check_sopn_dests agparams rip ii loargs lvs in
  sem_rexprs m args = ok xs
  -> exec_sopn (Oasm (BaseOp op)) xs = ok ys
  -> write_lexprs lvs ys m = ok m'
  -> csa (zip (id_in id) (id_tin id))
  -> csd (zip (id_out id) (id_tout id))
  -> check_i_args_kinds (id_args_kinds id) loargs
  -> lom_eqv rip m s
  -> exists2 s', exec_instr_op id loargs s = ok s' & lom_eqv rip m' s'.
Proof.
  move=> id ; rewrite /exec_sopn /sopn_sem.
  t_xrbindP => Hxs _ hval <- vt Hvt <-{ys} Hm' Hargs Hdest Hid Hlomeqv.
  rewrite /exec_instr_op /eval_instr_op Hid /=.
  move: hval => /=; rewrite -/id => -> /=.
  move: vt Hvt Hm'; rewrite /sopn_sem /sopn_sem_ /get_instr_desc /= -/id => {Hid}.
  rewrite /semi /= /semi_to_atype_t.
  move: (computational_eq _) (computational_eq _) => e1 e2.
  rewrite <- e1, <- e2; clear e1 e2.
  case: id Hargs Hdest => /= id_valid msb_flag id_tin
   id_in id_tout id_out id_semi_total id_args_kinds id_nargs heqsz
   id_str_jas id_check_dest id_safe id_err id_init id_doit id_pp id_wf id_init_dflt
   Hargs Hdest vt happ Hm'.
  rewrite /id_semi /=.
  case/andP: heqsz => /eqP hsin /eqP hsout.
  move: happ; move: (mk_semi (map ICond id_safe) id_err id_init id_semi_total) => id_semi happ.
  clear id_semi_total id_wf id_init_dflt id_init.
  elim: id_in id_tin hsin id_semi args xs Hargs happ Hxs; rewrite /sem_prod.
  + move=> [] //= _ id_semi [|a1 args] [|v1 vs] //= _ -> _ /=.
    exact: (compile_lvals _ hsout Hm' Hlomeqv Hdest).
  move=> a id_in hrec [] //= ty id_tin [] heqs id_semi [ | arg args] //=
    [ // | v vs];
    rewrite /check_sopn_args /= => /andP[] hcheck1 hcheckn.
  t_xrbindP => vt1 hvt happ v' hv vs' hvs ??; subst v' vs'.
  have [s'] := hrec _ heqs (id_semi vt1) _ _ hcheckn happ hvs.
  have [ v' hev' hv' ]:= check_sopn_arg_sem_eval condspec Hlomeqv hcheck1 hv hvt.
  t_xrbindP => v1 v2 -> vt' /= happ1 ? hmw hlom; subst v1.
  by rewrite hev' /= hv' /= happ1 /=; eauto.
Qed.

(* Converting [extra_op]s into [asm_op]s, assembling them and evaluating
   must be equivalent to computing their semantics. *)
Definition assemble_extra_correct op : Prop :=
  forall rip ii lvs args m xs ys m' s ops ops',
    sem_rexprs m args = ok xs
    -> exec_sopn (Oasm (ExtOp op)) xs = ok ys
    -> write_lexprs lvs ys m = ok m'
    -> to_asm ii op lvs args = ok ops
    -> mapM (assemble_asm_args agparams rip ii) ops = ok ops'
    -> lom_eqv rip m s
    -> exists2 s',
         foldM (fun '(op, args) s => eval_op op args s) s ops' = ok s'
         & lom_eqv rip m' s'.

Record h_asm_gen_params :=
  {
    (* Calling [assemble_cond] and [eval_cond] must respect the semantics
       of the expression.
       That is, if [m] is a state, and [rf] a flag map with matching values,
       assembling and evaluating with [rf] is equivalent to computing the
       semantics with a [m]. *)
    hagp_eval_assemble_cond : assemble_cond_spec;

    hagp_assemble_extra_op : forall op, assemble_extra_correct op;
    hagp_assemble_extra_sz : forall ii op lvs args ops, to_asm ii op lvs args = ok ops -> 0 < size ops
  }.

Context
  (hagparams : h_asm_gen_params).

Lemma compile_asm_opn rip ii (loargs : seq asm_arg) op m s args lvs xs ys m' :
  let id := instr_desc op in
  let csa := check_sopn_args agparams rip ii loargs args in
  let csd := check_sopn_dests agparams rip ii loargs lvs in
  sem_rexprs m args = ok xs
  -> exec_sopn (Oasm (BaseOp op)) xs = ok ys
  -> write_lexprs lvs ys m = ok m'
  -> csa (zip (id_in id) (id_tin id))
  -> csd (zip (id_out id) (id_tout id))
  -> check_i_args_kinds (id_args_kinds id) loargs
  -> lom_eqv rip m s
  -> exists2 s', exec_instr_op id loargs s = ok s' & lom_eqv rip m' s'.
Proof using hagparams. apply (compile_asm_opn_aux (hagp_eval_assemble_cond hagparams)). Qed.

Lemma app_sopn_apply_lprod T1 T2 tys (f : T1 -> T2) g vs :
  app_sopn tys (apply_lprod (rmap f) g) vs = rmap f (app_sopn tys g vs).
Proof. elim: tys vs g => [ | ty tys hrec] [ | v vs] //= g; case: of_val => //=. Qed.

Definition check_not_mem_args_kinds (d : arg_desc) (cond : args_kinds) :=
  match d with
  | ADExplicit _ i _ =>
    match onth cond i with
    | Some c => all is_not_CAmem c
    | _ => true
    end
  | _ => true
  end.

Definition check_not_mem_i_args_kinds (cond : i_args_kinds) (d : arg_desc) :=
  all (check_not_mem_args_kinds d) cond.

Definition check_not_mem (cond : i_args_kinds) (d : seq arg_desc) :=
  all (check_not_mem_i_args_kinds cond) d.

Lemma exclude_mem_args_kinds_subseq d cond' :
  all2 subseq (exclude_mem_args_kinds d cond') cond'.
Proof.
  rewrite /exclude_mem_args_kinds.
  case: d => [_|_ i _].
  + by apply all2_refl.
  rewrite all2E size_mapi eq_refl /=.
  apply /(all_nthP ([::],[::])) => k /=.
  rewrite size_zip size_mapi minnn => hk.
  rewrite nth_zip ?size_mapi // (nth_mapi [::]) //=.
  case: eq_op => //.
  by apply filter_subseq.
Qed.

Lemma exclude_mem_args_kinds_check d cond' :
  check_not_mem_args_kinds d (exclude_mem_args_kinds d cond').
Proof.
  rewrite /check_not_mem_args_kinds /exclude_mem_args_kinds.
  case: d => // _ i _.
  case heq: onth => [c|//].
  move /(onthP [::]) : heq => /andP [].
  rewrite size_mapi => hsize.
  rewrite (nth_mapi [::]) // eq_refl.
  move=> /eqP <-.
  by apply filter_all.
Qed.

Lemma exclude_mem_i_args_kinds_subseq d cond' :
  all2 (all2 subseq) (exclude_mem_i_args_kinds d cond') cond'.
Proof.
  elim: cond' => //= c cond' ih.
  apply /andP; split=> //.
  by apply exclude_mem_args_kinds_subseq.
Qed.

Lemma exclude_mem_i_args_kinds_check d cond' :
  check_not_mem_i_args_kinds (exclude_mem_i_args_kinds d cond') d.
Proof.
  elim: cond' => //= c cond' ih.
  apply /andP; split=> //.
  by apply exclude_mem_args_kinds_check.
Qed.

Lemma check_not_mem_args_kinds_subseq cond1 cond2 d :
  all2 subseq cond1 cond2 ->
  check_not_mem_args_kinds d cond2 ->
  check_not_mem_args_kinds d cond1.
Proof.
  case: d => // _ i _ /=.
  rewrite all2E => /andP [/eqP hsize hsubseq].
  move: hsubseq => /all_nthP -/(_ ([::], [::])) /= hsubseq.
  case heq2: onth => [c2|].
  + move=> hnmem2.
    move: heq2 => /onthP -/(_ [::]) /andP [hi /eqP hnth2].
    rewrite (onth_nth_size [::]) ?hsize //.
    apply: subseq_all hnmem2.
    rewrite -hnth2.
    move: (hsubseq i).
    rewrite size_zip hsize minnn => /(_ hi) /=.
    by rewrite nth_zip.
  case heq1: onth => //.
  move: heq1 => /(onthP [::]) /andP [hi _].
  rewrite hsize in hi.
  by rewrite (onth_nth_size [::] hi) in heq2.
Qed.

Lemma check_not_mem_i_args_kinds_subseq cond1 cond2 d :
  all2 (all2 subseq) cond1 cond2 ->
  check_not_mem_i_args_kinds cond2 d ->
  check_not_mem_i_args_kinds cond1 d.
Proof.
  elim/list_all2_ind {cond1 cond2} => // c1 cond1 c2 cond2 hall2 _ ih /=.
  move=> /andP [hcheck /ih{}ih].
  apply /andP; split=> //.
  by apply: check_not_mem_args_kinds_subseq hcheck.
Qed.

Lemma exclude_mem_aux_subseq cond' ds :
  all2 (all2 subseq) (exclude_mem_aux cond' ds) cond'.
Proof.
  elim: ds cond' => /=.
  + by apply /all2_refl /all2_refl.
  move=> d ds ih cond'.
  apply: (all2_trans (all2_trans (@subseq_trans _)) (ih _)).
  by apply exclude_mem_i_args_kinds_subseq.
Qed.

Lemma exclude_mem_aux_check cond' ds :
  check_not_mem (exclude_mem_aux cond' ds) ds.
Proof.
  elim: ds cond' => //= d ds ih cond'.
  apply /andP; split=> //.
  apply (check_not_mem_i_args_kinds_subseq (exclude_mem_aux_subseq _ _)).
  by apply exclude_mem_i_args_kinds_check.
Qed.

Lemma exclude_mem_check cond' ds :
  check_not_mem (exclude_mem cond' ds) ds.
Proof.
  apply: sub_all (exclude_mem_aux_check cond' ds).
  move=> d.
  by apply: (subseq_all (filter_subseq _ _)).
Qed.

Definition is_not_Addr (a : asm_arg) :=
  match a with
  | Addr _ => false
  | _ => true
  end.

Definition check_not_addr1 (args : asm_args) (d:arg_desc) :=
  match d with
  | ADExplicit _ i _ =>
    match onth args i with
    | Some a => is_not_Addr a
    | _ => true
    end
  | _ => true
  end.

Definition check_not_addr (id_out : seq arg_desc) (args : asm_args) :=
  all (check_not_addr1 args) id_out.

Lemma check_arg_kind_not_Addr a c :
  check_arg_kind a c ->
  is_not_CAmem c ->
  is_not_Addr a.
Proof. by case: a; case: c. Qed.

Lemma check_arg_kinds_subseq cond1 cond2 a :
  subseq cond1 cond2 ->
  check_arg_kinds a cond1 ->
  check_arg_kinds a cond2.
Proof. by apply subseq_has. Qed.

Lemma check_arg_kinds_not_Addr a cond' :
  check_arg_kinds a cond' ->
  all is_not_CAmem cond' ->
  is_not_Addr a.
Proof.
  elim: cond' => //= c cond' ih /orP [].
  + by move=> /check_arg_kind_not_Addr h /andP [/h ? _].
  by move=> /ih{}ih /andP [_ /ih].
Qed.

Lemma check_args_kinds_subseq cond1 cond2 args :
  all2 subseq cond1 cond2 ->
  check_args_kinds args cond1 ->
  check_args_kinds args cond2.
Proof.
  elim: cond1 cond2 args; first by case.
  move=> c1 cond1 ih [//|c2 cond2] [//|a args] /= /andP [hsub /ih{}ih] /andP [hcheck /ih{}ih].
  apply /andP; split =>//.
  by apply (check_arg_kinds_subseq hsub).
Qed.

(* [Imm (wrepr U8 0)] is just used as a default [asm_arg] value. *)
Lemma check_args_kinds_not_addr1 args cond' d :
  check_args_kinds args cond' ->
  check_not_mem_args_kinds d cond' ->
  check_not_addr1 args d.
Proof.
  case: d => //= _ i _.
  rewrite /check_args_kinds all2E => /andP [/eqP hsize hnth].
  case heqc: onth => [c|]; last first.
  + move=> _.
    case heqa: onth => [a|//].
    move /(onthP (Imm (wrepr U8 0))) : heqa => /andP [hi _].
    by move: heqc; rewrite (onth_nth_size [::]) // -hsize.
  move /(onthP [::]) : heqc => /andP [hi /eqP hnthc].
  move /all_nthP : hnth => /(_ (Imm (wrepr U8 0), [::]) i) /=.
  rewrite size_zip hsize minnn nth_zip //= hnthc => /(_ hi).
  rewrite (onth_nth_size (Imm (wrepr U8 0))) ?hsize //.
  by apply check_arg_kinds_not_Addr.
Qed.

Lemma check_i_args_kinds_subseq cond1 cond2 args :
  all2 (all2 subseq) cond1 cond2 ->
  check_i_args_kinds cond1 args ->
  check_i_args_kinds cond2 args.
Proof.
  rewrite all2E => /andP [/eqP hsize hnth].
  move=> /(has_nthP [::]) [i hi hcheck].
  apply /(has_nthP [::]).
  exists i; first by rewrite -hsize.
  move /(all_nthP ([::],[::])) : hnth => /(_ i) /=.
  rewrite size_zip -hsize minnn nth_zip //= => /(_ hi) hall2.
  by apply (check_args_kinds_subseq hall2 hcheck).
Qed.

Lemma check_i_args_kinds_not_addr1 cond' args d :
  check_i_args_kinds cond' args ->
  check_not_mem_i_args_kinds cond' d ->
  check_not_addr1 args d.
Proof.
  rewrite /check_i_args_kinds /check_not_mem_i_args_kinds.
  move=> /hasP /= [c hin hcheck].
  move=> /allP -/(_ c hin).
  by apply check_args_kinds_not_addr1.
Qed.

Lemma check_i_args_kinds_not_addr cond' args ds :
  check_i_args_kinds cond' args ->
  check_not_mem cond' ds ->
  check_not_addr ds args.
Proof.
  move=> hcheck.
  elim: ds => //= d ds ih /andP [hnmem /ih{}ih].
  apply /andP; split=> //.
  by apply (check_i_args_kinds_not_addr1 hcheck hnmem).
Qed.

Lemma exclude_mem_correct args_kinds out asm_args:
  check_i_args_kinds (exclude_mem args_kinds out) asm_args ->
  check_i_args_kinds args_kinds asm_args /\ check_not_addr out asm_args.
Proof.
  move=> hcheck.
  split.
  + apply: (check_i_args_kinds_subseq (exclude_mem_aux_subseq args_kinds out)).
    by apply (subseq_has (filter_subseq _ _) hcheck).
  apply (check_i_args_kinds_not_addr hcheck).
  by apply exclude_mem_check.
Qed.

Lemma check_not_addr1_write asm_args ad ws ty (v: sem_olt ty) s :
  check_not_addr1 asm_args ad ->
  mem_write_val MSB_CLEAR asm_args (ad, extend_size ws ty)
       (oto_val (wextend_size ws v)) s =
  mem_write_val MSB_CLEAR asm_args (ad, ty) (oto_val v) s.
Proof.
  case: ty v => // ws' v; rewrite /extend_size /wextend_size.
  case heq: (ws' ≤ ws)%CMP => //=.
  rewrite /mem_write_val /= !truncate_word_u /=.
  case: ad => //= [[] // r _| k n or].
  + by rewrite /= /mem_write_reg !word_extend_CLEAR zero_extend_cut.
  case: onth => // -[] // r _; case: check_oreg => //=.
  + by rewrite /mem_write_reg !word_extend_CLEAR zero_extend_cut.
  + by rewrite /mem_write_regx !word_extend_CLEAR zero_extend_cut.
  by rewrite /mem_write_xreg !word_extend_CLEAR zero_extend_cut.
Qed.

Lemma check_not_addr_write s ws asm_args id_out id_tout (t : sem_ltuple id_tout) :
  size id_out = size id_tout →
  check_not_addr id_out asm_args →
  mem_write_vals MSB_CLEAR s asm_args id_out [seq extend_size ws i | i <- id_tout]
        (list_ltuple (extend_tuple ws t)) =
  mem_write_vals MSB_CLEAR s asm_args id_out id_tout (list_ltuple t).
Proof.
  rewrite /mem_write_vals.
  elim: id_out id_tout t s => [ | ad id_out hrec] [ | ty id_tout] //= t s []
     hsize /andP [] hc1 hcs.
  case: id_tout t hsize hcs.
  + by move=> {hrec}; case: id_out => //= v _ _; rewrite check_not_addr1_write.
  move=> a l [] v t hsz hc.
  have := hrec (a::l) t _ hsz hc.
  rewrite /= check_not_addr1_write //.
  case: mem_write_val => //=.
Qed.

Lemma exec_desc_desc_op op asm_args s s' :
  check_i_args_kinds (instr_desc op).(id_args_kinds) asm_args ->
  exec_instr_op (instr_desc op) asm_args s = ok s' ->
  exec_instr_op (instr_desc_op op.2) asm_args s = ok s'.
Proof.
  case: op => -[ws |] //= op.
  move=> /[dup] hcheck /exclude_mem_correct [hc hnaddr].
  rewrite /exec_instr_op /= /eval_instr_op /= hcheck hc /can_zeroextend.
  case: id_valid => //=.
  case: andP => // -[ /eqP -> _] /=.
  case heq : eval_args_in => [vargs | ] //=.
  rewrite /id_semi /= -(sem_prod_eq_app_sopn vargs (mk_semi_extend ws _ _ _ _)).
  rewrite app_sopn_apply_lprod.
  case: app_sopn => //= t.
  move=> <-; symmetry.
  apply check_not_addr_write => //.
  assert (hsize:= id_eq_size (instr_desc_op op)).
  by move: hsize => /andP [_ /eqP].
Qed.

Lemma enforce_imm_arg_kind_correct a c a' :
  enforce_imm_arg_kind a c = Some a' ->
  check_arg_kind a' c.
Proof.
  case: a; case: c => [|||| checker | | k'] //=; try by move=> ? /Some_inj <-.
  + move=> checker ws1 ws2 w.
    by case: ifP => // /andP [] /eqP -> /= h [<-] /=; rewrite h eqxx.
  + by move=> k ofs; case: eqP => // -> [<-] /=.
  by move=> addr; case: ifP => // h [<-].
Qed.

Lemma enforce_imm_arg_kinds_correct a cond' a' :
  enforce_imm_arg_kinds a cond' = Some a' ->
  check_arg_kinds a' cond'.
Proof.
  move=> /find_map_correct [c hin /enforce_imm_arg_kind_correct hc].
  by apply /hasP; exists c.
Qed.

Lemma enforce_imm_args_kinds_correct args cond' args' :
  enforce_imm_args_kinds args cond' = Some args' ->
  check_args_kinds args' cond'.
Proof.
  rewrite /enforce_imm_args_kinds.
  case heq: mapM2 => {args'} [args'|//] [<-].
  elim: args cond' args' heq => /=.
  + by move=> [|//] _ [<-].
  move=> a args ih [//|c cond'].
  t_xrbindP=> _ arg' hok args' hmap <- /=.
  apply /andP; split; last by apply ih.
  case henforce: enforce_imm_arg_kinds hok => {arg'} [arg'|//] /= [<-].
  by apply: enforce_imm_arg_kinds_correct henforce.
Qed.

Lemma enforce_imm_i_args_kinds_correct args cond' args' :
  enforce_imm_i_args_kinds cond' args = Some args' ->
  check_i_args_kinds cond' args'.
Proof.
  move=> /find_map_correct [c hin /enforce_imm_args_kinds_correct hc].
  by apply /hasP; exists c.
Qed.

Lemma filter_arg_kinds_no_imm_subseq args cond1 cond2 :
  filter_arg_kinds_no_imm args cond1 = ok cond2 ->
  subseq cond2 cond1.
Proof.
  rewrite /filter_arg_kinds_no_imm.
  case: {1}filter => [//|_ _] [<-].
  by apply filter_subseq.
Qed.

Lemma filter_args_kinds_no_imm_subseq args cond1 cond2 :
  filter_args_kinds_no_imm args cond1 = Some cond2 ->
  all2 subseq cond2 cond1.
Proof.
  rewrite /filter_args_kinds_no_imm.
  case heq: mapM2 => {cond2} [cond2|//] [<-].
  elim: args cond1 cond2 heq => /=.
  + by move=> [|//] _ [<-].
  move=> a args ih [//|c1 cond1].
  t_xrbindP=> ? c2 hfilter cond2 hmap <- /=.
  apply /andP; split; last by apply ih.
  by apply (filter_arg_kinds_no_imm_subseq hfilter).
Qed.

Lemma filter_i_args_kinds_no_imm_correct args cond' args' :
  check_i_args_kinds (filter_i_args_kinds_no_imm cond' args) args' ->
  check_i_args_kinds cond' args'.
Proof.
  move=> /hasP /= [c hin hcheck].
  move: hin; rewrite mem_pmap => /mapP /= [c' hin' /esym hfilter].
  apply /hasP; exists c' => //.
  apply: check_args_kinds_subseq hcheck.
  by apply (filter_args_kinds_no_imm_subseq hfilter).
Qed.

Lemma assemble_asm_opI rip ii op lvs args op' asm_args:
  assemble_asm_op agparams rip ii op lvs args = ok (op', asm_args) ->
  [/\ check_sopn_args agparams rip ii asm_args args (zip (id_in (instr_desc op)) (id_tin (instr_desc op))),
      check_sopn_dests agparams rip ii asm_args lvs (zip (id_out (instr_desc op)) (id_tout (instr_desc op))),
      check_i_args_kinds (id_args_kinds (instr_desc op)) asm_args &
      op' = op.2].
Proof.
  rewrite /assemble_asm_op; t_xrbindP => asm_args' hass _ z0.
  case hci: enforce_imm_i_args_kinds => [asm_args1|//] [?] /andP [hca hcd] ??.
  have hidc := filter_i_args_kinds_no_imm_correct (enforce_imm_i_args_kinds_correct hci).
  by subst op' asm_args1 z0.
Qed.

Lemma assemble_asm_opP rip ii op lvs args op' asm_args s m xs ys m' :
  sem_rexprs m args = ok xs ->
  exec_sopn (Oasm (BaseOp op)) xs = ok ys ->
  write_lexprs lvs ys m = ok m' ->
  assemble_asm_op agparams rip ii op lvs args = ok (op', asm_args) ->
  lom_eqv rip m s ->
  exists2 s', eval_op op' asm_args s = ok s' & lom_eqv rip m' s'.
Proof using hagparams.
  rewrite /eval_op => ok_xs ok_ys hsem /assemble_asm_opI [hca hcd hidc ->] hlo.
  have [s' he' hlo'] := compile_asm_opn ok_xs ok_ys hsem hca hcd hidc hlo.
  exists s'; last done.
  exact: exec_desc_desc_op.
Qed.

Lemma assemble_sopnP rip ii op lvs args ops m xs ys m' s:
  sem_rexprs m args = ok xs ->
  exec_sopn op xs = ok ys ->
  write_lexprs lvs ys m = ok m' ->
  assemble_sopn agparams rip ii op lvs args = ok ops ->
  lom_eqv rip m s ->
  exists2 s', foldM (fun '(op'', asm_args) s => eval_op op'' asm_args s) s ops = ok s' & lom_eqv rip m' s'.
Proof using hagparams.
  case: op => //=.
  case=> //=.
  + move=> a h1 h2 h3; t_xrbindP => -[op' args'] h4 <- h5.
    by have [s' hs' heq] := assemble_asm_opP h1 h2 h3 h4 h5; exists s' => //=; rewrite hs'.
  t_xrbindP=> op ok_xs ok_ys hsem ops'.
  exact: (hagp_assemble_extra_op hagparams ok_xs ok_ys).
Qed.

Section WITH_RIP_RSP.

(* FIXME: move up? *)
Context (rip rsp : var).

Lemma assemble_fdI fd fd' :
  assemble_fd agparams rip rsp fd = ok fd'
  -> [/\ rsp \notin [seq v_var x | x <- lfd_arg fd ],
      all is_typed_reg (lfd_callee_saved fd)
       & exists c arg res,
           [/\ assemble_c agparams rip (lfd_body fd) = ok c
             , mapM typed_reg_of_vari (lfd_arg fd) = ok arg
             , mapM typed_reg_of_vari (lfd_res fd) = ok res
             , fd' = {| asm_fd_align := lfd_align fd
                      ; asm_fd_arg := arg
                      ; asm_fd_body := c
                      ; asm_fd_res := res
                      ; asm_fd_export := lfd_export fd
                      ; asm_fd_total_stack := lfd_total_stack fd
                      ; asm_fd_align_args := lfd_align_args fd
                      ; asm_fd_info := lfd_info fd
                     |}
             & check_call_conv fd'
           ]
    ].
Proof.
  rewrite /assemble_fd; t_xrbindP
    => c ok_c ok_rsp ok_callee_saved arg ok_arg res ok_res ok_call_conv <-;
    split => //.
  by exists c, arg, res.
Qed.

(* -------------------------------------------------------------------- *)
(* Labels are preserved. *)

Lemma assemble_c_labels (lc : lcmd) (ac : asm_code) :
  assemble_c agparams rip lc = ok ac
  -> label_in_lcmd lc = label_in_asm ac.
Proof.
  rewrite /assemble_c; t_xrbindP => z /mapM_Forall2 hall <-.
  elim: hall => // { lc ac }.
  move=> li ai lc ac ok_ai _.
  rewrite /label_in_lcmd -cat1s pmap_cat -(cat1s ai) flatten_cat /label_in_asm pmap_cat => ->; f_equal.
  case: li ok_ai => ii [ l o es| | [] | | | | | | | ] /=; try (by t_xrbindP => *; subst).
  case: is_Odeclassify.
  + case => [aty | len] /=.
    + case: es => //= e [] //=.
      by t_xrbindP => ?? _ ? _ <- <-.
    case: es => //= -[] //= ? [] //=.
    by t_xrbindP => ?? _ <- <-.
  t_xrbindP => ops hops <-.
  case: o hops => //.
  by case => // op; t_xrbindP => *; subst => //=; elim: (ops).
Qed.

Lemma assemble_fd_labels (fn : funname) (fd : lfundef) (fd' : asm_fundef) :
  assemble_fd agparams rip rsp fd = ok fd'
  -> [seq (fn, lbl) | lbl <- label_in_lcmd (lfd_body fd)]
     = [seq (fn, lbl) | lbl <- label_in_asm (asm_fd_body fd')].
Proof.
  case/assemble_fdI => _ _ [] c [] _ [] _ [] ok_c _ _ -> _ /=.
  by rewrite (assemble_c_labels ok_c).
Qed.

Lemma assemble_i_is_label (li : linstr) ai lbl :
  assemble_i agparams rip li = ok ai
  -> linear.is_label lbl li = has (arch_sem.is_label lbl) ai.
Proof.
  rewrite /assemble_i /linear.is_label ; case li =>  ii
   [es o xs | s [<-]| xi r | [<-]| [<-] | lk l [<-]| r [<-]| x | x l | e l] //=; t_xrbindP.
  + case: is_Odeclassify; t_xrbindP.
    + case => [aty | len] ?.
      + by case: xs => // ? [] //=; t_xrbindP => ? _ ? _ <- <-.
      by case: xs => // -[]// e [] //=; t_xrbindP => ? _ <- <-.
    by move=> z _ <-; elim z.
  + by case xi => [lr| > [<-] //]; case: to_reg => //= > [<-].
  + by rewrite orbC.
  + by move=> _ ? _ <-.
  + by move=> z _ <-.
  by move=> z _ <-.
Qed.

Definition asm_pos p (lc:lcmd) :=
  match assemble_c agparams rip (take p lc) with
  | Ok l => size l
  | _ => 0  (* absurd *)
  end.

Definition label_pos lbl (lc:lcmd) :=
  asm_pos (find (linear.is_label lbl) lc) lc.

Lemma assemble_c_find_is_label (lc : lcmd) (ac : asm_code) lbl :
  assemble_c agparams rip lc = ok ac
  -> label_pos lbl lc = find (arch_sem.is_label lbl) ac.
Proof.
  rewrite /assemble_c /label_pos /asm_pos /arch_sem.find_label; t_xrbindP => z heq <- {ac}.
  elim: lc z heq => [ | i lc hrec] z /=; first by move=> [<-].
  t_xrbindP => i1 hi1 z1 hlc <-.
  rewrite -(cat1s i1) flatten_cat find_cat.
  rewrite -(cat1s i) find_cat /= cats0 -(assemble_i_is_label lbl hi1).
  case heq: linear.is_label => /=.
  + by case: i hi1 heq => [? []] //= lk l [<-]; rewrite /linear.is_label /is_label /= => ->.
  rewrite /assemble_c /= hi1 /=.
  have heq1 := mapM_take (find (linear.is_label lbl) lc) hlc.
  by have := hrec _ hlc; rewrite /assemble_c heq1 /= size_cat => ->.
Qed.

Lemma assemble_c_find_label (lc : lcmd) (ac : asm_code) lbl p :
  assemble_c agparams rip lc = ok ac
  -> linear.find_label lbl lc = ok p
  -> arch_sem.find_label lbl ac = ok (asm_pos p lc).
Proof.
  move=> /[dup] /assemble_c_find_is_label -/(_ lbl).
  rewrite /label_pos /linear.find_label /arch_sem.find_label => <- hac.
  case: ltnP => //;rewrite -has_find /asm_pos => hlt [<-].
  move: hac; rewrite /assemble_c; t_xrbindP => li hli <-.
  move: hli; have [i lc1 lc2 h1 h2] := split_find hlt.
  rewrite -cats1 !mapM_cat /=; t_xrbindP => li2 li1 -> h3 /= li3 h4 <- <- li4 ? <-.
  rewrite -catA !flatten_cat !size_cat /=.
  case: i h1 h4 => ? [] //= lk ? _ [<-] /=.
  by rewrite addn0 add1n -ltn_subLR // subnn.
Qed.

(* -------------------------------------------------------------------- *)
(* Assembling machine words. *)

Lemma eval_assemble_word is_input ii al sz e a s xs v :
  lom_eqv rip s xs
  -> is_not_app1 e
  -> assemble_word_load is_input rip ii al sz e = ok a
  -> sem_rexpr s.(emem) s.(evm) e = ok v
  -> exists2 v',
       eval_asm_arg (AK_mem al) xs a (lword sz) = ok v'
       & value_uincl v v'.
Proof.
  rewrite /assemble_word_load /eval_asm_arg => eqm.
  case: e => //; last case => //=; t_xrbindP; last first.
  - move => x _ /xreg_of_varI h ok_v.
    case: a h => // r ok_r; (eexists; first reflexivity).
    + exact: (ofgetreg eqm ok_r ok_v).
    + exact: (ofgetregx eqm ok_r ok_v).
    exact: (ofgetxreg eqm ok_r ok_v).
  move => al' sz' ? _ /=. t_xrbindP => /eqP <-{sz'} ok_al' d ok_d <- ptr u ok_u ok_uptr ? ok_rd ?; subst v => /=.
  case: (eqm) => _ eqmem _ _ _ _ _.
  rewrite (addr_of_xpexprP eqm ok_d ok_u ok_uptr) -eqmem (aligned_le_read ok_al' ok_rd).
  eexists; first reflexivity.
  exact: word_uincl_refl.
Qed.

End WITH_RIP_RSP.

(* -------------------------------------------------------------------- *)

Section PROG.

Context
  (p : lprog)
  (p' : asm_prog)
  (ok_p' : assemble_prog agparams p = ok p').

Notation rip := (mk_ptr (lp_rip p)).
Notation rsp := (mk_ptr (lp_rsp p)).

Lemma assemble_progP :
  let rip := mk_ptr (lp_rip p) in
  let rsp := mk_ptr (lp_rsp p) in
  let assemble_fd := assemble_fd agparams rip rsp in
  [/\ disj_rip rip
    , to_ident ad_rsp = lp_rsp p
    , asm_globs p' = lp_globs p
    & map_cfprog_linear assemble_fd (lp_funcs p)
      = ok (asm_funcs p')
  ].
Proof using ok_p'.
  move: ok_p'.
  rewrite /assemble_prog.
  t_xrbindP => /andP [/eqP ok_rip /eqP ok_ripx] /eqP ok_rsp fds ok_fds <-.
  split => //.
  split => r heq //.
  - move: ok_rip.
    by rewrite -heq /to_reg to_varK.
  - move: ok_ripx.
    by rewrite -heq /to_regx to_varK.
  - move: heq.
    rewrite /to_var /rtype.
    move=> [] hsz _.
    assert (H := reg_size_neq_xreg_size).
    rewrite hsz in H.
    by rewrite eqxx in H.
  exact: of_identI ok_rsp.
Qed.

Lemma assemble_prog_labels :
  label_in_lprog p = label_in_asm_prog p'.
Proof using ok_p'.
  case: assemble_progP => _ _ _ /mapM_Forall2.
  rewrite /label_in_lprog /label_in_asm_prog.
  elim => //.
  t_xrbindP => - [] fn lfd fn' lfds xfds xfd /= ok_xfd <- {fn'} _ ih.
  congr (_ ++ _); last exact: ih.
  move: ok_xfd.
  case ok_xfd: assemble_fd => // /ok_inj ?; subst.
  exact: assemble_fd_labels ok_xfd.
Qed.

Lemma ok_get_fundef fn fd :
  get_fundef (lp_funcs p) fn = Some fd
  -> exists2 fd',
       get_fundef (asm_funcs p') fn = Some fd'
       & assemble_fd agparams rip rsp fd = ok fd'.
Proof using ok_p'.
  move=> hfd.
  have [_ _ _ x] := assemble_progP.
  have [fd' ??] := get_map_cfprog_gen x hfd.
  by exists fd'.
Qed.

Variant match_state
  (rip : var) (ls : lstate) (lc : lcmd) (xs : asm_state) : Prop :=
| MS
  `(lom_eqv rip (to_estate ls) (asm_m xs))
  `(lfn ls = asm_f xs)
  `(assemble_c agparams rip lc = ok (asm_c xs))
  `(asm_pos rip (lpc ls) lc = asm_ip xs).

Lemma reg_in_all (r:reg_t): Sv.In (to_var r) all_vars.
Proof. apply: enum_in_Sv => ??. rewrite /all_vars !Sv.union_spec. by auto. Qed.

Lemma regx_in_all (r:regx_t): Sv.In (to_var r) all_vars.
Proof. apply: enum_in_Sv => ??. rewrite /all_vars !Sv.union_spec. by auto. Qed.

Lemma xreg_in_all (r:xreg_t): Sv.In (to_var r) all_vars.
Proof. apply: enum_in_Sv => ??. rewrite /all_vars !Sv.union_spec. by auto. Qed.

Lemma flag_in_all (r:rflag_t): Sv.In (to_var r) all_vars.
Proof. apply: enum_in_Sv => ??. rewrite /all_vars !Sv.union_spec. by auto. Qed.

Lemma to_var_typed_reg r x : to_var r = var_of_asm_typed_reg x -> x = ARReg r.
Proof.
  case: x => //= r'.
  + by move=> h; have -> := inj_to_var h.
  + by move=> h; elim (to_var_reg_neq_regx h).
  by move=> h; elim (to_var_reg_neq_xreg h).
Qed.

Lemma to_var_typed_regx r x : to_var r = var_of_asm_typed_reg x -> x = ARegX r.
Proof.
  case: x => //= r'.
  + by move=> h; elim (to_var_reg_neq_regx (sym_eq h)).
  + by move=> h; have -> := inj_to_var h.
  by move=> h; elim (to_var_regx_neq_xreg h).
Qed.

Lemma to_var_typed_xreg r x : to_var r = var_of_asm_typed_reg x -> x = AXReg r.
Proof.
  case: x => //= r'.
  + by move=> h; elim (to_var_reg_neq_xreg (sym_eq h)).
  + by move=> h; elim (to_var_regx_neq_xreg (sym_eq h)).
  by move=> h; have -> := inj_to_var h.
Qed.

Lemma to_var_typed_flag r x : to_var r = var_of_asm_typed_reg x -> x = ABReg r.
Proof. by case: x => //= r' h; have -> := inj_to_var h. Qed.

Lemma to_var_rsp : {| vtype := aword reg_size; vname := lp_rsp p |} = to_var ad_rsp.
Proof using ok_p'.
  move: ok_p'; rewrite /assemble_prog; t_xrbindP => _ /eqP h _ _ _.
  by symmetry; apply: of_varI; rewrite /of_var /= eqxx.
Qed.

Lemma find_label_asm_posS lbl c xc pc :
     linear.find_label lbl c = ok pc
  -> assemble_c agparams rip c = ok xc
  -> asm_pos rip pc.+1 c = (asm_pos rip pc c).+1.
Proof.
  rewrite /linear.find_label /asm_pos.
  case: ltnP => //;rewrite -has_find /asm_pos => hlt [<-].
  have [i lc1 lc2 h1 h2] := split_find hlt.
  rewrite /assemble_c; t_xrbindP => z.
  rewrite -cats1 !mapM_cat /=; t_xrbindP => li2 li1 heqi1 li3 li heqi <- <- li4 heqi4 _ _.
  rewrite -catA find_cat (negbTE h2) /= h1 addn0 -cat_rcons take_size_cat ?size_rcons //.
  rewrite mapM_rcons heqi1 /= heqi /= flatten_rcons size_cat -addn1.
  by case: i h1 heqi => ? -[] //= ?? _ [<-].
Qed.

Lemma eval_jumpP r (xs : asm_state) ls ls' :
   lom_eqv rip (to_estate ls) xs ->
   eval_jump p r ls = ok ls' ->
   exists2 xs' : asm_state,
      eval_JMP p' r xs = ok xs' &
      exists2 lc' : lcmd,
        ssrfun.omap lfd_body (get_fundef (lp_funcs p) (lfn ls')) = Some lc' & match_state rip ls' lc' xs'.
Proof using ok_p'.
  case: r => fn lbl /= heqm; t_xrbindP => body.
  case ok_fd: get_fundef => [ fd | // ] [ ] <-{body} pc ok_pc <-{ls'}.
  case/ok_get_fundef: (ok_fd) => fd' ->.
  case/assemble_fdI => rsp_not_in_args _ [] xc [] _ [] _ [] ok_xc _ _ ->{fd'} _ /=.
  rewrite (assemble_c_find_label ok_xc ok_pc) ok_fd /=.
  do 2 (eexists; first reflexivity).
  constructor => //=; apply: find_label_asm_posS ok_pc ok_xc.
Qed.

Lemma onth_split (T:Type) (c: list T) n i:
  onth c n = Some i ->
  c = take n c ++ i :: drop n.+1 c.
Proof.
  case: (ltnP n (size c)) => [hn | /onth_default -> //].
  rewrite -{1 2 4}(cat_take_drop n c).
  rewrite onth_cat drop_cat size_take hn ltnn /= ltnNge leqnSn /= subSnn subnn.
  by case: drop => //= ? ? [->]; rewrite drop0.
Qed.

Lemma asm_pos_incr i ai c n ac0 ac1 xs:
  assemble_i agparams rip i = ok [:: ai] ->
  onth c n = Some i ->
  mapM (assemble_i agparams rip) (take n c) = ok ac0 ->
  flatten ac0 ++ [::ai] ++ flatten ac1 = asm_c xs ->
  asm_pos rip n c = asm_ip xs ->
  asm_pos rip n.+1 c = (asm_ip xs).+1.
Proof.
  move=> hi hnth hhd hf hip.
  rewrite -hip (onth_split hnth) /asm_pos /assemble_c !take_cat !size_take.
  case: (ltnP n (size c)) hnth => [hn hnth| /onth_default -> //].
  by rewrite ltnn ltnNge leqnSn /= !mapM_cat subSnn hhd /= hi subnn take0 /= flatten_cat cats0 size_cat addn1.
Qed.

Lemma assemble_get_label_after_pc i ai lc xs ls l:
  assemble_c agparams rip lc = ok (asm_c xs)
  → onth lc (lpc ls) = Some i
  → assemble_i agparams rip i = ok [::ai]
  → lfn ls = asm_f xs
  → asm_pos rip (lpc ls) lc = asm_ip xs
  → ssrfun.omap lfd_body (get_fundef (lp_funcs p) (lfn ls)) = Some lc
  → get_label_after_pc p ls = ok l
  → ∃ ii, onth (asm_c xs) (asm_ip xs).+1 = Some {| asmi_i := LABEL ExternalLabel l ; asmi_ii := ii |}.
Proof.
  move=> eqc honth hassi eqfn eqpc omap_lc; rewrite /get_label_after_pc /find_instr /= -eqpc.
  case: get_fundef omap_lc => // _ [->] {eqpc}; move: eqc.
  rewrite (onth_split honth) -{2}cat_rcons /asm_pos /assemble_c mapM_cat.
  t_xrbindP => c c1 hc1 c' /=; rewrite hassi /=; t_xrbindP => c2 hc2 <- <- <-.
  rewrite take_cat onth_cat size_rcons size_take.
  case: (ltnP (lpc ls) (size lc)) honth => [hn ok_i| /onth_default -> //].
  rewrite !ltnn !subnn take0 cats0 hc1 /= -cat_rcons flatten_cat onth_cat.
  rewrite flatten_rcons size_cat /= addn1 ltnn subnn.
  by case: drop hc2 => //= -[ii []//=] []// lbl c2'; t_xrbindP => ? _ <- <-; eexists.
Qed.

Lemma asm_pos_AsmOp fd ls ii les op res c ac0 :
  is_Odeclassify op = None ->
  onth (lfd_body fd) (lpc ls) = Some (MkLI ii (Lopn les op res)) ->
  mapM (assemble_i agparams rip) (take (lpc ls) (lfd_body fd)) = ok ac0 ->
  assemble_sopn agparams rip ii op les res = ok c ->
  asm_pos rip (lpc ls) (lfd_body fd) = size (flatten ac0)
  /\ asm_pos rip (lpc ls).+1 (lfd_body fd) = size (flatten ac0) + size c.
Proof.
  move=> hdecl honth hac0 hc.
  rewrite /asm_pos (onth_split honth) !take_cat !size_take.
  case: (ltnP (lpc ls) (size (lfd_body fd))) honth => [hn ok_i |];
      last by move=> /onth_default ->.
  rewrite ltnn ltnNge leqnSn /= subnn subSnn /= take0.
  rewrite /assemble_c !mapM_cat hac0 /= hc /= hdecl /=.
  by rewrite cats0 flatten_cat /= cats0 size_cat size_map.
Qed.

Lemma match_state_SysCall_eval fd ls ls' ii sc ac0 ac1 xs :
  let: li := MkLI ii (Lsyscall sc) in
  lom_eqv rip (to_estate ls) (asm_m xs) ->
  get_fundef (lp_funcs p) (lfn ls) = Some fd ->
  lfn ls = asm_f xs ->
  assemble_c agparams rip (lfd_body fd) = ok (asm_c xs) ->
  mapM (assemble_i agparams rip) (take (lpc ls) (lfd_body fd)) = ok ac0 ->
  flatten ac0 ++ [:: {| asmi_ii := ii ; asmi_i := SysCall sc |} ] ++ flatten ac1 = asm_c xs ->
  asm_pos rip (lpc ls) (lfd_body fd) = asm_ip xs ->
  onth (asm_c xs) (asm_ip xs) = onth ({| asmi_ii := ii ; asmi_i := SysCall sc |} :: flatten ac1) 0 ->
  onth (lfd_body fd) (lpc ls) = Some li ->
  linear_sem.eval_instr p li ls = ok ls' ->
  onth (asm_c xs) (asm_ip xs) = Some {| asmi_ii := ii ; asmi_i := SysCall sc |} /\
  exists2 xs',
    eval_instr p' (SysCall sc) xs = ok xs'
    & exists2 lc',
        ssrfun.omap lfd_body (get_fundef (lp_funcs p) (lfn ls')) = Some lc'
        & match_state rip ls' lc' xs'.
Proof using hagparams ok_p'.
  move=> hloeq ok_fd hfn hass hac heq hip hnth ok_i.
  rewrite /linear_sem.eval_instr /=.
  t_xrbindP=> ves hves [[scs m] vs] ho; t_xrbindP=> s hw ?; subst ls' => /=.
  rewrite ok_fd /=; split => //.
  case: (hloeq) ho => /= -> -> _ _ _ _ _ _ ho.
  have [xs' hxs' [hscs1 hmem1 hvres]] := eval_syscall_spec2 ho.
  rewrite hxs' /=.
  eexists; first reflexivity.
  exists (lfd_body fd) => //.
  have [hpr hrip _] := eval_syscall_preserves hxs'.
  move: hw; rewrite -hscs1 -hmem1 hvres => hw.
  split => //=; last by apply: asm_pos_incr ok_i hac heq hip.
  rewrite to_estate_of_estate.
  case: hloeq => /= hscs hmem hgetrip hdisjrip hreg hregx hxreg hflag.
  set R := vrvs (to_lvals (syscall_sig sc).(scs_vout)).
  set X := Sv.union syscall_kill R.

  have heqx: evm s =[\ X ] lvm ls.
  - rewrite /X; apply: (eq_exT (vm2 := vm_after_syscall (lvm ls))).
    + apply: eq_exI; last by apply eq_exS; apply: vrvsP hw => /=. SvD.fsetdec.
    apply: (eq_exI (s2:= syscall_kill)); first SvD.fsetdec.
    by move=> z /Sv_memP/negPf hz; rewrite /vm_after_syscall kill_varsE hz.

  have hres:
    forall r,
      Sv.In (to_var r) R ->
      value_uincl (evm s).[to_var r] (Vword (asm_reg xs' r)).
  - move=> r.
    rewrite /R vrvs_to_lvals => /sv_of_listP.
    rewrite mem_map; last exact: inj_to_var.
    have! h :=
      (take_uniq (size (scs_tout (syscall_sig_s sc))) call_reg_ret_uniq).
    move: hw r.
    elim:
      (take (size (syscall_sig_s sc).(scs_tout)) call_reg_ret)
      {ho} {| evm := vm_after_syscall (lvm ls); |} h
      => //= r rs ih s1 /andP [hnin huniq] hw r0.
    rewrite (in_cons (T:= @ceqT_eqType _ _)) => /orP [];
      last by apply: (ih _ huniq hw).
    move=> /eqP ?; subst r0.
    have h: ~ Sv.In (to_var r) (vrvs (to_lvals [seq to_var i | i <- rs])).
    + rewrite vrvs_to_lvals.
      move=> /sv_of_listP /(mapP (T1:= @ceqT_eqType _ _)) [r'] hr' h.
      have ? := inj_to_var h; subst r'.
      by rewrite hr' in hnin.
    have [<-] := get_var_eq_ex false h (vrvsP hw).
    by rewrite Vm.setP_eq /= cmp_le_refl.

  have hkill :
    forall x,
      Sv.In x syscall_kill ->
      ~ Sv.In x R ->
      ~~ is_arr_var x ->
      (evm s).[x] = undef_addr (eval_atype (vtype x)).
  - move=> x /Sv_memP hin hnin.
    have [<-] := get_var_eq_ex false hnin (vrvsP hw).
    rewrite /get_var kill_varsE hin; by case: (vtype x).

  constructor=> //=.
  - by rewrite (write_lvals_escs hw).

  - by apply: write_lvals_emem hw; apply: get_lvar_to_lvals.

  - rewrite heqx /X; first by rewrite hgetrip hrip.
    case: assemble_progP => -[] hripr hriprx hripxr hripf _ _ _.
    move=> /Sv.union_spec [] hin.
    + have := SvP.MP.FM.diff_1 hin.
      rewrite /= /all_vars !Sv.union_spec => -[ | [ | []]] /sv_of_listP
        /(mapP (T1:= @ceqT_eqType _ _)) => -[r _ hr];
        [elim: (hripr r)|elim: (hriprx r)|elim: (hripxr r)|elim: (hripf r)];
        by rewrite hr.
    move: hin.
    rewrite /R /= vrvs_to_lvals.
    move=> /sv_of_listP /(mapP (T1:= @ceqT_eqType _ _)) [r _] hr.
    by elim: (hripr r); rewrite hr.

  - move=> r.
    case: (Sv_memP (to_var r) R) => hinR; first by apply hres.
    case: (Sv_memP (to_var r) syscall_kill) => hinK.
    + by rewrite (hkill _ hinK hinR) /=.
    move: (hinK); rewrite /syscall_kill => hnin.
    have : Sv.In (to_var r) one_varmap.syscall_preserved.
    + by have := reg_in_all r; SvD.fsetdec.
    rewrite /one_varmap.syscall_preserved /= => /sv_of_listP /mapP [x] /hpr.
    move=> h /to_var_typed_reg ?; subst x.
    rewrite -h heqx // /X.
    SvD.fsetdec.

  - move=> r.
    have hinR : ~ Sv.In (to_var r) R.
    + rewrite /R /= vrvs_to_lvals => /sv_of_listP.
      move=> /(mapP (T1 := @ceqT_eqType _ _)) [x _] /(@sym_eq var).
      exact: to_var_reg_neq_regx.
    case: (Sv_memP (to_var r) syscall_kill) => hinK.
    + by have /(_ erefl) -> /= := hkill _ hinK hinR.
    move: (hinK); rewrite /syscall_kill => hnin.
    have : Sv.In (to_var r) one_varmap.syscall_preserved.
    + have := regx_in_all r; SvD.fsetdec.
    rewrite /one_varmap.syscall_preserved /= => /sv_of_listP /mapP [x] /hpr.
    move=> h /to_var_typed_regx ?; subst x.
    rewrite -h heqx // /X.
    SvD.fsetdec.

  - move=> r.
    have hinR : ~ Sv.In (to_var r) R.
    + rewrite /R /= vrvs_to_lvals => /sv_of_listP.
      move=> /(mapP (T1 := @ceqT_eqType _ _)) [x _] /(@sym_eq var).
      exact: to_var_reg_neq_xreg.
    case: (Sv_memP (to_var r) syscall_kill) => hinK.
    + by have /(_ erefl) -> /= := hkill _ hinK hinR.
    move: (hinK); rewrite /syscall_kill => hnin.
    have : Sv.In (to_var r) one_varmap.syscall_preserved.
    + have := xreg_in_all r. SvD.fsetdec.
    rewrite /one_varmap.syscall_preserved /= => /sv_of_listP /mapP [x] /hpr.
    move=> h /to_var_typed_xreg ?; subst x.
    rewrite -h heqx // /X.
    SvD.fsetdec.

  move=> r.
  have hinR : ~Sv.In (to_var r) R.
  + rewrite /R /= vrvs_to_lvals => /sv_of_listP.
    by move=> /(mapP (T1 := @ceqT_eqType _ _)) [x _].
  have hnc: ~ Sv.In (to_var r) one_varmap.syscall_preserved.
  + move=>
      /= /sv_of_listP /mapP [] f
      /(allP syscall_preserved_subset) /(allP callee_saved_not_bool) h
      /to_var_typed_flag ?.
    by subst f.
  have hinK : Sv.In (to_var r) syscall_kill.
  + by rewrite /syscall_kill Sv.diff_spec;split => //; apply flag_in_all.
  have /(_ erefl) -> /= := hkill _ hinK hinR.
  by case: (asm_flag _ _).
Qed.

(* The event of a declassify instruction is the event of the operation it is
   compiled from. *)
Lemma declassify_valP ii aty lty e a s xs v ev :
  lom_eqv rip s xs ->
  ltype_of_atype aty = Some lty ->
  arg_of_rexpr agparams true (AK_mem Unaligned) rip ii lty e = ok a ->
  sem_rexpr (emem s) (evm s) e = ok v ->
  event_of_opn (inl aty) (emem s) [:: v] = ok ev ->
  asm_declassify_event (inl (lty, a)) xs = ok ev.
Proof using hagparams.
  move=> eqm hlty ha hv; rewrite /event_of_opn /= /truncate_val.
  t_xrbindP => _ v1 vt hof <- dv hdv <-.
  have heq : eval_atype aty = eval_ltype lty by case: aty hlty {hof vt hdv} => // [|ws] [<-].
  move: vt hof hdv; rewrite heq => vt hof hdv.
  have hc : check_sopn_arg agparams rip ii [:: a] e (ADExplicit (AK_mem Unaligned) 0 ACR_any, lty)
    by rewrite /check_sopn_arg /= ha /compat_imm eqxx.
  have [v2 /=] := check_sopn_arg_sem_eval (hagp_eval_assemble_cond hagparams) eqm hc hv hof.
  by move=> -> /= -> /=; rewrite hdv.
Qed.

Lemma declassify_memP ii len e a s xs v ev :
  lom_eqv rip s xs ->
  addr_of_fexpr rip ii Uptr e = ok a ->
  sem_fexpr (evm s) e = ok v ->
  event_of_opn (inr len) (emem s) [:: v] = ok ev ->
  asm_declassify_event (inr (len, a)) xs = ok ev.
Proof.
  move=> eqm ha hv; rewrite /event_of_opn /=.
  t_xrbindP => w /to_wordI' [ws [w1 [hle ? ->]]] bs hbs <-; subst v.
  have := addr_of_fexprP hle eqm hv ha; rewrite zero_extend_u => ->.
  by case: eqm => _ <- *; rewrite hbs.
Qed.

Lemma assemble_c_cat l1 l2 :
   assemble_c agparams rip (l1 ++ l2) =
   Let c1 := assemble_c agparams rip l1 in
   Let c2 := assemble_c agparams rip l2 in
   ok (c1 ++ c2).
Proof.
  rewrite /assemble_c mapM_cat.
  by case: (mapM _ l1) => //= ?; case: (mapM _ l2) => //=?; rewrite flatten_cat.
Qed.

Section ITREE.

Context
  {E E0: Type -> Type}
  {wE: with_Error E E0}
  {sD : Declassify_subevent E0}
  {rE0 : EventRels E0}
  {rE_decl_eq : EventRels_decl_eq rE0}.

Definition wf_endpc (endpc endpc' : funname * nat) :=
   endpc.1 = endpc'.1 /\
     match get_fundef (lp_funcs p) endpc.1, get_fundef (asm_funcs p') endpc'.1 with
     | Some fd, Some fd' => endpc.2 = size (lfd_body fd) /\ endpc'.2 = size (asm_fd_body fd')
     | _, _ => false
     end.

Definition inv ls xs :=
  exists2 lc,
      ssrfun.omap lfd_body (get_fundef (lp_funcs p) (lfn ls)) = Some lc
    & match_state rip ls lc xs.

Import Monads.
Import MonadNotation.
Local Open Scope monad_scope.

Lemma imatch_state_step1 endpc' xs ls' i :
  onth (asm_c xs) (asm_ip xs) = Some i →
  (endpc' == (asm_f xs, asm_ip xs)) = false →
  (exists2 xs' : asm_state,
       eval_instr p' (asmi_i i) xs = ok xs' &
       exists2 lc' : lcmd,
         ssrfun.omap lfd_body (get_fundef (lp_funcs p) (lfn ls')) = Some lc' & match_state rip ls' lc' xs') →
  exists2 xs' : asm_state,
        asmsem_body_n p' endpc' 0 xs = ok (inl xs') &
        exists2 lc' : lcmd,
          ssrfun.omap lfd_body (get_fundef (lp_funcs p) (lfn ls')) = Some lc' & match_state rip ls' lc' xs'.
Proof.
  move=> hnth hend [xs' hev hinv]; exists xs' => //.
  by rewrite /= /asmsem_body hend /fetch_and_eval hnth hev.
Qed.

Lemma istep_AsmOp endpc' fd  ii ac0 ac1 c c' ls s xm xm' :
  assemble_c agparams rip (lfd_body fd) =
     ok (flatten ac0 ++ [seq {| asmi_ii := ii; asmi_i := AsmOp x.1 x.2 |} | x <- c' ++ c] ++ flatten ac1) →
  lom_eqv rip s xm' →
  0 < size c →
  asm_pos rip (lpc ls).+1 (lfd_body fd) = size (flatten ac0) + size c' + size c →
  foldM (λ '(op, args), eval_op op args) xm c = ok xm' →
  (∀ pc : nat,
      size (flatten ac0) <= pc <
      size (flatten ac0) + size [seq {| asmi_ii := ii; asmi_i := AsmOp x.1 x.2 |} | x <- c' ++ c]
      → (endpc' == (lfn ls, pc)) = false) →
  asmsem_body_n p' endpc' (size [seq {| asmi_ii := ii; asmi_i := AsmOp x.1 x.2 |} | x <- c]).-1
            {|
              asm_m := xm;
              asm_f := lfn ls;
              asm_c := flatten ac0 ++ [seq {| asmi_ii := ii; asmi_i := AsmOp x.1 x.2 |} | x <- c' ++ c] ++ flatten ac1;
              asm_ip := size (flatten ac0) + size c'
            |} = ok (inl  {|
              asm_m := xm';
              asm_f := lfn ls;
              asm_c := flatten ac0 ++ [seq {| asmi_ii := ii; asmi_i := AsmOp x.1 x.2 |} | x <- c' ++ c] ++ flatten ac1;
              asm_ip := size (flatten ac0) + size c' + size c
            |})
  ∧ match_state rip (of_estate s (lfn ls) (lpc ls).+1) (lfd_body fd)
              {|
                asm_m := xm';
                asm_f := lfn ls;
                asm_c :=
                  flatten ac0 ++ [seq {| asmi_ii := ii; asmi_i := AsmOp x.1 x.2 |} | x <- c' ++ c] ++ flatten ac1;
                asm_ip := size (flatten ac0) + size c' + size c
              |}.
Proof.
  elim: c c' ls xm => [|[op args] c hrec] c' ls xm //= hass heq hsz hpos + hpc.
  t_xrbindP=> xm0 heval hf.
  rewrite asmsem_body_nE.
  have -> /= :
     asmsem_body p' endpc'
       {|
         asm_m := xm;
         asm_f := lfn ls;
         asm_c :=
           flatten ac0 ++
           [seq {| asmi_ii := ii; asmi_i := AsmOp x.1 x.2 |} | x <- c' ++ (op, args) :: c] ++ flatten ac1;
         asm_ip := size (flatten ac0) + size c'
       |} = ok (inl
        {|
         asm_m := xm0;
         asm_f := lfn ls;
         asm_c :=
           flatten ac0 ++
           [seq {| asmi_ii := ii; asmi_i := AsmOp x.1 x.2 |} | x <- c' ++ (op, args) :: c] ++ flatten ac1;
         asm_ip := size (flatten ac0) + size (rcons c' (op, args))
       |}).
  + rewrite /asmsem_body /=.
    rewrite hpc; last first.
    + by rewrite size_map size_cat /= addnA leq_addr /= addnS ltnS leq_addr.
    rewrite /fetch_and_eval /=.
    rewrite onth_cat lt_nm_n sub_nmn map_cat /=.
    rewrite -!catA onth_cat size_map ltnn subnn /=.
    by rewrite heval /st_update_next /= size_rcons addnS.
  rewrite size_map; case heqsz: (size c) => [ | sz].
  + have ? : c = [::] by case: (c) heqsz.
    subst c; move: hf => /= [?]; subst xm0; split.
    + by rewrite size_rcons addnS addn1.
    split => //.
    by rewrite to_estate_of_estate.
  have h0sz : 0 < size c by rewrite heqsz.
  have := hrec (rcons c' (op, args)) ls xm0.
  rewrite cat_rcons size_rcons addnS addSnnS.
  move=> /(_ hass heq h0sz hpos hf hpc).
  have -> : (size [seq {| asmi_ii := ii; asmi_i := AsmOp x.1 x.2 |} | x <- c]).-1 =
             sz.
  + by rewrite size_map heqsz.
  by rewrite -heqsz.
Qed.

Lemma assemble_sopn_pos ii lvs op pes c :
  assemble_sopn agparams rip ii op lvs pes = ok c ->
  0 < size c.
Proof using hagparams.
  rewrite /assemble_sopn.
  case: op => //=.
  case => //=.
  + by move=> o; t_xrbindP => ? _ <-.
  move=> o; t_xrbindP => z h /size_mapM <-.
  apply: (hagp_assemble_extra_sz hagparams) h.
Qed.

Lemma imatch_state_step endpc endpc' ls xs :
  wf_endpc endpc endpc' ->
  inv ls xs ->
  exists n,
  xrutt.xrutt
    (core_logics.errcutoff (is_error wE)) core_logics.nocutoff EPreRel EPostRel
    (HeterogeneousRelations.sum_rel inv inv)
    (while_body (untilpc endpc) (istep p) ls)
    (iter_n (iasmsem_body p' endpc') n xs).
Proof using hagparams ok_p' rE_decl_eq.
  move=> hwfend [lc omap_lc] ms.
  rewrite /while_body /untilpc.
  case: eqP.
  + move=> heq; exists 0; rewrite /= /iasmsem_body.
    suff -> : endpc' == (asm_f xs, asm_ip xs).
    + by apply xrutt.xrutt_Ret; constructor; exists lc.
    subst endpc; apply /eqP.
    case: hwfend; case: endpc' => fn' k /= ?; subst fn'.
    case ok_fd : get_fundef omap_lc => [fd | ] //= [?]; subst lc.
    have [ fd' ok_fd' hass] := ok_get_fundef ok_fd.
    rewrite ok_fd' => -[hsz ->].
    case: ms => ? ->; rewrite /asm_pos.
    rewrite hsz take_size => heq; rewrite heq => <-.
    by move: hass; rewrite /assemble_fd heq; t_xrbindP => *; subst.
  move=> hnend.
  rewrite /istep /next_is_Ldeclassify /step /find_instr.
  case ok_fd: get_fundef omap_lc => [fd|] //= [?]; subst lc.
  case ok_i: (oseq.onth (lfd_body _) _) => [ i | /= ]; last first.
  + exists 0.
    rewrite bind_throw; apply xrutt.xrutt_CutL.
    by rewrite /core_logics.errcutoff /is_error /subevent /resum /fromErr mid12.
  case: (ms) => hloeq heqf hass hip.
  move: (hass); rewrite (onth_split ok_i) /assemble_c mapM_cat /=; t_xrbindP.
  move=> ac ac0 hac ac' aci haci ac1 hac1 <- <-.
  rewrite flatten_cat /= => heq.
  have hnth: onth (asm_c xs) (asm_ip xs) = onth (aci ++ flatten ac1) 0.
  + rewrite -hip (onth_split ok_i) /asm_pos /assemble_c take_cat size_take.
    case: (ltnP (lpc ls) (size (lfd_body fd))) ok_i => [hn ok_i| /onth_default -> //].
    by rewrite ltnn subnn take0 cats0 hac /= -heq onth_cat ltnn subnn.
  have hpc : forall pc, asm_ip xs <= pc < asm_ip xs + size aci -> (endpc' == (asm_f xs, pc)) = false.
  + move=> pc hpc.
    case: eqP => //= ?; subst endpc'.
    case: hwfend; case: endpc hnend => /= fn pc1 hnend ?; subst fn.
    rewrite -heqf ok_fd.
    have [ fd' ->] := ok_get_fundef ok_fd.
    rewrite /assemble_fd hass /=; t_xrbindP => ???????? [?]; subst fd' pc1 => /=.
    rewrite -heq !size_cat.
    move: hip; rewrite /asm_pos /assemble_c hac /= => h1 h2.
    move /andP: hpc => [/leP h3 /ltP h4].
    move: h1 h2 h3 h4; rewrite /addn.
    Lia.lia.
  case hd: is_Ldeclassify => [[[[d lvs] op] pes]|]; last first.
  + exists (Nat.pred (size aci)).
    case hsem: linear_sem.eval_instr  => /= [ls' | e]; last first.
    + rewrite bind_throw; apply xrutt.xrutt_CutL.
      by rewrite /core_logics.errcutoff /is_error /subevent /resum /fromErr mid12.
    rewrite bind_ret_l.
    suff : [elaborate
              exists2 xs', asmsem_body_n p' endpc' (size aci).-1 xs = ok (inl xs')
                         & inv ls' xs'].
    + move=> [xs' /i_asmsem_body_n -> hinv'] /=.
      by apply xrutt.xrutt_Ret; constructor.
    rewrite /inv.
    case: i ok_i haci hsem {hd} => /= li_ii [].
    - move=> lvs op pes; rewrite /linear_sem.eval_instr /=.
      t_xrbindP => honth + hnd; move: hnd.
      case hdecl : is_Odeclassify => [ // | ] _.
      t_xrbindP.
      move=> c hopc ? args ok_args res ok_res m hw ?; subst aci ls'.
      have [m' hf hloeq'] := assemble_sopnP ok_args ok_res hw hopc hloeq.
      rewrite /= ok_fd /=.
      have [???] :
        let: ls' := of_estate m (lfn ls) (lpc ls).+1 in
        exists2 xs',
          asmsem_body_n p' endpc' (size [seq {| asmi_ii := li_ii; asmi_i := AsmOp x.1 x.2 |} | x <- c]).-1 xs = ok (inl xs')
          & match_state rip ls' (lfd_body fd) xs';
        last first.
      + eexists; first by eauto.
        eexists; by eauto.
      move=> {hloeq hnth}.
      case: xs ms hass hf hip heqf heq hpc => /= m0 f c0 ip ms hass hf ??? hpc; subst f ip c0.
      have [heq1 heq2] := asm_pos_AsmOp hdecl honth hac hopc.
      have := istep_AsmOp (endpc' := endpc') (c' := [::]) (ls := ls) hass hloeq' _ _ hf.
      rewrite /= addn0 heq1.
      move=> [] //.
      + by apply: assemble_sopn_pos hopc.
      + rewrite -heq1; exact hpc.
      by eauto.
    - move=> sc ok_i [?] hev; subst aci.
      apply (imatch_state_step1 (ls' := ls') hnth) => /=.
      + by apply hpc; rewrite /= leqnn addn1 ltnSn.
      by have [_ ] := match_state_SysCall_eval hloeq ok_fd heqf hass hac heq hip hnth ok_i hev.

    - move=> [xlr | ] r ok_i.
      + case heqlr: to_reg => [lr /= | //] [?]; subst aci.
        rewrite /linear_sem.eval_instr => /=; t_xrbindP => _ l hgetpc.
        t_xrbindP=> ptr /o2rP ptr_eq vm hset hjump.
        apply (imatch_state_step1 (ls' := ls') hnth) => /=.
        + by apply hpc; rewrite /= leqnn addn1 ltnSn.
        rewrite /return_address_from.
        have /= := assemble_get_label_after_pc hass ok_i _ heqf hip _ hgetpc.
        rewrite heqlr ok_fd /= => /(_ _ erefl erefl) [] _ ->.
        rewrite -assemble_prog_labels -heqf ptr_eq.
        apply: eval_jumpP; last by apply hjump.
        rewrite /st_update_next /=.
        apply: lom_eqv_veneer_kill.
        have : write_var xlr (Vword ptr) (to_estate ls) = ok {| escs := lscs ls; emem := lmem ls; evm := vm |}.
        + by rewrite /write_var /= hset.
        have {}heqlr := of_varI heqlr.
        by move=> /(lom_eqv_write_var MSB_CLEAR hloeq) -/(_ _ heqlr).
      move=> [?]; subst aci.
      rewrite /linear_sem.eval_instr => /=; t_xrbindP=> _ wsp vsp hsp htow_sp l hgetpc.
      rewrite heqf.
      t_xrbindP=> ptr /o2rP ptr_eq m1 hm1 /= => hjump.
      apply (imatch_state_step1 (ls' := ls') hnth) => /=.
      + by apply hpc; rewrite /= leqnn addn1 ltnSn.
      rewrite /return_address_from.
      have /= := assemble_get_label_after_pc hass ok_i _ heqf hip _ hgetpc.
      rewrite ok_fd /= => /(_ _ erefl erefl) [] _ ->.
      rewrite -assemble_prog_labels ptr_eq.
      rewrite /eval_PUSH truncate_word_u /=.
      rewrite to_var_rsp in hsp.
      have -> := var_of_regP_eq hloeq hsp htow_sp.
      rewrite /mem_write_mem; case: (hloeq) => /= _ <- _ _ _ _ _ _.
      rewrite hm1 /=; apply: eval_jumpP; last by apply hjump.
      apply: lom_eqv_veneer_kill.
      set vrspi := {| v_var := to_var ad_rsp; v_info := dummy_var_info |}.
      set vmsp := (X in lom_eqv _ {| escs := _; emem := _; evm := X |} _).
      have : write_var vrspi (Vword (wsp -  wrepr reg_size (wsize_size reg_size))) (to_estate ls) = ok {| escs := lscs ls; emem := lmem ls; evm := vmsp |}.
      + rewrite /vmsp /write_var /= /to_estate //= /with_vm /=.
        by have [ ->] := to_var_rsp.
      move=> /(lom_eqv_write_var MSB_CLEAR hloeq) -/(_ ad_rsp erefl).
      by case=> *; constructor => //.
    - move=> hok_i [?]; subst aci; rewrite /linear_sem.eval_instr /=.
      t_xrbindP=> wsp vsp hsp htow_sp ptr ok_ptr r /o2rP ptr_eq hjump.
      apply (imatch_state_step1 (ls' := ls') hnth) => /=.
      + by apply hpc; rewrite /= leqnn addn1 ltnSn.
      rewrite /eval_POP truncate_word_u /=.
      rewrite to_var_rsp in hsp.
      have -> := var_of_regP_eq hloeq hsp htow_sp.
      case: (hloeq) => /= _ <- _ _ _ _ _ _.
      rewrite ok_ptr /=.
      change reg_size with Uptr in ptr.
      replace (decode_label _ ptr) with (Some r);
        last by rewrite -assemble_prog_labels.
      apply: eval_jumpP; last by apply hjump.
      set vi := {| v_var := to_var ad_rsp; v_info := dummy_var_info |}.
      set ls1 := (X in to_estate X).
      have : write_var vi (Vword (wsp +  wrepr reg_size (wsize_size reg_size))) (to_estate ls) = ok {| escs := lscs ls; emem := lmem ls; evm := lvm ls1 |}.
      + rewrite /write_var /= /to_estate //= /with_vm /=.
        by have [ ->] := to_var_rsp.
      move=> /(lom_eqv_write_var MSB_CLEAR hloeq) -/(_ ad_rsp erefl).
      by case=> *; constructor => //.
    - move=> hok_i [?] [?]; subst aci ls'.
      apply (imatch_state_step1 (ls' := (setpc ls (lpc ls).+1)) hnth) => /=.
      + by apply hpc; rewrite /= leqnn addn1 ltnSn.
      eexists; first reflexivity.
      rewrite ok_fd /=; eexists; first eauto.
      constructor => //; rewrite /setpc /=.
      by apply: asm_pos_incr hok_i hac heq hip.
    - move=> k lbl hok_i [?] [?]; subst aci ls'.
      apply (imatch_state_step1 (ls' := (setpc ls (lpc ls).+1)) hnth) => /=.
      + by apply hpc; rewrite /= leqnn addn1 ltnSn.
      eexists; first reflexivity.
      rewrite ok_fd /=; eexists; first eauto.
      constructor => //; rewrite /setpc /=.
      by apply: asm_pos_incr hok_i hac heq hip.
    - move=> r hok_i [?] hi; subst aci.
      apply (imatch_state_step1 (ls' := ls') hnth) => /=.
      + by apply hpc; rewrite /= leqnn addn1 ltnSn.
      by apply: eval_jumpP; last by apply hi.
    - rewrite /linear_sem.eval_instr /=; t_xrbindP=> e hok_i ok_e.
      move => d ok_d ? ptr v ok_v /to_wordI[? [? [? /word_uincl_truncate hptr]]]; subst.
      move=> r /o2rP ptr_eq.
      change reg_size with Uptr in ptr => hdec.
      apply (imatch_state_step1 (ls' := ls') hnth) => /=.
      + by apply hpc; rewrite /= leqnn addn1 ltnSn.
      move: hdec.
      have [v' -> /value_uinclE /= [? [? [-> /hptr /= ->]]]] := eval_assemble_word hloeq ok_e ok_d ok_v.
      rewrite -assemble_prog_labels /= ptr_eq.
      by apply eval_jumpP.
    - move => x lbl hok_i.
      case ok_r_x': (of_var x) => [r|//]; have ok_r_x := of_varI ok_r_x'.
      move=> /= [?] hev; subst aci.
      apply (imatch_state_step1 (ls' := ls') hnth) => /=.
      + by apply hpc; rewrite /= leqnn addn1 ltnSn.
      move: hev; rewrite /linear_sem.eval_instr /=.
      rewrite heqf -assemble_prog_labels.
      t_xrbindP=> ptr /o2rP -> vm ok_vm <-{ls'}.
      eexists; first reflexivity.
      rewrite ok_fd /=; eexists; first by eauto.
      constructor => //=.
      + move: ok_r_x; change x with (v_var (VarI x dummy_var_info)).
        apply: lom_eqv_write_var; first exact: hloeq.
        by rewrite /write_var ok_vm.
      by apply: asm_pos_incr hok_i hac heq hip => /=; rewrite ok_r_x'.
    rewrite /linear_sem.eval_instr => /=.
    t_xrbindP => cnd lbl hok_i cndt ok_c ? b v ok_v ok_b; subst aci.
    case: hloeq => eqscs eqm hrip hd eqr eqrx eqx eqf.
    have [v' ok_v' hvv'] := hagp_eval_assemble_cond hagparams eqr eqf ok_c ok_v.
    case: v ok_v ok_b hvv' => // [ b' | [] // ] ok_b [?]; subst b'.
    rewrite ok_fd /=; case: v' ok_v' => // b1 ok_v' ? h; subst b1.
    apply (imatch_state_step1 (ls' := ls') hnth) => /=.
    + by apply hpc; rewrite /= leqnn addn1 ltnSn.
    move: h.
    rewrite /eval_Jcc; case: b ok_b ok_v' => ok_b ok_v';
      rewrite /eval_cond_mem /=;
      case: (eval_cond _ _) ok_v' => // [ b | [] // ] [->] {b} /=.
    + t_xrbindP => pc ok_pc ?; subst ls' => /=.
      rewrite ok_fd /= (assemble_c_find_label hass ok_pc) /=.
      do 2 (eexists; first reflexivity).
      by constructor => //; apply: find_label_asm_posS ok_pc hass.
    move => [?]; subst ls'; rewrite ok_fd /=.
    do 2!(eexists; first reflexivity).
    constructor => //; rewrite /setpc /=.
    by apply: asm_pos_incr hok_i hac heq hip; rewrite /= ok_c.
  (* The instruction is a declassify: it is compiled to one declassify
     instruction, which emits the same event and leaves the state unchanged. *)
  exists 0.
  case: i hd ok_i haci => li_ii [] //= lvs' op' pes'.
  rewrite /is_Ldeclassify /=.
  case: is_OdeclassifyP => [d'|//] /= [<- <- <- <-] {d lvs op pes}.
  t_xrbindP => honth i hi ?; subst aci.
  rewrite /iasmsem_body hpc; last by rewrite /= leqnn addn1 ltnSn.
  rewrite /ifetch_and_eval /next_is_Declassify hnth /= /is_Declassify /=.
  have hms' : match_state rip (lnext_pc ls) (lfd_body fd) (st_update_next xs xs).
  + constructor => //.
    rewrite /asm_pos /= (onth_split honth).
    rewrite take_cat size_take.
    rewrite (onth_size honth) -(addn1 (lpc _)) lt_nm_n sub_nmn /= take0 assemble_c_cat.
    move: hip; rewrite /asm_pos /assemble_c hac /= => <-.
    by case: (d') hi => ? /= -> /=; rewrite size_cat addn1.
  rewrite /lexec_declassify /asm_exec_declassify bind_bind.
  apply: xrutt_bind_iresult_left => vs hvs.
  rewrite !bind_bind.
  apply: xrutt_bind_iresult_left => ev hev.
  have [da -> hda] :
    exists2 da, is_Declassify_r i = Some da & asm_declassify_event da xs = ok ev.
  + case: d' hi hev {honth} => [aty | len] /= hi hev.
    + case: pes' hvs hi => // e [] //=; t_xrbindP => v hv ? lty hlty a ha <-; subst vs.
      exists (inl (lty, a)) => //.
      apply: (declassify_valP hloeq _ ha hv hev).
      by case: ltype_of_atype hlty => // ? [->].
    case: pes' hvs hi => // -[] // e [] //=; t_xrbindP => v hv ? a ha <-; subst vs.
    exists (inr (len, a)) => //.
    exact: (declassify_memP hloeq ha hv hev).
  rewrite hda /= bind_ret_l !bind_bind.
  have hpre : preRelDeclassify ev ev.
  + by have [ev'] := event_of_opn_eq erefl hev; rewrite hev => -[<-].
  apply xrutt_facts.xrutt_bind with relT; first exact: wkequiv_preRelDeclassify hpre.
  move=> _ _ _; rewrite bind_ret_l.
  apply: xrutt_bind_iresult_left => ls'; rewrite hvs /=.
  move=> hls'; have {hls'} -> : ls' = lnext_pc ls.
  + move: hls'; t_xrbindP => res hres s' hw <-.
    have ? : res = [::]; last subst res.
    + by case: (d') hres => ?; rewrite /exec_sopn /=; t_xrbindP.
    case: lvs' hw {honth} => // -[<-].
    by case: (ls).
  apply xrutt.xrutt_Ret; constructor.
  by rewrite /inv /= ok_fd; exists (lfd_body fd).
Qed.

Lemma imatch_state_sem endpc endpc' ls xs :
  wf_endpc endpc endpc' ->
  inv ls xs ->
  xrutt.xrutt
    (core_logics.errcutoff (is_error wE)) core_logics.nocutoff EPreRel EPostRel
    inv
    (ilsem p (untilpc endpc) ls)
    (iasmsem p' endpc' xs).
Proof using hagparams ok_p' rE_decl_eq.
  move=> hwf hinv; rewrite /ilsem /iasmsem.
  apply xrutt_facts.xrutt_iter_n with inv => //.
  move=> ls' xs'.
  by apply: imatch_state_step.
Qed.

Lemma iasm_gen_exportcall fn ls :
  vm_initialized_on (evm ls) (seq.map var_of_asm_typed_reg callee_saved)
  -> forall xm,
      lom_eqv rip ls xm
  -> xrutt.xrutt
       (core_logics.errcutoff (is_error wE)) core_logics.nocutoff EPreRel EPostRel
       (fun s' xm' =>
         lom_eqv rip s' xm')
       (ilsem_exportcall p fn ls)
       (iasmsem_exportcall p' fn xm).
Proof using hagparams ok_p' rE_decl_eq.
  move=> /allP ok_vm xm M.
  rewrite /ilsem_exportcall /iasmsem_exportcall.
  case ok_fd : (get_fundef (lp_funcs p) fn) => [fd | ] /=; last first.
  + rewrite bind_throw; apply xrutt.xrutt_CutL.
    by rewrite /core_logics.errcutoff /is_error /subevent /resum /fromErr mid12.
  rewrite bind_ret_l.
  have [ fd' ok_fd' ] := ok_get_fundef ok_fd.
  rewrite ok_fd' /= bind_ret_l.
  case/assemble_fdI => ok_sp _ [] c [] ? [] ? [] ok_c ? ? ? ok_call_conv; subst fd' => /=.
  apply xrutt_facts.xrutt_bind with (fun _ _ => True).
  + case: lfd_export => /=.
    + by apply xrutt.xrutt_Ret.
    apply xrutt.xrutt_CutL.
    by rewrite /core_logics.errcutoff /is_error /subevent /resum /fromErr mid12.
  move=> _ _ _.
  set l := ls_export_initial _ _ _ _.
  set s := {| asm_m := xm; asm_f := fn; asm_c := c; asm_ip := 0; |}.
  have hwfend : wf_endpc (fn, size (lfd_body fd)) (fn, size c).
  + by rewrite /wf_endpc /= ok_fd ok_fd' /=.
  have hinv : inv l s.
  + rewrite /inv ok_fd /=; eexists; first eauto.
    constructor => //.
    + by move: M; rewrite /l /s /ls_export_initial /= /to_estate; case: (ls) => //=.
    by rewrite /asm_pos take0.
    have h := [elaborate (eq_ilsem p l (endpc_untilpc (sip:=sip_of_asm_e) ok_fd))].
    rewrite h => {h}.
  rewrite ok_call_conv /= bind_ret_l.
  apply: (xrutt_facts.xrutt_bind (imatch_state_sem hwfend hinv)).
  move=> l' s' [lc _ [M' _ _ _]].
  apply xrutt_facts.xrutt_bind with (fun _ _ => True); last first.
  + by move=> _ _ _; apply xrutt.xrutt_Ret.
  case: allP => saved_registers /=; last first.
  + apply xrutt.xrutt_CutL.
    by rewrite /core_logics.errcutoff /is_error /subevent /resum /fromErr mid12.
  set all' := all _ _.
  suff -> : all' by apply xrutt.xrutt_Ret.
  rewrite /all'; apply /allP.
  move=> r hr.
  assert (H: var_of_asm_typed_reg r \in seq.map var_of_asm_typed_reg callee_saved).
  + by apply/in_map; exists r => //; apply/InP.
  move: H => {} hr.
  have /saved_registers/value_eqb_eq E1 : (var_of_asm_typed_reg r) \in Sv.elements (sv_of_list var_of_asm_typed_reg callee_saved).
  + by apply/Sv_elemsP/sv_of_listP.
  case: M => /= _ _ _ _ Mr Mrx Mxr Mf.
  case: M' => /= _ _ _ _ Mr' Mrx' Mxr' Mf'.
  assert (h1 := Vm.getP (evm ls) (var_of_asm_typed_reg r)).
  move/ok_vm: hr h1.
  case: r E1 => r /= E1;
    [ move: (Mr' r) (Mr r) | move: (Mrx' r) (Mrx r) | move: (Mxr' r) (Mxr r) | move: (Mf' r) (Mf r) ];
    rewrite /get_var E1.
  1-3: by move=> + + + /compat_valEl /= h;
   case h => [-> //| [ws' [w ->]]] hle1 /= X' X /is_okP[] ? /truncate_wordP []
   /(cmp_le_antisym hle1) ? _; subst ws';
   rewrite -(word_uincl_eq X) -(word_uincl_eq X').
  move=> + + + /compat_valEl /= h /=.
  case h => [-> //| [b ->]] /=.
  by case: (asm_flag s' r) => //= _ <-; case: (asm_flag xm r) => //= _ <-.
Qed.

End ITREE.


Section VMAP_SET_VARS.

  Context {t : ltype} {T: Type} {tS:ToString t T}  {tI:ToIdent T}.
  Let T_eqType := @ceqT_eqType T _. Canonical T_eqType.
  Context (fromT: T -> sem_olt t).

  Definition vmap_set_vars : Vm.t -> seq T -> Vm.t :=
    foldl (fun vm x => vm.[to_var x <- oto_val (fromT x)]).

  Lemma get_var_vmap_set_vars_other vm xs y :
    all (fun x => to_var x != y) xs
    -> (vmap_set_vars vm xs).[y] = vm.[y].
  Proof. by elim: xs vm => // x xs ih vm /= /andP[] x_neq_y /ih ->; apply: Vm.setP_neq. Qed.


  Lemma get_var_vmap_set_vars_other_type vm xs y :
    vtype y != atype_of_ltype t ->
    (vmap_set_vars vm xs).[y] = vm.[y].
  Proof.
    move=> /eqP neqt; apply: get_var_vmap_set_vars_other.
    by apply/allP => x _; apply/eqP => ?; subst y.
  Qed.

  Lemma get_var_vmap_set_vars_finite vm xs y :
    Finite.axiom xs ->
    (vmap_set_vars vm xs).[to_var y] = oto_val (fromT y).
  Proof.
    move=> finT; move: vm.
    have {finT} : y \in xs.
    - by rewrite -has_pred1 has_count finT.
    elim: xs => // x xs; rewrite inE.
    case y_xs: (y \in xs).
    - move=> /(_ erefl) ih _ vm; exact: ih.
    rewrite orbF => _ /eqP <-{x} vm /=.
    rewrite get_var_vmap_set_vars_other.
    +  by rewrite Vm.setP_eq vm_truncate_val_eq // type_of_oto_val atype_of_ltypeP.
    apply/allP => x x_xs.
    apply/eqP => h; have ? := inj_to_var h.
    subst x.
    by rewrite x_xs in y_xs.
  Qed.

End VMAP_SET_VARS.

Definition vmap_of_asm_mem
  (sp : word Uptr) (rip rsp : Ident.ident) (s : asmmem) :=

  let pword_of_reg r   := (asm_reg s r : sem_olt (lword reg_size)) in
  let pword_of_regx rx := (asm_regx s rx: sem_olt (lword reg_size)) in
  let pword_of_xreg xr := (asm_xreg s xr: sem_olt (lword xreg_size)) in
  let pbool_of_flag f  := (if asm_flag s f is Def b then Some b else None : sem_olt lbool) in
  let vm := Vm.init.[mk_ptr rsp <- Vword sp]
                   .[mk_ptr rip <- Vword (asm_rip s)] in
  let vm := vmap_set_vars pword_of_reg vm registers in
  let vm := vmap_set_vars pword_of_regx vm registerxs in
  let vm := vmap_set_vars pword_of_xreg vm xregisters in
  let vm := vmap_set_vars (t := lbool) pbool_of_flag vm rflags in
  vm.

Definition get_typed_reg_value (st : asmmem) (r : asm_typed_reg) : value :=
  match r with
  | ARReg r => Vword (asm_reg  st r)
  | ARegX r => Vword (asm_regx st r)
  | AXReg r => Vword (asm_xreg st r)
  | ABReg r => of_rbool (asm_flag st r)
  end.

Definition get_typed_reg_values st rs : values :=
  map (get_typed_reg_value st) rs.

Lemma get_var_vmap_of_asm_mem sp rip rsp s (r : asm_typed_reg) :
  (vmap_of_asm_mem sp rip rsp s).[var_of_asm_typed_reg r] = get_typed_reg_value s r.
Proof.
  rewrite /vmap_of_asm_mem.
  assert (h := lword_reg_neq_xreg).
  case: r => r.
  all: repeat (rewrite get_var_vmap_set_vars_other_type; last done).
  + rewrite get_var_vmap_set_vars_other.
    + rewrite get_var_vmap_set_vars_finite //=; exact cenumP.
    by apply/allP => /= x _; rewrite eq_sym; apply/eqP/to_var_reg_neq_regx.
  + by rewrite get_var_vmap_set_vars_finite //=; exact: cenumP.
  + by rewrite get_var_vmap_set_vars_finite //=; exact: cenumP.
  by rewrite get_var_vmap_set_vars_finite /=;[case: (asm_flag s r)| exact: cenumP].
Qed.

Definition estate_of_asm_mem
  (sp : word Uptr) (rip rsp : Ident.ident) (s : asmmem) : estate :=
  {| escs := asm_scs s; emem := asm_mem s; evm := vmap_of_asm_mem sp rip rsp s; |}.

Lemma lom_eqv_estate_of_asm_mem sp rip rsp s :
  disj_rip (mk_ptr rip)
  -> lom_eqv (mk_ptr rip) (estate_of_asm_mem sp rip rsp s) s.
Proof.
  case => rip_not_reg rip_not_regx rip_not_xreg rip_not_flag.
  split => //=.
  - rewrite /vmap_of_asm_mem.
    rewrite get_var_vmap_set_vars_other_type //.
    rewrite get_var_vmap_set_vars_other_type;
      last exact: lword_reg_neq_xreg.
    rewrite get_var_vmap_set_vars_other; last first.
    + apply/allP => /= r _; apply/eqP. exact: rip_not_regx.
    rewrite get_var_vmap_set_vars_other; last first.
    + apply/allP => /= r _; apply/eqP. exact: rip_not_reg.
    by rewrite Vm.setP_eq //= cmp_le_refl.
  - by move => r; rewrite (get_var_vmap_of_asm_mem _ _ _ _ (ARReg r)).
  - by move => r; rewrite (get_var_vmap_of_asm_mem _ _ _ _ (ARegX r)).
  - by move => r; rewrite (get_var_vmap_of_asm_mem _ _ _ _ (AXReg r)).
  by move => r; rewrite (get_var_vmap_of_asm_mem _ _ _ _ (ABReg r)).
Qed.

End PROG.

Lemma lom_eqv_ext rip s xs vm :
  (evm s =1 vm)%vm ->
  lom_eqv rip s xs ->
  lom_eqv rip (with_vm s vm) xs.
Proof.
  move=> heq [] h1 h2 h3 h4 h5 h6 h7 h8; split => //=;
   first (by rewrite -heq);
   by move=> r; rewrite -heq; auto.
Qed.

Definition sem_sopn_t '(o, xs, es) s :=
  Let args := sem_rexprs s es in
  Let res := exec_sopn (Oasm (BaseOp o)) args in
  write_lexprs xs res s.

Definition sem_sopns := foldM sem_sopn_t.

(* We take [assemble_cond_spec] explicitly because this lemma is useful to prove
   [hagp_assemble_extra_op]. *)
Lemma assemble_opsP rip ii ops ops' m m' s :
  assemble_cond_spec ->
  mapM (assemble_asm_args agparams rip ii) ops = ok ops' ->
  all (fun '(op, xs, es) => if fst op is None then true else false) ops ->
  sem_sopns m ops = ok m' ->
  lom_eqv rip m s ->
  exists2 s',
    foldM (fun '(op, asm_args) => eval_op op asm_args) s ops' = ok s'
    & lom_eqv rip m' s'.
Proof.
  move=> hcond.
  elim: ops ops' s m => [| [[[[]// o] xs] es] ops hrec ] /= ops' s m.
  + by move=> [<-] _ [<-] hlo /=; eexists; eauto.
  t_xrbindP=> -[op args] hass ops'' hmap <- hall m1 ves hes vxs hex hw hsem hlo.
  have h := assemble_asm_opI hass; case: h => hca hcd hidc -> /= {hass}.
  have [s1] := compile_asm_opn_aux hcond hes hex hw hca hcd hidc hlo.
  rewrite /eval_op /= => ->; apply: hrec hmap hall hsem.
Qed.

End ASM_EXTRA.
