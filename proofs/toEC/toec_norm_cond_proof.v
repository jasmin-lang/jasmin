From mathcomp Require Import ssreflect ssrfun ssrbool eqtype.
Require Import compiler_util psem.
Require Import toec_norm_cond.
Import Utf8.

Section PROOF.

#[local] Existing Instance progUnit.

Context
  {asm_op syscall_state : Type}
  {wa : WithAssert}
  {ep : EstateParams syscall_state}
  {spp : SemPexprParams}
  {sip : SemInstrParams asm_op syscall_state}.

#[local] Existing Instance sCP_unit.
#[local] Existing Instance nosubword.
#[local] Existing Instance indirect_c.

Context {E E0 : Type -> Type} {wE : with_Error E E0}
  {sD : Declassify_subevent E0} {rE : EventRels E0}
  {rE_decl_eq : EventRels_decl_eq rE}.

Context (p : prog) (ev : extra_val_t).

Notation p' := (norm_cond_prog p).

Definition check_es_nc (_ : unit) (es1 es2 : pexprs) (_ : unit) := es1 = map norm_cond_e es2.

Definition check_lvals_nc (_ : unit) (xs1 xs2 : lvals) (_ : unit) := xs1 = map norm_cond_lv xs2.

Lemma check_esP_rel_nc d es1 es2 d' :
  check_es_nc d es1 es2 d' -> forall s1 s2, st_eq d s1 s2 -> st_eq d' s1 s2.
Proof. done. Qed.

Definition checker_nc : Checker_e st_eq :=
  {| check_es := check_es_nc;
     check_lvals := check_lvals_nc;
     check_esP_rel := check_esP_rel_nc |}.

Definition check_a_nc (_ : unit) (a1 a2 : eassert) (_ : unit) :=
  a1 = norm_cond_ea a2.

Lemma check_aP_rel_nc d a1 a2 d' :
  check_a_nc d a1 a2 d' -> forall s1 s2, st_eq d s1 s2 -> st_eq d' s1 s2.
Proof. done. Qed.

Definition checker_a_nc : Checker_a st_eq :=
  {| check_a := check_a_nc;
     check_aP_rel := check_aP_rel_nc |}.

(* The normalisation preserves the semantics in either mode: the program is
   run in its mode, its assertions in the total mode. *)
Section MODE.

Context {sm : SemMode}.

Lemma sem_sop2_typed_gt k w1 w2 :
  sem_sop2_typed (Olt k) w2 w1 = sem_sop2_typed (Ogt k) w1 w2.
Proof.
  case: k w1 w2 => [|sg ws] w1 w2.
  - by rewrite /sem_sop2_typed /mk_sem_op /= Z.gtb_ltb.
  - by [].
Qed.

Lemma sem_sop2_typed_ge k w1 w2 :
  sem_sop2_typed (Ole k) w2 w1 = sem_sop2_typed (Oge k) w1 w2.
Proof.
  case: k w1 w2 => [|sg ws] w1 w2.
  - by rewrite /sem_sop2_typed /mk_sem_op /= Z.geb_leb.
  - by [].
Qed.

Lemma sem_sop2_gt k v1 v2 v :
  sem_sop2 (Olt k) v2 v1 = ok v -> sem_sop2 (Ogt k) v1 v2 = ok v.
Proof.
  rewrite /sem_sop2.
  t_xrbindP => w2 hw2 w1 hw1 r hr <-.
  rewrite sem_sop2_typed_gt in hr.
  by rewrite hw1 hw2 /rbind hr.
Qed.

Lemma sem_sop2_ge k v1 v2 v :
  sem_sop2 (Ole k) v2 v1 = ok v -> sem_sop2 (Oge k) v1 v2 = ok v.
Proof.
  rewrite /sem_sop2.
  t_xrbindP => w2 hw2 w1 hw1 r hr <-.
  rewrite sem_sop2_typed_ge in hr.
  by rewrite hw1 hw2 /rbind hr.
Qed.

Lemma norm_cond_esP (wdb : enforce_defined_variables) gd s :
  (forall e v,
     sem_pexpr gd s (norm_cond_e e) = ok v -> sem_pexpr gd s e = ok v) /\
  (forall es vs,
     sem_pexprs gd s (map norm_cond_e es) = ok vs -> sem_pexprs gd s es = ok vs).
Proof.
  apply pexprs_ind_pair.
  constructor => //.
  - move => e He es Hes vs /=.
    t_xrbindP => v' Hv' vs' Hvs' <-.
    by rewrite (He _ Hv') (Hes _ Hvs').
  - move=> > He v /=.
    apply rbindP => - [] // ? ? ->.
    t_xrbindP => > Hz Hzi ? Hw Hwv.
    by rewrite (He _ Hz) /= Hzi /= Hw /= Hwv.
  - move=> > He v /=.
    apply rbindP => - [] // ? ? ->.
    t_xrbindP => > Hz Hzi ? Hw Hwv.
    by rewrite (He _ Hz) /= Hzi /= Hw /= Hwv.
  - move=> > He v /=.
    t_xrbindP => z vz Hvz Hvz_ptr z1 Hz1 Hz1v.
    by rewrite (He _ Hvz) /= Hvz_ptr /= Hz1 /= Hz1v /=.
  - move=> > He v /=.
    t_xrbindP => v' Hv' Hop.
    by rewrite (He _ Hv') /= Hop.
  - move=> op e1 He1 e2 He2 v.
    have hdflt :
      sem_pexpr gd s (Papp2 op (norm_cond_e e1) (norm_cond_e e2)) = ok v ->
      sem_pexpr gd s (Papp2 op e1 e2) = ok v.
    + rewrite /=.
      by t_xrbindP => v1 /He1 -> v2 /He2 -> /=.
    case: op hdflt => // k _ /=.
    + t_xrbindP => v2 /He2 -> v1 /He1 -> /=.
      exact: sem_sop2_gt.
    + t_xrbindP => v2 /He2 -> v1 /He1 -> /=.
      exact: sem_sop2_ge.
  - move=> os es Hes v /=.
    t_xrbindP => vs Hvs <-.
    change (Let vs' := sem_pexprs gd s es in
            sem_opN os vs' = sem_opN os vs).
    by rewrite (Hes _ Hvs).
  -move=> t e He e1 He1 e2 He2 v /=.
   t_xrbindP => b vb Hvb Hb_vb z1 zv1 Hz1 Hzv1 z2 zv2 Hz2 Hzv2 <-.
   by rewrite (He _ Hvb) (He1 _ Hz1) (He2 _ Hz2) /= Hb_vb Hzv1 Hzv2.
Qed.

Lemma norm_cond_lvP (wdb : enforce_defined_variables) gd s x v s' :
  write_lval gd (norm_cond_lv x) v s = ok s' -> write_lval gd x v s = ok s'.
Proof.
  case: x => [vi ty | x | al ws vi e | al aa ws x e | aa ws len x e] //=.
  - apply: rbindP => a.
    by apply: rbindP => w /(norm_cond_esP _ _ _).1 -> /= ->.
  - apply: on_arr_varP => n t _ hget.
    rewrite /on_arr_var hget /=.
    apply: rbindP => i.
    by apply: rbindP => w /(norm_cond_esP _ _ _).1 -> /= ->.
  - apply: on_arr_varP => n t _ hget.
    rewrite /on_arr_var hget /=.
    apply: rbindP => i.
    by apply: rbindP => w /(norm_cond_esP _ _ _).1 -> /= ->.
Qed.

Lemma norm_cond_lvsP (wdb : enforce_defined_variables) gd s xs vs s' :
  write_lvals gd s (map norm_cond_lv xs) vs = ok s' -> write_lvals gd s xs vs = ok s'.
Proof.
  elim: xs vs s => [|x xs ih] [|v vs] s //=.
  by t_xrbindP => s1 /norm_cond_lvP -> /ih.
Qed.

End MODE.

Lemma checker_ncP : Checker_eq p' p checker_nc.
Proof.
  constructor.
  - move=> wdb ? [] es' es [] /wdb_ok_eq -> ->.
    move=> s1 s2 vs hst h.
    have [vs' h2 ->] := st_eq_sem_pexprs erefl hst h.
    exists vs' => //.
    exact: (norm_cond_esP _ _ _).2.
  - move=> wdb ? [] xs' xs [] /wdb_ok_eq -> -> vs.
    move=> s1 s2 s1' hst /norm_cond_lvsP h.
    apply: (st_eq_write_lvals erefl tt hst h).
Qed.

Lemma norm_cond_eaP gd s a b :
  sem_eassert gd s (norm_cond_ea a) = ok b -> sem_eassert gd s a = ok b.
Proof.
  have [he -] := norm_cond_esP (sm := total) true gd s.
  rewrite /sem_pexprs => hes.
  elim: a b => [e | o es | x | e1 e2 | a1 ih1 a2 ih2] b /=.
  - by apply: rbindP => v /he -> /=.
  - by apply: rbindP => vs /hes -> /=.
  - by [].
  - apply: rbindP => lo.
    apply: rbindP => v1 /he -> /= -> /=.
    apply: rbindP => sz.
    by apply: rbindP => v2 /he -> /= -> /=.
  - apply: rbindP => b1 /ih1 -> /=.
    by apply: rbindP => b2 /ih2 -> /=.
Qed.

Lemma norm_cond_aP gd s a :
  sem_assert gd s (norm_cond_a a) = ok tt -> sem_assert gd s a = ok tt.
Proof.
  rewrite /sem_assert.
  by t_xrbindP => -> /= b /norm_cond_eaP -> ->.
Qed.

Lemma norm_cond_asP gd s asts z :
  mapM (sem_assert gd s) (map norm_cond_a asts) = ok z
  -> mapM (sem_assert gd s) asts = ok z.
Proof.
  elim: asts z => [// | a asts ih] z /=.
  by t_xrbindP => /norm_cond_aP -> zs /ih -> <-.
Qed.

Lemma checker_a_ncP : Checker_a_eq p' p checker_a_nc.
Proof.
  constructor.
  move=> [] ? a [] ->.
  move=> s1 s2 b hst h.
  have [b' h2 ->] := st_eq_sem_eassert erefl hst h.
  exists b' => //.
  exact: norm_cond_eaP.
Qed.

#[local] Hint Resolve checker_ncP checker_a_ncP : core.

Lemma norm_cond_sem_pre fn fs :
  sem_pre p' fn fs = ok tt -> sem_pre p fn fs = ok tt.
Proof.
  rewrite /sem_pre get_map_prog_name.
  case: get_fundef => [fd | //].
  case: assert_allowed => //=.
  case: f_contract => [fc /= | //].
  by t_xrbindP => vargs -> /= s -> /= zs /norm_cond_asP ->.
Qed.

Lemma norm_cond_sem_post fn vs fr :
  sem_post p' fn vs fr = ok tt -> sem_post p fn vs fr = ok tt.
Proof.
  rewrite /sem_post get_map_prog_name.
  case: get_fundef => [fd | //].
  case: assert_allowed => //=.
  case: f_contract => [fc /= | //].
  by t_xrbindP => vargs -> /= s -> /= s' -> /= zs /norm_cond_asP ->.
Qed.

Let Pi (i : instr) :=
  wequiv_rec p' p ev ev eq_spec (st_eq tt) [:: norm_cond_i i] [:: i] (st_eq tt).

Let Pi_r (i : instr_r) := forall ii, Pi (MkI ii i).

Let Pc (c : cmd) :=
  wequiv_rec p' p ev ev eq_spec (st_eq tt) (map norm_cond_i c) c (st_eq tt).

Lemma norm_cond_cP c : Pc c.
Proof using rE_decl_eq.
  move: c.
  apply (cmd_rect (Pr := Pi_r) (Pi := Pi) (Pc := Pc)).
  - by [].
  - by apply wequiv_nil.
  - move=> i c hi hc.
    by apply wequiv_cons with (st_eq tt).
  - move=> x tg ty e ii.
    by apply wequiv_assgn_rel_eq_R with checker_nc tt.
  - move=> xs tg o es ii.
    apply wequiv_opn_rel_eq with checker_nc tt => //.
    exact: EventRels_decl_recCall.
  - move=> xs o es ii.
    apply wequiv_syscall_rel_eq_core with checker_nc tt => //.
    exact: wrequiv_eq.
  - move=> a ii.
    by apply wequiv_assert_rel_eq with checker_a_nc.
  - move=> e c1 c2 hc1 hc2 ii.
    by apply wequiv_if_rel_eq with checker_nc tt tt tt.
  - move=> x dir lo hi c hc ii.
    by apply wequiv_for_rel_eq with checker_nc tt tt.
  - move=> a c1 e ii' c2 hc1 hc2 ii.
    by apply wequiv_while_rel_eq with checker_nc tt.
  move=> xs f es ii.
  apply wequiv_call_rel_eq_wa with checker_nc tt => //.
  - move=> s1 s2 vs [hscs hmem _].
    rewrite /mk_fstate hscs hmem.
    exact: norm_cond_sem_pre.
  - move=> fs1 fs2 <-.
    exact: wequiv_fun_rec.
  move=> vs fr.
  exact: norm_cond_sem_post.
Qed.

Lemma norm_cond_l fn :
  wiequiv_f p' p ev ev (rpreF (eS := eq_spec)) fn fn (rpostF (eS := eq_spec)).
Proof using rE_decl_eq.
  apply wequiv_fun_ind_wa => {}fn fn' fs' fs.
  move=> [<- <-] fd'.
  rewrite get_map_prog_name.
  case: get_fundef => [fd | //] [<-].
  exists fd => // hsem.
  split.
  - exact: norm_cond_sem_pre.
  move=> s hinit.
  exists s => //.
  exists (st_eq tt), (st_eq tt).
  split.
  - exact: st_eq_refl.
  - exact: norm_cond_cP.
  - exact: st_eq_finalize.
  move=> fr' fr ->.
  exact: norm_cond_sem_post.
Qed.

End PROOF.
