From ITree Require Import ITree ITreeFacts.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
Require Import compiler_util psem psem_facts.
Require Import toec_remove_holes.

Section SYNTAX.

Context (fresh_var_ident : v_kind -> instr_info -> PrimInt63.int -> string -> atype -> Ident.ident).
Context (fii : instr_info) (X : Sv.t).

Lemma toec_remove_holes_lvalP ii acc x acc' x' :
  toec_remove_holes_lval fresh_var_ident fii X ii acc x = ok (acc', x') ->
  x' = x \/ exists vi (y : var_i), [/\ x = Lnone vi (vtype y), x' = Lvar y & ~ Sv.In y X].
Proof.
  case: x => [vi ty | > | > | > | >] /=.
  - t_xrbindP=> /Sv_memP hfresh _ <-.
    right; exists vi, (VarI (toec_remove_holes_fresh fresh_var_ident fii acc ty) vi).
    by split => //=; SvD.fsetdec.
  all: by move=> [_ ->]; left.
Qed.

End SYNTAX.

Section PROOF.

#[local] Existing Instance progUnit.

Context
  {asm_op syscall_state : Type}
  {wa : WithAssert}
  {ep : EstateParams syscall_state}
  {spp : SemPexprParams}
  {sip : SemInstrParams asm_op syscall_state}.

#[local] Existing Instance nosubword.
#[local] Existing Instance indirect_c.

Context (fresh_var_ident : v_kind -> instr_info -> PrimInt63.int -> string -> atype -> Ident.ident).

Context (p p' : prog) (ev : extra_val_t).
Hypothesis Hp : toec_remove_holes_prog fresh_var_ident p = ok p'.

Lemma toec_remove_holes_fun_inv f f' :
  toec_remove_holes_fun fresh_var_ident f = ok f' ->
  [/\ f_info f = f_info f', f_contract f = f_contract f', f_tyin f = f_tyin f',
      f_params f = f_params f', f_tyout f = f_tyout f', f_res f = f_res f'
    & f_extra f = f_extra f'].
Proof. apply: rbindP => c Hc [= <-]. by case: f Hc. Qed.

Lemma toec_remove_holes_eq_globs : p_globs p' = p_globs p.
Proof using Hp. by apply: rbindP Hp => fs Hfs [= <-]. Qed.

Lemma toec_remove_holes_eq_extra : p_extra p' = p_extra p.
Proof using Hp. by apply: rbindP Hp => fs Hfs [= <-]. Qed.

Lemma toec_remove_holes_get_fundef fn :
  if get_fundef (p_funcs p) fn is Some fd then
    exists2 fd', toec_remove_holes_fun fresh_var_ident fd = ok fd'
               & get_fundef (p_funcs p') fn = Some fd'
  else get_fundef (p_funcs p') fn = None.
Proof using Hp.
  apply: rbindP Hp => p'0 Hp' [= <-] /=.
  exact: get_map_cfprog_name_gen_aux fn Hp'.
Qed.

Lemma toec_remove_holes_sem_pre fn fs :
  sem_pre p' fn fs = ok tt -> sem_pre p fn fs = ok tt.
Proof using Hp.
  rewrite /sem_pre toec_remove_holes_eq_globs.
  move: (toec_remove_holes_get_fundef fn).
  case: get_fundef => [fd [fd' hfd ->] | -> //].
  by case: (toec_remove_holes_fun_inv hfd) => _ -> ->.
Qed.

Lemma toec_remove_holes_sem_post fn vs fr :
  sem_post p' fn vs fr = ok tt -> sem_post p fn vs fr = ok tt.
Proof using Hp.
  rewrite /sem_post toec_remove_holes_eq_globs.
  move: (toec_remove_holes_get_fundef fn).
  case: get_fundef => [fd [fd' hfd ->] | -> //].
  by case: (toec_remove_holes_fun_inv hfd) => _ -> ->.
Qed.

Lemma toec_remove_holes_lval_write {wdb : enforce_defined_variables} gd fii X ii acc x acc' x' v :
  toec_remove_holes_lval fresh_var_ident fii X ii acc x = ok (acc', x') ->
  Sv.Subset (vars_lval x) X ->
  wrequiv (st_eq_on X)
    (fun t => write_lval gd x' v t) (fun s => write_lval gd x v s) (st_eq_on X).
Proof using wa.
  rewrite /vars_lval => /toec_remove_holes_lvalP [-> hsub | [vi [y [-> -> hfresh]]] _].
  - have hx : Sv.Subset (read_rv x) X by SvD.fsetdec.
    apply: wrequiv_weaken (write_lval_st_eq_on hx) => //.
    by apply: st_eq_onI; SvD.fsetdec.
  - move=> t s t' /st_relP [-> hvm] /write_varP [-> hdb htr].
    exists (with_vm t (evm s)); first by rewrite /= /write_none htr hdb.
    split => //= z hz.
    rewrite Vm.setP_neq ?hvm //.
    by apply/eqP => ?; subst z.
Qed.

Lemma toec_remove_holes_lvals_write {wdb : enforce_defined_variables} gd fii X ii xs xs' vs :
  toec_remove_holes_lvals fresh_var_ident fii X ii xs = ok xs' ->
  Sv.Subset (vars_lvals xs) X ->
  wrequiv (st_eq_on X)
    (fun t => write_lvals gd t xs' vs) (fun s => write_lvals gd s xs vs) (st_eq_on X).
Proof using wa.
  rewrite /toec_remove_holes_lvals; t_xrbindP=> -[acc' xs1] hxs [<-] {xs'}.
  elim: xs Sv.empty acc' xs1 vs hxs => [|x xs ih] acc acc' xs' vs /=.
  - move=> [_ <-] _.
    by case: vs => [|v vs]; [exact: wrequiv_ok | exact: wrequiv_err].
  t_xrbindP=> -[acc1 x'] hx -[acc2 xs1] hxs _ <-.
  rewrite vars_lvals_cons => hsub.
  case: vs => [|v vs] /=; first exact: wrequiv_err.
  apply: wrequiv_bind.
  - by apply: (toec_remove_holes_lval_write hx); SvD.fsetdec.
  - by apply: ih hxs _; SvD.fsetdec.
Qed.

Lemma toec_remove_holes_upd_estate {wdb : enforce_defined_variables} gd fii X ii xs xs' fs :
  toec_remove_holes_lvals fresh_var_ident fii X ii xs = ok xs' ->
  Sv.Subset (vars_lvals xs) X ->
  wrequiv (st_eq_on X) (upd_estate gd xs' fs) (upd_estate gd xs fs) (st_eq_on X).
Proof using wa.
  move=> h hsub t s t' [_ _ hvm].
  by apply: (toec_remove_holes_lvals_write h hsub); split.
Qed.

#[local] Lemma checker_st_eq_onP' : Checker_eq p' p checker_st_eq_on.
Proof using Hp. by apply checker_st_eq_onP; rewrite toec_remove_holes_eq_globs. Qed.
#[local] Lemma checker_a_st_eq_onP' : Checker_a_eq p' p checker_a_st_eq_on.
Proof using Hp. by apply checker_a_st_eq_onP; rewrite toec_remove_holes_eq_globs. Qed.

#[local] Hint Resolve checker_st_eq_onP' checker_a_st_eq_onP' : core.

Context {E E0 : Type -> Type} {wE : with_Error E E0} {rE : EventRels E0}.

Let Pi (i : instr) :=
  forall fii X i', Sv.Subset (vars_I i) X ->
  toec_remove_holes_i fresh_var_ident fii X i = ok i' ->
  wequiv_rec p' p ev ev eq_spec (st_eq_on X) [:: i'] [:: i] (st_eq_on X).

Let Pi_r (ir : instr_r) := forall ii, Pi (MkI ii ir).

Let Pc (c : cmd) :=
  forall fii X c', Sv.Subset (vars_c c) X ->
  mapM (toec_remove_holes_i fresh_var_ident fii X) c = ok c' ->
  wequiv_rec p' p ev ev eq_spec (st_eq_on X) c' c (st_eq_on X).

Lemma toec_remove_holes_body : forall c, Pc c.
Proof using Hp.
  apply (cmd_rect (Pr := Pi_r) (Pi := Pi) (Pc := Pc)).
  - done.
  - move=> fii X c' _ [<-].
    by apply wequiv_nil.
  - move=> i c hi hc fii X c'; rewrite vars_c_cons => hsub /=.
    t_xrbindP=> i' hi' c1 hc1 <-.
    rewrite -(cat1s i') -(cat1s i); apply wequiv_cat with (st_eq_on X).
    + by apply: hi hi'; SvD.fsetdec.
    + by apply: hc hc1; SvD.fsetdec.
  - move=> x tg ty e ii fii X i'; rewrite vars_I_assgn => hsub /=.
    t_xrbindP=> _ [acc x'] hx [<-] <-.
    apply wequiv_assgn_eq.
    + apply: (echeck_eP (cu := checker_st_eq_onP') (d' := X)).
      by split => //; rewrite /read_es /=; SvD.fsetdec.
    + move=> v; rewrite toec_remove_holes_eq_globs.
      by apply: (toec_remove_holes_lval_write hx); SvD.fsetdec.
  - move=> xs tg o es ii fii X i'; rewrite vars_I_opn => hsub /=.
    t_xrbindP=> _ xs' hxs <- <-.
    apply wequiv_opn_eq => //; rewrite toec_remove_holes_eq_globs.
    + by apply: read_es_st_eq_on; SvD.fsetdec.
    + by move=> vs; apply: (toec_remove_holes_lvals_write hxs); SvD.fsetdec.
  - move=> xs o es ii fii X i'; rewrite vars_I_syscall => hsub /=.
    t_xrbindP=> _ xs' hxs <- <-.
    apply wequiv_syscall_eq.
    + by move=> t s [].
    + by rewrite toec_remove_holes_eq_globs; apply: read_es_st_eq_on; SvD.fsetdec.
    + exact: wrequiv_eq.
    + move=> fs; rewrite toec_remove_holes_eq_globs.
      by apply: (toec_remove_holes_upd_estate hxs); SvD.fsetdec.
  - move=> a ii fii X i'; rewrite vars_I_assert => hsub [<-].
    apply wequiv_assert_rel_eq with checker_a_st_eq_on => //.
    by split => //; SvD.fsetdec.
  - move=> e c1 c2 hc1 hc2 ii fii X i'; rewrite vars_I_if => hsub /=.
    t_xrbindP=> _ c1' hc1' c2' hc2' <- <-.
    apply wequiv_if_rel_eq with checker_st_eq_on X X X => //.
    + by split => //; SvD.fsetdec.
    + by apply: hc1 hc1'; SvD.fsetdec.
    + by apply: hc2 hc2'; SvD.fsetdec.
  - move=> v dir lo hi c hc ii fii X i'; rewrite vars_I_for => hsub /=.
    t_xrbindP=> _ c' hc' <- <-.
    apply wequiv_for_rel_eq with checker_st_eq_on X X => //.
    + by split => //; rewrite /read_es /= read_eE; SvD.fsetdec.
    + by split => //; SvD.fsetdec.
    + by apply: hc hc'; SvD.fsetdec.
  - move=> a c1 e info c2 hc1 hc2 ii fii X i'; rewrite vars_I_while => hsub /=.
    t_xrbindP=> _ c1' hc1' c2' hc2' <- <-.
    apply wequiv_while_rel_eq with checker_st_eq_on X => //.
    + by split => //; SvD.fsetdec.
    + by apply: hc1 hc1'; SvD.fsetdec.
    + by apply: hc2 hc2'; SvD.fsetdec.
  - move=> xs f es ii fii X i'; rewrite vars_I_call => hsub /=.
    t_xrbindP=> _ xs' hxs <- <-.
    apply wequiv_call_eq_wa.
    + by rewrite toec_remove_holes_eq_globs; apply: read_es_st_eq_on; SvD.fsetdec.
    + move=> t s vs [hscs hmem _]; rewrite /mk_fstate hscs hmem.
      exact: toec_remove_holes_sem_pre.
    + by move=> t s vs [hscs hmem _]; rewrite /mk_fstate hscs hmem.
    + by move=> ?? [_ ->]; exact: wequiv_fun_rec.
    + exact: toec_remove_holes_sem_post.
    + move=> fs; rewrite toec_remove_holes_eq_globs.
      by apply: (toec_remove_holes_upd_estate hxs); SvD.fsetdec.
Qed.

Lemma toec_remove_holes_l fn :
  wiequiv_f p' p ev ev (rpreF (eS := eq_spec)) fn fn (rpostF (eS := eq_spec)).
Proof using Hp.
  apply wequiv_fun_ind_wa => {}fn _ fs' fs [<- <-] fd' hfd'.
  move: (toec_remove_holes_get_fundef fn).
  case: get_fundef => [fd [fd'' hfd] | ]; last by rewrite hfd'.
  rewrite hfd' => -[?]; subst fd''.
  have [_ _ htyin hparams htyout hres hextra] := toec_remove_holes_fun_inv hfd.
  exists fd => // hpre.
  split; first exact: toec_remove_holes_sem_pre.
  move=> s hinit; exists s.
  - by apply: eq_initialize hinit; rewrite ?toec_remove_holes_eq_extra.
  exists (st_eq_on (vars_fd fd)), (st_eq_on (vars_fd fd)); split => //.
  - move: hfd; rewrite /toec_remove_holes_fun; t_xrbindP=> c hc <-.
    by apply: toec_remove_holes_body hc; rewrite /vars_fd; SvD.fsetdec.
  - apply: wrequiv_weaken (st_eq_on_finalize (esym htyout) (esym hextra) (esym hres)) => //.
    apply: st_eq_onI.
    by rewrite -hres /vars_fd; SvD.fsetdec.
  - by move=> fr1 fr2 ->; exact: toec_remove_holes_sem_post.
Qed.

End PROOF.
