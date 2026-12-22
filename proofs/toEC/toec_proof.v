From mathcomp Require Import ssreflect ssrfun ssrbool eqtype.
Require Import compiler_util psem psem_facts.
Require Import arch_decl arch_decl_facts arch_extra sem_params_of_arch_extra safety_cond_facts.
Require Import toec_prog toec_for_proof toec_while_proof normalize_calls_proof toec_zeroext_proof toec_remove_holes_proof
  for_to_while_proof toec_cast toec_cast_proof toec_norm_cond_proof.

Section PROOF.

#[local] Existing Instance progUnit.

Context
  {asm_op syscall_state : Type}
  {wa : WithAssert}
  {ep : EstateParams syscall_state}
  {spp : SemPexprParams}
  {sip : SemInstrParams asm_op syscall_state}
  .

Context
  {E E0: Type -> Type}
  {wE : with_Error E E0}
  {rE : EventRels E0}
  {rE_trans : EventRels_trans rE rE rE}.

#[local] Existing Instance nosubword.
#[local] Existing Instance indirect_c.

Context (fresh_var_ident : v_kind -> instr_info -> PrimInt63.int -> string -> atype -> Ident.ident).
Context (arrays_by_size : bool).
Context (strip_zeroext : sopn -> sopn).
Hypothesis strip_zeroextP : strip_base_op_zeroext_spec strip_zeroext.

Context (p p' : prog) (ev : extra_val_t).
Hypothesis Hp : toec_prog fresh_var_ident arrays_by_size strip_zeroext p = ok p'.

Lemma toec_t fn :
  wiequiv_f p' p ev ev
    (rpreF (eS := eq_spec)) fn fn (rpostF (eS := eq_spec)).
Proof using rE_trans fresh_var_ident strip_zeroextP Hp.
  move: Hp; rewrite /toec_prog; t_xrbindP => p1 hp1 p2 hp2 p3 hp3 p4 hp4 p5 hp5 <-.
  apply: wiequiv_f_trans_EE_EE; first exact: norm_cond_l.
  apply: wiequiv_f_trans_EE_EE; first exact: toec_cast_l.
  apply: wiequiv_f_trans_EE_EE; first exact: (for_to_while_l ev hp5).
  apply: wiequiv_f_trans_EE_EE; first exact: (toec_remove_holes_l ev hp4).
  apply: wiequiv_f_trans_EE_EE; first exact: (normalize_calls_l ev hp3).
  apply: wiequiv_f_trans_EE_EE; first exact: (toec_zeroext_l strip_zeroextP ev hp2).
  apply: wiequiv_f_trans_EE_EE; first exact: (toec_for_l ev hp1).
  exact: toec_while_l.
Qed.

End PROOF.

Section ARCH.

#[local] Existing Instance progUnit.

Context
  {reg regx xreg rflag cond asm_op extra_op : Type}
  {asm_e : asm_extra reg regx xreg rflag cond asm_op extra_op}
  {syscall_state : Type}
  {scs : syscall_sem syscall_state}
  {wa : WithAssert}.

#[local] Existing Instance nosubword.
#[local] Existing Instance indirect_c.

Lemma strip_base_op_zeroextP : strip_base_op_zeroext_spec strip_base_op_zeroext.
Proof.
  move=> sm o vs vs0.
  have hid : exec_sopn o vs = ok vs0 -> exec_sopn o vs = ok (map2 zeroext_val (sopn_tout o) vs0).
  + by move=> h; rewrite h (map2_zeroext_val_id (sopn_toutP h)).
  case: o hid => [? | ? | [[[ws|] o'] | ?]] hid; try exact: hid.
  rewrite /strip_base_op_zeroext; case: ifP => hvalid; last exact: hid.
  rewrite !exec_sopn_BaseOp; t_xrbindP => _ t ht <-.
  move: hvalid; rewrite /sopn_i_valid /= => -> /=.
  rewrite -(sem_prod_eq_app_sopn vs (mk_semi_extend ws _ _ _ _)).
  by rewrite app_sopn_apply_lprod ht /= list_ltuple_extend.
Qed.

Context
  {E E0: Type -> Type}
  {wE : with_Error E E0}
  {rE : EventRels E0}
  {rE_trans : EventRels_trans rE rE rE}.

Context (fresh_var_ident : v_kind -> instr_info -> PrimInt63.int -> string -> atype -> Ident.ident).
Context (arrays_by_size : bool).

Lemma toec_arch_t (p p' : prog) ev fn :
  toec_arch_prog fresh_var_ident arrays_by_size p = ok p' ->
  wiequiv_f p' p ev ev (rpreF (eS := eq_spec)) fn fn (rpostF (eS := eq_spec)).
Proof using rE_trans. by move=> Hp; exact: (toec_t strip_base_op_zeroextP ev Hp). Qed.

End ARCH.
