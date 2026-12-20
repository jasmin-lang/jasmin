From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype ssralg.
From mathcomp Require Import word_ssrZ.
From Coq Require Import Lia.

Require Import
  expr
  fexpr
  fexpr_sem
  linear
  linear_sem
  linear_facts
  psem
  psem_facts
  low_memory.
Require stack_zeroization_proof.
Require Import
  label
  arch_decl
  arch_extra
  sem_params_of_arch_extra.
Require Import
  armv8a_decl
  armv8a_extra
  armv8a_instr_decl
  armv8a_params_core_proof
  armv8a_params_common_proof.
Require Export armv8a_stack_zeroization.
Import seq_extra.

Set SsrOldRewriteGoalsOrder.  (* change Set to Unset when porting the file, then remove the line when requiring MathComp >= 2.6 *)

#[local] Existing Instance withsubword.

Section STACK_ZEROIZATION.

Context {vinfo : one_varmap.veneer_info}.

Context {atoI : arch_toIdent} {syscall_state : Type} {sc_sem : syscall_sem syscall_state}.
Context {call_conv : calling_convention}.
Context {lbll: label_layout}.

Section RSP.

Context (rspn : Ident.ident).
Let rspi := vid rspn.

Let vsaved_sp := mk_var_i (to_var R2).
Let voff := mk_var_i (to_var R3).
Let vzero := mk_var_i (to_var R12).
Let vzerox := mk_var_i (to_var V31).
Let vzf := mk_var_i (to_var ZF).
Let vflags := [seq mk_var_i (to_var f) | f <- rflags ].
Let leflags := [seq LLvar f | f <- vflags ].

Lemma store_zero_eval_instr lp ii ws e (ls:lstate) (w1 w2 : word Uptr) m' :
  (ws <= U128)%CMP ->
  get_var (wdb := true) (lvm ls) vzero = ok (@Vword Uptr 0) ->
  (ws = U128 ->
   get_var (wdb := true) (lvm ls) vzerox = ok (@Vword U128 0)) ->
  get_var (wdb := true) (lvm ls) rspi = ok (Vword w1) ->
  sem_fexpr (wdb := true) (lvm ls) e >>= to_word Uptr = ok w2 ->
  write (lmem ls) Aligned (w1 + w2)%R (sz:=ws) 0 = ok m' ->
  let i := MkLI ii (store_zero rspi ws e) in
  eval_instr lp i ls = ok (lnext_pc (lset_mem ls m')).
Proof.
  move=> ws_small hvzero hvzerox hrsp.
  t_xrbindP=> ? he hto hm'.
  have h0 : forall wsx, (wsx <= U64)%CMP ->
    truncate_word wsx (0%R : word Uptr) = ok (0%R : word wsx).
  + by move=> wsx hle; rewrite (truncate_word_le _ hle) zero_extend0.
  rewrite /eval_instr /= /store_zero.
  case: ws ws_small hvzerox hm' => //= _ hvzerox hm'.
  5: {
    rewrite (hvzerox erefl) /= /exec_sopn /= truncate_word_u /=.
    rewrite hrsp /= /sem_sop2 /= (truncate_word_u w1) /= he /= hto /=.
    by rewrite truncate_word_u /= ?truncate_word_u /= hm'.
  }
  all: rewrite hvzero /= /exec_sopn /= ?h0 //=.
  all: rewrite hrsp /= /sem_sop2 /= (truncate_word_u w1) /= he /= hto /=.
  all: rewrite truncate_word_u /= ?truncate_word_u ?h0 //= ?zero_extend0 /=.
  all: rewrite ?add_wordE ?(h0 U8 erefl) ?(h0 U16 erefl) ?(h0 U32 erefl) /=.
  all: by rewrite hm' /=.
Qed.

(* [eval_instr] lemmas for the wrappers of armv8a_stack_zeroization.v that
   have no ARMv8AFopnP counterpart ([fopn_li] is the [Oarmv8a_smart_li]
   pseudo-instruction, whose sopn semantics is the identity; its expansion
   is proven at assembly generation). *)

Lemma fopn_li_eval_instr {lp0 ls ii} {xi : var_i} {imm : Z} :
  convertible (vtype xi) (aword armv8a_reg_size) ->
  let: li := li_of_fopn_args ii (fopn_li xi imm) in
  let: vm' := (lvm ls).[v_var xi <- Vword (wrepr Uptr imm)] in
  eval_instr lp0 li ls = ok (lnext_pc (lset_vm ls vm')).
Proof.
  move=> hc.
  rewrite /eval_instr /= /sem_sopn /= /exec_sopn /= truncate_word_u /=.
  by rewrite /write_var set_var_truncate // (convertible_eval_atype hc) /= ?addn1.
Qed.

Lemma fopn_movi_eval_instr {lp0 ls ii} {xi : var_i} {imm : Z} :
  convertible (vtype xi) (aword armv8a_reg_size) ->
  let: li := li_of_fopn_args ii (fopn_movi xi imm) in
  let: vm' := (lvm ls).[v_var xi <- Vword (wrepr Uptr imm)] in
  eval_instr lp0 li ls = ok (lnext_pc (lset_vm ls vm')).
Proof.
  move=> hc.
  rewrite /eval_instr /= /sem_sopn /= /exec_sopn /= truncate_word_u /=.
  rewrite /armv8a_MOV_semi /=.
  by rewrite /write_var set_var_truncate // (convertible_eval_atype hc) /= ?addn1.
Qed.

Lemma fopn_sub_eval_instr {lp0 ls ii} {xi y z : var_i} {wy wz : word Uptr} :
  convertible (vtype xi) (aword armv8a_reg_size) ->
  get_var (wdb := true) (lvm ls) (v_var y) = ok (Vword wy) ->
  get_var (wdb := true) (lvm ls) (v_var z) = ok (Vword wz) ->
  let: li := li_of_fopn_args ii (fopn_sub xi y z) in
  let: vm' := (lvm ls).[v_var xi <- Vword (wy - wz)] in
  eval_instr lp0 li ls = ok (lnext_pc (lset_vm ls vm')).
Proof.
  move=> hc hy hz.
  have := ARMv8AFopn_coreP.sub_sem_fopn_args (s := to_estate ls) hc
            (to_word_get_var hy) (to_word_get_var hz).
  rewrite ARMv8AFopnP.sem_fopn_equiv.
  by apply: sem_fopn_args_eval_instr.
Qed.

Context (lp : lprog) (fn : funname).
Context (ws_align : wsize) (ws : wsize) (stk_max : Z).
Context (lt_0_stk_max : (0 < stk_max)%Z).
Context (halign : is_align stk_max ws).
Context (le_ws_ws_align : (ws <= ws_align)%CMP).
Context (ptr : pointer).
Context (hstack : (stk_max <= wunsigned (align_word ws_align ptr))%Z).
Let top := (align_word ws_align ptr - wrepr Uptr stk_max)%R.

#[local]
Lemma top_aligned : is_align top ws.
Proof using halign le_ws_ws_align ptr stk_max top ws ws_align.
  rewrite /top.
  apply is_align_add.
  + apply (is_align_m le_ws_ws_align).
    by apply do_align_is_align.
  move: halign; rewrite -WArray.arr_is_align => /is_align_addE <-.
  by rewrite GRing.addrN.
Qed.

Record state_rel_unrolled vars s1 s2 n (p:word Uptr) := {
  sr_scs : s1.(escs) = s2.(escs);
  sr_mem : mem_equiv s1.(emem) s2.(emem);
  sr_mem_valid : forall p, between top stk_max p U8 -> validw s2.(emem) Aligned p U8;
  sr_disjoint :
    forall p, disjoint_zrange top stk_max p (wsize_size U8) ->
      read s1.(emem) Aligned p U8 = read s2.(emem) Aligned p U8;
  sr_zero : forall p,
    between (top + wrepr _ n) (stk_max - n) p U8 -> read s2.(emem) Aligned p U8 = ok 0%R;
  sr_vm : s1.(evm) =[\ Sv.add rspi vars] s2.(evm) ;
  sr_vsaved : s2.(evm).[vsaved_sp] = Vword ptr;
  sr_rsp : s2.(evm).[rspi] = Vword p;
  sr_vzero : s2.(evm).[vzero] = @Vword Uptr 0; (* contrary to x86, not ws but U32 *)
  sr_aligned : is_align n ws;
  sr_bound : (0 <= n <= stk_max)%Z;
}.

Record state_rel_loop vars s1 s2 n p := {
  srl_off : s2.(evm).[voff] = Vword (wrepr Uptr n);
  srl_srs :> state_rel_unrolled vars s1 s2 n p
}.

(* The SIMD&FP register that a 128-bit clear step stores is zero. *)
Definition zerox_inv (s : estate) : Prop :=
  ws = U128 -> s.(evm).[vzerox] = @Vword U128 0.

Lemma state_rel_unrolledI vars1 vars2 s1 s2 n p :
  Sv.Subset vars1 vars2 ->
  state_rel_unrolled vars1 s1 s2 n p ->
  state_rel_unrolled vars2 s1 s2 n p.
Proof.
  move=> hsubset hsr.
  case: hsr => hscs hmem hvalid hdisj hzero hvm hsaved hrsp hvzero haligned hbound.
  split=> //.
  apply: eq_exI hvm.
  by apply (SvD.F.add_s_m erefl hsubset).
Qed.

Lemma state_rel_loopI vars1 vars2 s1 s2 n p :
  Sv.Subset vars1 vars2 ->
  state_rel_loop vars1 s1 s2 n p ->
  state_rel_loop vars2 s1 s2 n p.
Proof.
  move=> hsubset hsr.
  case: hsr => hoff hsr.
  split=> //.
  by apply (state_rel_unrolledI hsubset hsr).
Qed.

Section INIT.

Definition sz_init_vars :=
  sv_of_list v_var [:: vsaved_sp; voff; vzero].

Context (pre pos : seq linstr).
Context (hbody : is_linear_of lp fn (pre ++ sz_init rspi ws_align stk_max ++ pos)).
Context (rsp_nin : ~ Sv.In rspi sz_init_vars).

Lemma sz_initP (s1 : estate) :
  valid_between (emem s1) top stk_max ->
  s1.(evm).[rspi] = Vword ptr ->
  exists s2,
    lsem_n lp (endpc lp fn) (of_estate s1 fn (size pre)) (of_estate s2 fn (size pre + size (sz_init rspi ws_align stk_max))) /\
    state_rel_loop sz_init_vars s1 s2 stk_max top.
Proof using atoI call_conv fn halign hbody leflags lp lt_0_stk_max pos pre ptr rsp_nin rspi rspn sc_sem stk_max syscall_state top vflags voff vsaved_sp vzero vzf ws ws_align.
  move=> hvalid hrsp.
  move: hbody => /=.
  set isave_sp := li_of_fopn_args _ (fopn_mov _ _).
  set iload_off := li_of_fopn_args _ (fopn_li _ _).
  set ialign := li_of_fopn_args _ (fopn_align _ _ _).
  set istore_sp := li_of_fopn_args _ (fopn_mov _ _).
  set isub_sp := li_of_fopn_args _ (fopn_sub _ _ _).
  set izero := li_of_fopn_args _ (fopn_movi _ _).
  move=> hbody'.

  eexists (Estate _ _ _); split=> /=.
  apply: (lsem_n_eval_lin (n:=0) hbody') => //=.
  + by rewrite addn0.
  + apply: ARMv8AFopnP.mov_eval_instr.
    by rewrite /get_var hrsp /=.
  rewrite /lnext_pc /=; apply: (lsem_n_eval_lin (n:=1) hbody');
   [ done | by rewrite addnC | done | | ].
  + by apply: fopn_li_eval_instr.
  rewrite /lnext_pc /=; apply: (lsem_n_eval_lin (n:=2) hbody') => //=; first by rewrite addnC.
  + apply: ARMv8AFopnP.align_eval_instr.
    rewrite /= get_var_neq; last by move=> /esym /(@inj_to_var _ _ _ _ _ _).
    by rewrite get_var_eq.
  rewrite /lnext_pc /=; apply: (lsem_n_eval_lin (n:=3) hbody') => //=; first by rewrite addnC.
  + apply: ARMv8AFopnP.mov_eval_instr.
    by rewrite get_var_eq.
  rewrite /lnext_pc /=; apply: (lsem_n_eval_lin (n:=4) hbody') => //=; first by rewrite addnC.
  + apply: fopn_sub_eval_instr => /=.
    * by vm_compute.
    * rewrite get_var_eq /=; last by []. reflexivity.
    rewrite get_var_neq;
      last by move=> h; apply /rsp_nin /sv_of_listP;
      rewrite !in_cons /= -h eqxx /= ?orbT.
    rewrite get_var_neq; last by move=> /esym /(@inj_to_var _ _ _ _ _ _).
    by rewrite get_var_eq.
  rewrite /lnext_pc /=; apply: (lsem_n_eval_lin (n:=5) hbody');
   [ done | by rewrite addnC | done | | ].
  + by apply: fopn_movi_eval_instr.
  rewrite /lnext_pc /= addnC; apply lsem_n_0.
  split=> /=.
  + do 4 (rewrite Vm.setP_neq;
      last by [
        apply /eqP => /esym /(@inj_to_var _ _ _ _ _ _) |
        apply /eqP => h; apply /rsp_nin /sv_of_listP;
          rewrite !in_cons /= -h eqxx /= ?orbT]).
    by rewrite Vm.setP_eq.

  split=> //=.
  + move=> p.
    by rewrite Z.sub_diag /between (negbTE (not_zbetween_neg _ _ _ _)).
  + do 4 (rewrite (eq_ex_set_l _ (eq_ex_refl _));
      last by case; apply Sv.add_spec; (left; reflexivity) ||
      right; apply /sv_of_listP; rewrite !in_cons /= eqxx /= ?orbT).
    apply: eq_ex_set_r.
    by do 3 (move=> /Sv.add_spec /Decidable.not_or [] ?).
    rewrite (eq_ex_set_l _ (eq_ex_refl _));
      last by case; by repeat (apply/Sv.add_spec; ((by left) || right)).
    done.
  + do 4 (rewrite Vm.setP_neq;
      last by [
        apply /eqP => /esym /(@inj_to_var _ _ _ _ _ _) |
        apply /eqP => h; apply /rsp_nin /sv_of_listP;
          rewrite !in_cons /= -h eqxx /= ?orbT]).
    rewrite Vm.setP_neq; first by rewrite Vm.setP_eq.
    by apply/eqP => /esym /(@inj_to_var _ _ _ _ _ _).
  + rewrite Vm.setP_neq;
      last by apply /eqP => h; apply /rsp_nin /sv_of_listP;
      rewrite !in_cons /= -h eqxx /= ?orbT.
    by rewrite Vm.setP_eq.
  + rewrite Vm.setP_eq /=.
    by rewrite wrepr0.
  by lia.
Qed.

End INIT.

Section ZEROX.

Definition sz_zerox_vars_sv := sv_of_list v_var (sz_zerox_vars ws).

Context (pre pos : seq linstr).
Context (hbody : is_linear_of lp fn (pre ++ sz_zerox ws ++ pos)).
Context (rsp_nin : ~ Sv.In rspi sz_zerox_vars_sv).

Lemma sz_zeroxP vars s1 s2 n :
  Sv.Subset sz_zerox_vars_sv vars ->
  state_rel_loop vars s1 s2 n top ->
  exists s3,
    [/\ lsem_n lp (endpc lp fn) (of_estate s2 fn (size pre))
          (of_estate s3 fn (size pre + size (sz_zerox ws)))
      , state_rel_loop vars s1 s3 n top
      & zerox_inv s3 ].
Proof using atoI call_conv fn hbody lbll leflags lp pos pre ptr rsp_nin rspi rspn sc_sem stk_max syscall_state top vflags vinfo voff vsaved_sp vzero vzerox vzf ws ws_align.
  move=> hsubset hsr.
  move: hbody rsp_nin hsubset.
  rewrite /sz_zerox_vars_sv /sz_zerox /sz_zerox_vars /zerox_inv.
  case: ws hsr => hsr hbody' rsp_nin' hsubset.
  1-4,6: by exists s2; split=> //; rewrite addn0; apply lsem_n_0.
  eexists (Estate _ _ _); split=> /=.
  + apply: (lsem_n_eval_lin1 (n:=0) hbody') => //=; first by rewrite addn0.
    rewrite addn1 /eval_instr /= /get_var hsr.(sr_vzero) /=.
    rewrite /exec_sopn /= truncate_word_u /= /armv8a_VDUP_semi wpbroadcast0.
    reflexivity.
  + case: hsr => hoff.
    move=> [hscs hmem hvalid hdisj hzero hvm hsaved hrsp hvzero haligned hbound].
    split=> /=.
    + by rewrite Vm.setP_neq //; apply/eqP => /(f_equal vtype).
    split=> //=.
    + apply: eq_ex_set_r;
        last by apply: eq_exI hvm => x hx; apply/Sv.add_spec; right.
      case; apply/Sv.add_spec; right; apply/hsubset/sv_of_listP.
      by rewrite /= mem_head.
    + by rewrite Vm.setP_neq //; apply/eqP => /(f_equal vtype).
    + rewrite Vm.setP_neq; first exact: hrsp.
      apply/eqP => h; apply/rsp_nin'/sv_of_listP.
      by rewrite /= -h mem_head.
    by rewrite Vm.setP_neq //; apply/eqP => /(f_equal vtype).
  by move=> _; rewrite Vm.setP_eq.
Qed.

End ZEROX.

Section LOOP.

Definition sz_loop_vars :=
  sv_of_list v_var [:: voff & vflags].

Context (hsmall : (ws <= U128)%CMP).
Context (lbl : label.label) (pre pos : seq linstr).
Context (hbody : is_linear_of lp fn (pre ++ sz_loop rspi lbl ws ++ pos)).
Context (rsp_nin : ~ Sv.In rspi sz_loop_vars).
Context (hlabel : ~~ has (is_label lbl) pre).

Lemma loop_bodyP vars s1 s2 n :
  Sv.Subset sz_loop_vars vars ->
  state_rel_loop vars s1 s2 n top ->
  zerox_inv s2 ->
  (0 < n)%Z ->
  exists s3,
    [/\ lsem_n lp (endpc lp fn) (of_estate s2 fn (size pre + 1))
                (of_estate s3 fn (size pre + 3)),
        s3.(evm).[vzf] = Vbool (ZF_of_word (wrepr U64 n - wrepr U64 (wsize_size ws))),
        state_rel_loop vars s1 s3 (n - wsize_size ws) top
      & zerox_inv s3].
Proof using atoI call_conv fn halign hbody hsmall hstack lbl le_ws_ws_align leflags lp lt_0_stk_max pos pre ptr rsp_nin rspi rspn sc_sem stk_max syscall_state top vflags voff vsaved_sp vzero vzf ws ws_align.
  move=> hsubset hsr hzerox hlt.
  have hn: (0 < wsize_size ws <= n)%Z.
  + split=> //.
    have := hsr.(sr_aligned).
    rewrite is_alignE WArray.p_to_zE.
    move=> /eqP /Z.mod_divide [//|m ?].
    have ? := wsize_size_pos ws.
    have: (0 < m)%Z; nia.
  have: validw (emem s2) Aligned (top + (wrepr Uptr n - wrepr Uptr (wsize_size ws)))%R ws.
  + apply /validwP; split.
    + rewrite /= (is_align_addE top_aligned).
      have /is_align_addE <- := [elaborate (is_align_mul ws 1)].
      rewrite Z.mul_1_r GRing.addrC GRing.subrK.
      rewrite WArray.arr_is_align.
      by apply hsr.(sr_aligned).
    move=> k hk.
    apply hsr.(sr_mem_valid).
    rewrite /between /zbetween wsize8 !zify addE /top.
    rewrite -wrepr_sub -GRing.addrA -[(_ + wrepr _ k)%R]wrepr_add.
    have hbound := hsr.(sr_bound).
    have ? := [elaborate (wunsigned_range (align_word ws_align ptr))].
    by rewrite [_ (_ + _ + _)%R]wunsigned_add; last rewrite wunsigned_sub; lia.
  move=> /(writeV 0) [m' hm'].
  eexists (Estate _ _ _); split=> /=.
  + apply: (lsem_n_eval_lin (n:=1) hbody) => //=.
    + rewrite /eval_instr /=
        /get_var hsr.(srl_off) /= /exec_sopn /= !truncate_word_u /= add_wordE wsub_wnot1
        /of_estate /= /lnext_pc /= -addnS.
      reflexivity.
    apply: (lsem_n_eval_lin (n:=2) hbody) => //=.
    + apply: store_zero_eval_instr => //=.
      + do 5 (rewrite (@get_var_neq _ _ _ vzero);
          last by [|move=> /(@inj_to_var _ _ _ _ _ _)]).
        by rewrite /get_var hsr.(sr_vzero).
      + move=> hws.
        do 5 (rewrite (@get_var_neq _ _ _ vzerox);
          last by move=> /(f_equal vtype)).
        by rewrite /get_var (hzerox hws).
      + do 5 (rewrite (@get_var_neq _ _ _ rspi);
          last by [|move=> /= h; apply /rsp_nin /sv_of_listP;
          rewrite !in_cons /= -h eqxx /= ?orbT]).
        by rewrite /get_var hsr.(sr_rsp); reflexivity.
      + rewrite get_var_eq //= truncate_word_u; reflexivity.
      exact: hm'.
    by rewrite /lnext_pc /= -!addnS; apply lsem_n_0.
  + do 3 (rewrite Vm.setP_neq;
      last by [|apply /eqP => /(@inj_to_var _ _ _ _ _ _)]).
    by rewrite Vm.setP_eq.
  case: hsr => hoff [hscs hmem hvalid hdisj hzero hvm hsaved hrsp hvzero haligned hbound].
  split=> /=.
  + rewrite Vm.setP_eq /=.
    by rewrite wrepr_sub.
  split=> //=.
  + apply (mem_equiv_trans hmem).
    split.
    + by apply (Memory.write_mem_stable hm').
    by move=> ??; symmetry; apply (write_validw_eq hm').
  + move=> p hb.
    rewrite (write_validw_eq hm').
    by apply hvalid.
  + move=> p hp.
    rewrite (writeP_neq _ hm'); first by apply hdisj.
    apply: disjoint_range_alt.
    apply: disjoint_zrange_incl_l hp.
    rewrite /top /zbetween !zify -wrepr_sub.
    assert (h := wunsigned_range (align_word ws_align ptr)).
    by rewrite wunsigned_add; last rewrite wunsigned_sub; lia.
  + move=> p hb.
    rewrite (write_read8 hm') subE /=.
    case: ifPn => [_|h].
    + by rewrite LE.read0.
    apply hzero.
    move: h hb; rewrite /between /zbetween wsize8 !zify /top.
    change armv8a_reg_size with Uptr.
    rewrite -wrepr_sub -wrepr_opp -!GRing.addrA -!wrepr_add.
    have ? := [elaborate (wunsigned_range (align_word ws_align ptr))].
    rewrite wunsigned_sub_if.
    rewrite wunsigned_add; last by lia.
    rewrite wunsigned_add; last by lia.
    case: ZleP; lia.
  + by do 5 (rewrite (eq_ex_set_l _ (eq_ex_refl _));
      last by case; apply Sv.add_spec; right;
      apply /hsubset /sv_of_listP; rewrite !in_cons /= eqxx /= ?orbT).
  + rewrite Vm.setP_neq; last by apply /eqP => /(@inj_to_var _ _ _ _ _ _).
    by rewrite !Vm.setP_neq.
  + rewrite Vm.setP_neq;
      last by apply /eqP => h; apply /rsp_nin /sv_of_listP;
      rewrite !in_cons /= -h eqxx /= ?orbT.
    by do 4 rewrite Vm.setP_neq //.
  + by do 5 (rewrite Vm.setP_neq;
      last by [|apply /eqP => /(@inj_to_var _ _ _ _ _ _)]).
  + rewrite -WArray.arr_is_align wrepr_sub.
    have /is_align_addE <- := [elaborate (is_align_mul ws 1)].
    rewrite Z.mul_1_r GRing.addrC GRing.subrK.
    by rewrite WArray.arr_is_align.
  + by lia.
  move=> hws.
  do 5 (rewrite Vm.setP_neq; last by apply/eqP => /(f_equal vtype)).
  exact: hzerox hws.
Qed.

Lemma loopP vars s1 s2 n :
  Sv.Subset sz_loop_vars vars ->
  state_rel_loop vars s1 s2 n top ->
  zerox_inv s2 ->
  (0 < n)%Z ->
  exists s3,
    [/\ lsem_n lp (endpc lp fn) (of_estate s2 fn (size pre + 1))
                (of_estate s3 fn (size pre + 4))
      & state_rel_loop vars s1 s3 0 top].
Proof using atoI call_conv fn halign hbody hlabel hsmall hstack lbl le_ws_ws_align leflags lp lt_0_stk_max pos pre ptr rsp_nin rspi rspn sc_sem stk_max syscall_state top vflags voff vsaved_sp vzero vzf ws ws_align.
  move=> hsubset hsr hzerox hlt.
  have [k hn]: (exists k, n = Z.of_nat k * wsize_size ws)%Z.
  + have := hsr.(sr_aligned).
    rewrite is_alignE WArray.p_to_zE.
    move=> /eqP /Z.mod_divide [//|m ?].
    exists (Z.to_nat m).
    rewrite Z2Nat.id //.
    have := wsize_size_pos ws.
    by lia.
  elim: k n s2 hsr hzerox hlt hn => [|k ih] n s2 hsr hzerox hlt hn.
  + move: hn; rewrite Z.mul_0_l.
    by lia.
  have [s3 [hsem3 hzf3 hsr3 hzerox3]] := loop_bodyP hsubset hsr hzerox hlt.
  have: (k = 0 \/ 0 < k)%coq_nat by lia.
  case=> hk.
  + subst k.
    move: hn; rewrite Z.mul_1_l => ?; subst n.
    exists s3; split.
    + apply: (lsem_n_step_end hsem3).
      by rewrite /step (find_instr_skip' hbody (n := 3)) // /= /eval_instr /=
         /get_var /= hzf3 /= GRing.addrN /ZF_of_word /= /setpc /=
         /lnext_pc /= -addnS.
    by move: hsr3; rewrite Z.sub_diag.
  have hlt3: (0 < n - wsize_size ws)%Z by nia.
  have hn3: (n - wsize_size ws)%Z = (Z.of_nat k * wsize_size ws)%Z by lia.
  have [s4 [hsem4 hsr4]] := ih _ _ hsr3 hzerox3 hlt3 hn3.
  exists s4; split=> //.
  apply: (lsem_n_trans hsem3).
  apply: (lsem_n_eval_lin (n:=3) hbody) => //=; last by apply hsem4.
  rewrite /eval_instr /=.
  rewrite /get_var /= hzf3 /=.
  have ->: ~~ ZF_of_word (wrepr U64 n - wrepr U64 (wsize_size ws)).
  + rewrite /ZF_of_word; apply /eqP => /(f_equal wunsigned).
    rewrite wunsigned0 -wrepr_sub wunsigned_repr_small; first by lia.
    change U64 with Uptr.
    have := hsr.(sr_bound).
    have! := (wunsigned_range (align_word ws_align ptr)).
    have := wsize_size_pos ws.
    by lia.
  have [lfd -> -> /=] := hbody.
  rewrite (find_label_cat_hd (sip := sip_of_asm_e) _ hlabel).
  rewrite (find_labelE (sip := sip_of_asm_e)) /=.
  rewrite /is_label /= eqxx /=.
  rewrite /setcpc /=.
  by rewrite -addnS.
Qed.

Lemma sz_loopP vars s1 s2 n :
  Sv.Subset sz_loop_vars vars ->
  state_rel_loop vars s1 s2 n top ->
  zerox_inv s2 ->
  (0 < n)%Z ->
  exists s3,
    [/\ lsem_n lp (endpc lp fn) (of_estate s2 fn (size pre))
                (of_estate s3 fn (size pre + size (sz_loop rspi lbl ws)))
      & state_rel_loop vars s1 s3 0 top].
Proof using atoI call_conv fn halign hbody hlabel hsmall hstack lbl le_ws_ws_align leflags lp lt_0_stk_max pos pre ptr rsp_nin rspi rspn sc_sem stk_max syscall_state top vflags voff vsaved_sp vzero vzf ws ws_align.
  move=> hsubset hsr hzerox hlt.
  have [s3 [hsem3 hsr3]] := loopP hsubset hsr hzerox hlt.
  exists s3; split=> //.
  apply: (lsem_n_eval_lin (n:=0) hbody) => //=.
  + by rewrite addn0.
  rewrite /lnext_pc -addn1; apply hsem3.
Qed.

End LOOP.

Section RESTORE.

(* We write to [rspi], so we assume that it is different from the variables
   occurring in the invariant predicate. *)
Definition restore_sp_vars :=
  sv_of_list v_var [:: voff; vzero].

Context (pre pos : seq linstr).
Context (hbody : is_linear_of lp fn (pre ++ restore_sp rspi ++ pos)).
Context (rsp_nin : ~ Sv.In rspi restore_sp_vars).

Lemma restore_spP vars (s1 s2 : estate) :
  state_rel_unrolled vars s1 s2 0 top ->
  exists s3,
    lsem_n lp (endpc lp fn)
      (of_estate s2 fn (size pre))
      (of_estate s3 fn (size pre + size (restore_sp rspi))) /\
    state_rel_unrolled vars s1 s3 0 ptr.
Proof using atoI call_conv fn hbody leflags lp pos pre ptr rsp_nin rspi rspn sc_sem stk_max syscall_state top vflags voff vsaved_sp vzero vzf ws ws_align.
  move=> hsr.
  eexists (Estate _ _ _); split=> /=.
  + apply: (lsem_n_eval_lin1 (n:=0) hbody) => //=; first by rewrite addn0.
    rewrite addn1; apply: ARMv8AFopnP.mov_eval_instr.
    by rewrite /get_var /= hsr.(sr_vsaved) /=; reflexivity.
  case: hsr => hscs hmem hvalid hdisj hzero hvm hsaved hrsp hvzero haligned hbound.
  split=> //=.
  + by rewrite (eq_ex_set_l _ (eq_ex_refl _));
      last by case; apply Sv.add_spec; left; reflexivity.
  + rewrite Vm.setP /=.
    by case: eq_op.
  + by rewrite Vm.setP_eq.
  + by rewrite Vm.setP_neq;
      last by apply /eqP => h; apply /rsp_nin /sv_of_listP;
      rewrite !in_cons /= -h eqxx /= ?orbT.
Qed.

End RESTORE.

Section UNROLLED.

Context (hsmall : (ws <= U128)%CMP).
Context (pre pos : seq linstr).
Context (hbody : is_linear_of lp fn (pre ++ sz_unrolled rspi ws stk_max ++ pos)).

Lemma unrolled_bodyP vars s1 s2 n :
  state_rel_unrolled vars s1 s2 (stk_max - Z.of_nat n * wsize_size ws) top ->
  zerox_inv s2 ->
  (Z.of_nat n < stk_max / wsize_size ws)%Z ->
  exists s3,
    [/\ lsem_n lp (endpc lp fn) (of_estate s2 fn (size pre + n))
                (of_estate s3 fn (size pre + n.+1))
      , state_rel_unrolled vars s1 s3 (stk_max - Z.of_nat n.+1 * wsize_size ws) top
      & zerox_inv s3].
Proof using atoI call_conv fn halign hbody hsmall hstack le_ws_ws_align leflags lp lt_0_stk_max pos pre ptr rspi rspn sc_sem stk_max syscall_state top vflags voff vsaved_sp vzero vzf ws ws_align.
Local Opaque wsize_size Z.of_nat.
  move=> hsr hzerox hlt.
  have hlt': (0 < Z.of_nat n.+1 * wsize_size ws <= stk_max)%Z.
  + split; first by have := wsize_size_pos ws; lia.
    etransitivity; last by apply (Z.mul_div_le _ (wsize_size ws)).
    rewrite Z.mul_comm; apply Z.mul_le_mono_nonneg_l => //.
    rewrite Nat2Z.inj_succ.
    by apply Z.le_succ_l.
  have: validw (emem s2) Aligned (top + (wrepr Uptr (stk_max - Z.of_nat n.+1 * wsize_size ws)))%R ws.
  + apply /validwP; split.
    + rewrite /= (is_align_addE top_aligned).
      have /is_align_addE <- := [elaborate (is_align_mul ws (Z.of_nat n.+1))].
      rewrite Z.mul_comm wrepr_sub GRing.addrC GRing.subrK.
      by rewrite WArray.arr_is_align.
    move=> k hk.
    apply hsr.(sr_mem_valid).
    rewrite /between /zbetween wsize8 !zify addE /top.
    rewrite -GRing.addrA -[(_ + wrepr _ k)%R]wrepr_add.
    have hbound := hsr.(sr_bound).
    have ? := [elaborate (wunsigned_range (align_word ws_align ptr))].
    by rewrite [_ (_ + _ + _)%R]wunsigned_add; last rewrite wunsigned_sub; lia.
  move=> /(writeV 0) [m' hm'].
  eexists (Estate _ _ _); split.
  + apply: (lsem_n_eval_lin1 (n:= n) hbody) => //.
    + rewrite oseq.onth_cat !size_map size_rev size_ziota.
      have hlt'': n < Z.to_nat (stk_max / wsize_size ws) by apply /ltP; lia.
      rewrite hlt''.
      rewrite onth_map.
      rewrite oseq.onth_nth (nth_map 0%Z); last by rewrite size_rev size_ziota.
      have -> //:
        (nth 0 (rev (ziota 0 (stk_max / wsize_size ws))) n * wsize_size ws =
          stk_max - Z.of_nat n.+1 * wsize_size ws)%Z.
      rewrite nth_rev; last by rewrite size_ziota.
      rewrite nth_ziota /=; last first.
      + by rewrite size_ziota -minusE; apply /ltP; lia.
      rewrite size_ziota.
      rewrite Nat2Z.n2zB //.
      rewrite Z2Nat.id; last by lia.
      rewrite Z.mul_sub_distr_r.
      rewrite Z.mul_comm -(proj2 (Z.div_exact _ _ _)) //.
      by move: halign; rewrite is_alignE WArray.p_to_zE => /eqP.
    rewrite addnS.
    apply: store_zero_eval_instr => //=.
    + by rewrite /get_var hsr.(sr_vzero).
    + by move=> hws; rewrite /get_var (hzerox hws).
    + by rewrite /get_var hsr.(sr_rsp); reflexivity.
    + by rewrite truncate_word_u; reflexivity.
    by apply hm'.
  case: hsr => hscs hmem hvalid hdisj hzero hvm hsaved hrsp hvzero haligned hbound.
  split=> //=.
  + apply (mem_equiv_trans hmem).
    split.
    + by apply (Memory.write_mem_stable hm').
    by move=> ??; symmetry; apply (write_validw_eq hm').
  + move=> p hb.
    rewrite (write_validw_eq hm').
    by apply hvalid.
  + move=> p hp.
    rewrite (writeP_neq _ hm'); first by apply hdisj.
    apply: disjoint_range_alt.
    apply: disjoint_zrange_incl_l hp.
    rewrite /top /zbetween !zify.
    assert (h := wunsigned_range (align_word ws_align ptr)).
    by rewrite wunsigned_add; last rewrite wunsigned_sub; lia.
  + move=> p hb.
    rewrite (write_read8 hm') subE /=.
    case: ifPn => [_|h].
    + by rewrite LE.read0.
    apply hzero.
    move: h hb; rewrite /between /zbetween wsize8 !zify /top.
    change armv8a_reg_size with Uptr.
    rewrite -wrepr_opp -!GRing.addrA -!wrepr_add.
    have ? := [elaborate (wunsigned_range (align_word ws_align ptr))].
    rewrite wunsigned_sub_if.
    rewrite wunsigned_add; last by lia.
    rewrite wunsigned_add; last by lia.
    case: ZleP; lia.
  + rewrite -WArray.arr_is_align.
    have /is_align_addE <- := [elaborate (is_align_mul ws (Z.of_nat n.+1))].
    rewrite Z.mul_comm wrepr_sub GRing.addrC GRing.subrK.
    by rewrite WArray.arr_is_align.
  + by lia.
  exact: hzerox.
Local Transparent wsize_size Z.of_nat.
Qed.

Lemma sz_unrolledP vars s1 s2 :
  state_rel_unrolled vars s1 s2 stk_max top ->
  zerox_inv s2 ->
  exists s3,
    [/\ lsem_n lp (endpc lp fn) (of_estate s2 fn (size pre))
                (of_estate s3 fn (size pre + size (sz_unrolled rspi ws stk_max)))
      , state_rel_unrolled vars s1 s3 0 top
      & zerox_inv s3].
Proof using atoI call_conv fn halign hbody hsmall hstack le_ws_ws_align leflags lp lt_0_stk_max pos pre ptr rspi rspn sc_sem stk_max syscall_state top vflags voff vsaved_sp vzero vzf ws ws_align.
  move=> hsr hzerox.
  rewrite /sz_unrolled size_map size_rev size_ziota.
  have [k [hmax hbound]]:
    exists k, (stk_max = Z.of_nat k * wsize_size ws)%Z
           /\ k <= Z.to_nat (stk_max / wsize_size ws).
  + have := halign.
    rewrite is_alignE WArray.p_to_zE.
    move=> /eqP /Z.mod_divide [//|m h].
    exists (Z.to_nat m).
    split.
    + rewrite Z2Nat.id //.
      by have := wsize_size_pos ws; lia.
    by rewrite h Z.div_mul.
  rewrite -(Z.sub_diag stk_max).
  rewrite {1 3}hmax {hmax}.
  rewrite Z.div_mul // Nat2Z.id.
  elim: k s2 hbound hsr hzerox => [|k ih] s2 hbound hsr hzerox.
  + rewrite /= addn0 Z.sub_0_r.
    by exists s2; split=> //; apply lsem_n_0.
  have [s3 [hsem3 hsr3 hzerox3]] := ih _ (ltnW hbound) hsr hzerox.
  have hbound': (Z.of_nat k < stk_max / wsize_size ws)%Z.
  + by move/leP: hbound; lia.
  have [s4 [hsem4 hsr4 hzerox4]] := unrolled_bodyP hsr3 hzerox3 hbound'.
  exists s4; split=> //.
  by apply (lsem_n_trans hsem3).
Qed.

End UNROLLED.

Section STACK_ZERO_LOOP.

Context (hsmall : (ws <= U128)%CMP).
Context (lbl : label.label) (pre pos : seq linstr).
Context (hbody : is_linear_of lp fn (pre ++ stack_zero_loop rspi lbl ws_align ws stk_max ++ pos)).
Context (rsp_nin : ~ Sv.In rspi (stack_zero_loop_vars ws)).
Context (hlabel : ~~ has (is_label lbl) pre).

Lemma sz_init_no_lbl : ~~ has (is_label lbl) (sz_init rspi ws_align stk_max).
Proof. done. Qed.

Lemma sz_zerox_no_lbl : ~~ has (is_label lbl) (sz_zerox ws).
Proof. by case: (ws). Qed.

Lemma stack_zero_loopP (s1 : estate) :
  valid_between (emem s1) top stk_max ->
  (evm s1).[rspi] = Vword ptr ->
  exists s2,
    [/\ lsem_n lp (endpc lp fn) (of_estate s1 fn (size pre))
                (of_estate s2 fn (size pre + size (stack_zero_loop rspi lbl ws_align ws stk_max)))
      & state_rel_unrolled (stack_zero_loop_vars ws) s1 s2 0 ptr].
Proof using atoI call_conv fn halign hbody hlabel hsmall hstack lbl le_ws_ws_align leflags lp lt_0_stk_max pos pre ptr rsp_nin rspi rspn sc_sem stk_max syscall_state top vflags voff vsaved_sp vzero vzf ws ws_align.
  move=> hvalid hrsp.
  move: hbody; rewrite /stack_zero_loop -!catA => hbody'.
  have hsubset_init: Sv.Subset sz_init_vars (stack_zero_loop_vars ws).
  + move=> x /sv_of_listP hin.
    apply /sv_of_listP.
    move: hin; apply: allP.
    by rewrite /= !eqxx ?orbT /=.
  have rsp_nin_init: ~ Sv.In rspi sz_init_vars.
  + by move=> /hsubset_init.
  have [s2 [hsem2 hsr2]] := sz_initP hbody' rsp_nin_init hvalid hrsp.
  move: hbody'; rewrite catA => hbody'.
  have hsubset_zerox: Sv.Subset sz_zerox_vars_sv (stack_zero_loop_vars ws).
  + move=> x /sv_of_listP hin.
    apply /sv_of_listP.
    by rewrite map_cat mem_cat hin orbT.
  have rsp_nin_zerox: ~ Sv.In rspi sz_zerox_vars_sv.
  + by move=> /hsubset_zerox.
  have hsr2' := state_rel_loopI hsubset_init hsr2.
  have [s2x [hsem2x hsr2x hzerox]] :=
    sz_zeroxP hbody' rsp_nin_zerox hsubset_zerox hsr2'.
  move: hbody'; rewrite catA => hbody'.
  have hsubset_loop: Sv.Subset sz_loop_vars (stack_zero_loop_vars ws).
  + move=> x /sv_of_listP hin.
    apply /sv_of_listP.
    move: hin; apply: allP.
    by rewrite /= !eqxx ?orbT /=.
  have rsp_nin_loop: ~ Sv.In rspi sz_loop_vars.
  + by move=> /hsubset_loop.
  have hlabel_loop:
    ~~ has (is_label lbl)
         ((pre ++ sz_init rspi ws_align stk_max) ++ sz_zerox ws).
  + by rewrite !has_cat !negb_or hlabel sz_init_no_lbl sz_zerox_no_lbl.
  have [s3 [hsem3 hsr3]] :=
    sz_loopP hsmall hbody' rsp_nin_loop hlabel_loop hsubset_loop hsr2x hzerox
      lt_0_stk_max.
  move: hbody'; rewrite catA => hbody'.
  have hsubset_restore: Sv.Subset restore_sp_vars (stack_zero_loop_vars ws).
  + move=> x /sv_of_listP hin.
    apply /sv_of_listP.
    move: hin; apply: allP.
    by rewrite /= !eqxx ?orbT /=.
  have rsp_nin_restore: ~ Sv.In rspi restore_sp_vars.
  + by move=> /hsubset_restore.
  have [s4 [hsem4 hsr4]] := restore_spP hbody' rsp_nin_restore hsr3.

  exists s4; split=> //.
  apply (lsem_n_trans hsem2).
  rewrite -size_cat.
  apply (lsem_n_trans hsem2x).
  rewrite -size_cat.
  apply (lsem_n_trans hsem3).
  rewrite -!size_cat !catA (size_cat _ (restore_sp _)).
  exact: hsem4.
Qed.

End STACK_ZERO_LOOP.

Section STACK_ZERO_UNROLLED.

Context (hsmall : (ws <= U128)%CMP).
Context (pre pos : seq linstr).
Context (hbody : is_linear_of lp fn (pre ++ stack_zero_unrolled rspi ws_align ws stk_max ++ pos)).
Context (rsp_nin : ~ Sv.In rspi (stack_zero_unrolled_vars ws)).

Lemma stack_zero_unrolledP (s1 : estate) :
  valid_between (emem s1) top stk_max ->
  (evm s1).[rspi] = Vword ptr ->
  exists s2,
    [/\ lsem_n lp (endpc lp fn) (of_estate s1 fn (size pre))
                (of_estate s2 fn (size pre + size (stack_zero_unrolled rspi ws_align ws stk_max)))
      & state_rel_unrolled (stack_zero_unrolled_vars ws) s1 s2 0 ptr].
Proof using atoI call_conv fn halign hbody hsmall hstack le_ws_ws_align leflags lp lt_0_stk_max pos pre ptr rsp_nin rspi rspn sc_sem stk_max syscall_state top vflags voff vsaved_sp vzero vzf ws ws_align.
  move=> hvalid hrsp.
  move: hbody; rewrite /stack_zero_loop -!catA => hbody'.
  have hsubset_init: Sv.Subset sz_init_vars (stack_zero_unrolled_vars ws).
  + move=> x /sv_of_listP hin.
    apply /sv_of_listP.
    move: hin; apply: allP.
    by rewrite /= !eqxx ?orbT /=.
  have rsp_nin_init: ~ Sv.In rspi sz_init_vars.
  + by move=> /hsubset_init.
  have [s2 [hsem2 hsr2]] := sz_initP hbody' rsp_nin_init hvalid hrsp.
  move: hbody'; rewrite catA => hbody'.
  have hsubset_zerox:
    Sv.Subset sz_zerox_vars_sv (stack_zero_unrolled_vars ws).
  + move=> x /sv_of_listP hin.
    apply /sv_of_listP.
    by rewrite map_cat mem_cat hin orbT.
  have rsp_nin_zerox: ~ Sv.In rspi sz_zerox_vars_sv.
  + by move=> /hsubset_zerox.
  have hsr2' := state_rel_loopI hsubset_init hsr2.
  have [s2x [hsem2x hsr2x hzerox]] :=
    sz_zeroxP hbody' rsp_nin_zerox hsubset_zerox hsr2'.
  move: hbody'; rewrite catA => hbody'.
  have [s3 [hsem3 hsr3 _]] := sz_unrolledP hsmall hbody' hsr2x hzerox.
  move: hbody'; rewrite catA => hbody'.
  have hsubset_restore:
    Sv.Subset restore_sp_vars (stack_zero_unrolled_vars ws).
  + move=> x /sv_of_listP hin.
    apply /sv_of_listP.
    move: hin; apply: allP.
    by rewrite /= !eqxx ?orbT /=.
  have rsp_nin_restore: ~ Sv.In rspi restore_sp_vars.
  + by move=> /hsubset_restore.
  have [s4 [hsem4 hsr4]] := restore_spP hbody' rsp_nin_restore hsr3.

  exists s4; split=> //.
  apply (lsem_n_trans hsem2).
  rewrite -size_cat.
  apply (lsem_n_trans hsem2x).
  rewrite -size_cat.
  apply (lsem_n_trans hsem3).
  rewrite -!size_cat !catA (size_cat _ (restore_sp _)).
  exact: hsem4.
Qed.

End STACK_ZERO_UNROLLED.

End RSP.

Lemma sz_init_no_ext_lbl rsp ws_align stk_max :
  label_in_lcmd (sz_init rsp ws_align stk_max) = [::].
Proof. done. Qed.

Lemma sz_zerox_no_ext_lbl ws : label_in_lcmd (sz_zerox ws) = [::].
Proof. by case: ws. Qed.

Lemma store_zero_no_ext_lbl ii rsp ws off :
  get_label (MkLI ii (store_zero rsp ws off)) = None.
Proof. by rewrite /store_zero; case: ws. Qed.

Lemma armv8a_stack_zero_cmd_not_ext_lbl szs rspn lbl ws_align ws stk_max cmd vars :
  stack_zeroization_cmd szs rspn lbl ws_align ws stk_max = ok (cmd, vars) ->
  label_in_lcmd cmd = [::].
Proof.
  rewrite /stack_zeroization_cmd.
  t_xrbindP=> _.
  case: szs => //.
  + move=> [<- _].
    rewrite /stack_zero_loop !label_in_lcmd_cat sz_init_no_ext_lbl.
    by rewrite sz_zerox_no_ext_lbl /= store_zero_no_ext_lbl.
  + move=> [<- _].
    rewrite /stack_zero_unrolled !label_in_lcmd_cat sz_init_no_ext_lbl.
    rewrite sz_zerox_no_ext_lbl /= cats0.
    rewrite /sz_unrolled.
    by elim: rev => [//|?? ih] /=; rewrite store_zero_no_ext_lbl.
Qed.

Lemma armv8a_stack_zero_cmdP szs rspn lbl ws_align ws stk_max cmd vars :
  stack_zeroization_cmd szs rspn lbl ws_align ws stk_max = ok (cmd, vars) ->
  stack_zeroization_proof.sz_cmd_spec rspn lbl ws_align ws stk_max cmd vars.
Proof.
   move=> hcmd rsp_nin lt_0_stk_max halign le_ws_ws_align lp fn lc
    /negP hlabel hbody ls ptr hfn hpc hstack hrsp top hvalid.
  have [s2 [hsem hsr]]: [elaborate
    exists s2,
      lsem_n lp (endpc lp fn) ls (of_estate s2 fn (size lc + size cmd))
      /\ state_rel_unrolled
          rspn ws_align ws stk_max ptr vars (to_estate ls) s2 0 ptr].
  + move: hcmd; rewrite /stack_zeroization_cmd.
    t_xrbindP=> ws_small.
    case: szs => //.
    + move=> [??]; subst cmd vars.
      rewrite -(cats0 (stack_zero_loop _ _ _ _ _)) in hbody.
      have := stack_zero_loopP
          lt_0_stk_max halign le_ws_ws_align hstack ws_small hbody rsp_nin
          hlabel (s1 := to_estate _) hvalid hrsp.
      by rewrite -hfn -hpc of_estate_to_estate.
    move=> [??]; subst cmd vars.
    rewrite -(cats0 (stack_zero_unrolled _ _ _ _)) in hbody.
    have := stack_zero_unrolledP
        lt_0_stk_max halign le_ws_ws_align hstack ws_small hbody rsp_nin
        (s1 := to_estate _) hvalid hrsp.
    by rewrite -hfn -hpc of_estate_to_estate.

  exists (emem s2), (evm s2); split=> //.
  + by rewrite -{2}hfn /of_estate -hsr.(sr_scs) in hsem.
  + move=> x hin.
    case: (x =P vid rspn) => [->|hneq].
    + by rewrite hsr.(sr_rsp).
    apply hsr.(sr_vm).
    by case/Sv.add_spec.
  + by apply hsr.(sr_mem).
  + have := hsr.(sr_zero).
    by rewrite wrepr0 GRing.addr0 Z.sub_0_r.
  exact: hsr.(sr_disjoint).
Qed.

End STACK_ZEROIZATION.
