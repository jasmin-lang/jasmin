From ITree Require Import ITree ITreeFacts.
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
Require Import compiler_util psem psem_facts.
Require Import toec_zeroext.

Section SPEC.

Context
  {asm_op syscall_state : Type}
  {ep : EstateParams syscall_state}
  {asmop : asmOp asm_op}.

Definition zeroext_val (t : atype) (v : value) : value :=
  match t, v with
  | aword ws, Vword _ w => Vword (zero_extend ws w)
  | _, _ => v
  end.

Definition strip_base_op_zeroext_spec (strip : sopn -> sopn) : Prop :=
  forall (sm : SemMode) o vs vs0,
    exec_sopn (strip o) vs = ok vs0 ->
    exec_sopn o vs = ok (map2 zeroext_val (sopn_tout o) vs0).

Lemma zeroext_val_id t v :
  type_of_val v = eval_atype t -> zeroext_val t v = v.
Proof. case: t v => // ws [] // ? w [= <-]. by rewrite /= zero_extend_u. Qed.

Lemma map2_zeroext_val_id tys vs :
  List.map type_of_val vs = map eval_atype tys -> map2 zeroext_val tys vs = vs.
Proof.
  elim: tys vs => [|ty tys ih] [|v vs] //= [hv hvs].
  by rewrite (zeroext_val_id hv) (ih _ hvs).
Qed.

End SPEC.

Section SYNTAX.

Context {asm_op syscall_state : Type} {sip : SemInstrParams asm_op syscall_state}.
Context (fresh_var_ident : v_kind -> instr_info -> PrimInt63.int -> string -> atype -> Ident.ident).
Context (fii : instr_info) (X : Sv.t).

Lemma fresh_aux_extP ii acc ty acc' x :
  fresh_aux_ext fresh_var_ident fii X ii acc ty = ok (acc', x) ->
  [/\ vtype x = ty, ~ Sv.In x X, ~ Sv.In x acc & acc' = Sv.add x acc].
Proof.
  rewrite /fresh_aux_ext; t_xrbindP => /Sv_memP hmem <- <- /=.
  by split => //; clear -hmem; SvD.fsetdec.
Qed.

Lemma toec_zeroext_extended_destsS ii tg acc xs tys tys' xs' c :
  toec_zeroext_extended_dests fresh_var_ident fii X ii tg acc xs tys tys' = ok (xs', c) ->
  [/\ ~~ has lv_write_mem xs',
      forall z, Sv.In z (vrvs xs') -> ~ Sv.In z X /\ ~ Sv.In z acc
    & all basic_i c].
Proof.
  elim: xs tys tys' acc xs' c => [|x xs ih] [|ty tys] [|ty' tys'] acc xs' c //=.
  - by move=> [<- <-]; split => // z; rewrite /vrvs /=; SvD.fsetdec.
  - by case: ty.
  case: ty => // ws; case: ty' => // ws'.
  case: x => [vi ty0 | > | > | > | >].
  - by t_xrbindP => _ -[xs1 c1] /ih [? ? ?] [<- <-].
  all: t_xrbindP => -[acc1 a] /fresh_aux_extP [_ haX hacc ->].
  all: t_xrbindP => -[xs1 c1] /ih [hall hfresh hbasic] [<- <-].
  all: split => // z; rewrite vrvs_cons vrv_var.
  all: move: (hfresh z); SvD.fsetdec.
Qed.

Lemma toec_zeroext_extended_cons ii tg acc x xs ws ws' tys tys' xs' c :
  (forall vi ty0, x <> Lnone vi ty0) ->
  toec_zeroext_extended_dests fresh_var_ident fii X ii tg acc
    (x :: xs) (aword ws :: tys) (aword ws' :: tys')
    = ok (xs', c) ->
  exists acc1 a xs1 c1,
    [/\ fresh_aux_ext fresh_var_ident fii X ii acc (aword ws') = ok (acc1, a),
        toec_zeroext_extended_dests fresh_var_ident fii X ii tg acc1 xs tys tys' = ok (xs1, c1),
        xs' = Lvar a :: xs1
      & c = MkI ii (Cassgn x tg (aword ws) (Papp1 (Ozeroext ws ws') (Plvar a))) :: c1].
Proof.
  case: x => [vi ty0 /(_ vi ty0) // | > _ | > _ | > _ | > _] /=.
  all: t_xrbindP => -[acc1 a] ha; t_xrbindP => -[xs1 c1] hd [<- <-].
  all: by exists acc1, a, xs1, c1.
Qed.

Lemma toec_zeroext_dests_basic ii tg xs tys tys' xs' c :
  toec_zeroext_dests fresh_var_ident fii X ii tg xs tys tys' = ok (xs', c) ->
  all basic_i c.
Proof.
  elim: xs tys tys' xs' c => [|x xs ih] [|ty tys] [|ty' tys'] xs' c //.
  - by move=> [_ <-].
  cbn [toec_zeroext_dests]; case: (ty == ty'); last by case/toec_zeroext_extended_destsS.
  by t_xrbindP => -[xs1 c1] /ih ? [_ <-].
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
Context (strip_zeroext : sopn -> sopn).
Hypothesis strip_zeroextP : strip_base_op_zeroext_spec strip_zeroext.

Context (p p' : prog) (ev : extra_val_t).
Hypothesis Hp : toec_zeroext_prog fresh_var_ident strip_zeroext p = ok p'.

Lemma toec_zeroext_fun_inv f f' :
  toec_zeroext_fun fresh_var_ident strip_zeroext f = ok f' ->
  [/\ f_info f = f_info f', f_contract f = f_contract f', f_tyin f = f_tyin f',
      f_params f = f_params f', f_tyout f = f_tyout f', f_res f = f_res f'
    & f_extra f = f_extra f'].
Proof. apply: rbindP => c Hc [= <-]. by case: f Hc. Qed.

Lemma toec_zeroext_eq_globs : p_globs p' = p_globs p.
Proof using Hp. by apply: rbindP Hp => fs Hfs [= <-]. Qed.

Lemma toec_zeroext_eq_extra : p_extra p' = p_extra p.
Proof using Hp. by apply: rbindP Hp => fs Hfs [= <-]. Qed.

Lemma toec_zeroext_get_fundef fn :
  if get_fundef (p_funcs p) fn is Some fd then
    exists2 fd', toec_zeroext_fun fresh_var_ident strip_zeroext fd = ok fd'
               & get_fundef (p_funcs p') fn = Some fd'
  else get_fundef (p_funcs p') fn = None.
Proof using Hp.
  apply: rbindP Hp => p'0 Hp' [= <-] /=.
  exact: get_map_cfprog_name_gen_aux fn Hp'.
Qed.

Lemma toec_zeroext_sem_pre fn fs :
  sem_pre p' fn fs = ok tt -> sem_pre p fn fs = ok tt.
Proof using Hp.
  rewrite /sem_pre toec_zeroext_eq_globs.
  move: (toec_zeroext_get_fundef fn).
  case: get_fundef => [fd [fd' hfd ->] | -> //].
  by case: (toec_zeroext_fun_inv hfd) => _ -> ->.
Qed.

Lemma toec_zeroext_sem_post fn vs fr :
  sem_post p' fn vs fr = ok tt -> sem_post p fn vs fr = ok tt.
Proof using Hp.
  rewrite /sem_post toec_zeroext_eq_globs.
  move: (toec_zeroext_get_fundef fn).
  case: get_fundef => [fd [fd' hfd ->] | -> //].
  by case: (toec_zeroext_fun_inv hfd) => _ -> ->.
Qed.

(* The copy [x := zeroext a] writes the extension of the word in [a]. *)
Lemma sem_assgn_zeroext x tg ws ws' (a : var_i) (w : word ws') (t t' : estate) :
  (evm t).[a] = Vword w ->
  sem_assgn p' x tg (aword ws) (Papp1 (Ozeroext ws ws') (Plvar a)) t = ok t' ->
  write_lval (wdb := true) (p_globs p') x (Vword (zero_extend ws w)) t = ok t'.
Proof.
  move=> hat; rewrite /sem_assgn /= /get_gvar /get_var hat /= /sem_sop1 /= truncate_word_u /=.
  by rewrite /truncate_val /= truncate_word_u.
Qed.

(* [t1] is the target state after the base operator, which wrote [xs'] in [t0];
   [t] is the target state before the copies [c], [s] the source state. Outside
   [X], i.e. on the fresh variables, [t] still agrees with [t1]. *)
Lemma toec_zeroext_extended_destsP fii X ii tg acc xs tys tys' xs' c vs0 (t0 t1 t s t' : estate) :
  toec_zeroext_extended_dests fresh_var_ident fii X ii tg acc xs tys tys' = ok (xs', c) ->
  Sv.Subset (vars_lvals xs) X ->
  List.map type_of_val vs0 = map eval_atype tys' ->
  write_lvals (wdb := true) (p_globs p') t0 xs' vs0 = ok t1 ->
  esem p' ev c t = ok t' ->
  st_eq_on X t s ->
  evm t =[\ X] evm t1 ->
  exists2 s', write_lvals (wdb := true) (p_globs p') s xs (map2 zeroext_val tys vs0) = ok s'
            & st_eq_on X t' s'.
Proof.
  elim: xs tys tys' acc xs' c vs0 t0 t s =>
    [|x xs ih] [|ty tys] [|ty' tys'] acc xs' c vs0 t0 t s //=.
  - move=> [<- <-] _; case: vs0 => [|//] _ _ [<-] hts _.
    by exists s.
  - by case: ty.
  case: ty => // ws; case: ty' => // ws'.
  rewrite vars_lvals_cons /vars_lval => hdests hsub.
  have hsubxs : Sv.Subset (vars_lvals xs) X by SvD.fsetdec.
  case: vs0 => [|v vs0] //= [/type_of_valI hv hvs].
  have [[vi [ty0 ?]] | hnn] : (exists vi ty0, x = Lnone vi ty0) \/ (forall vi ty0, x <> Lnone vi ty0).
  + by case: (x); eauto; right.
  - subst x; move: hdests => /=.
    t_xrbindP => /eqP -> -[xs1 c1] hrec [<- <-] /=.
    t_xrbindP => t0' /write_noneP [-> _ hdb] hw hc hts htt1.
    case: hv => [? | [w ?]]; subst v => //.
    rewrite /= /write_none (truncatable_type_of true (Vword (zero_extend ws w))) /=.
    exact: ih hrec hsubxs hvs hw hc hts htt1.
  have [acc1 [a [xs1 [c1 [ha hrec -> ->]]]]] := toec_zeroext_extended_cons hnn hdests.
  have [hta haX _ ?] := fresh_aux_extP ha; subst acc1.
  have [_ hfresh _] := toec_zeroext_extended_destsS hrec.
  move=> /=; t_xrbindP => t0' /write_varP [-> hdb _] hw.
  t_xrbindP => t2 ht2 hc hts htt1.
  case: hv => [? | [w ?]]; subst v => //.
  have hat : (evm t).[a] = Vword w.
  + have -> : (evm t).[a] = (evm t1).[a] by apply: htt1.
    have haxs : ~ Sv.In a (vrvs xs1) by move: (hfresh a); SvD.fsetdec.
    by rewrite -(vrvsP hw haxs) /= Vm.setP_eq vm_truncate_val_eq ?hta.
  move: ht2 => /(sem_assgn_zeroext hat) hwx.
  have hx : Sv.Subset (read_rv x) X by SvD.fsetdec.
  have [s2 hs2 hts2] := write_lval_st_eq_on hx hts hwx.
  rewrite hs2 /=.
  have htt2 : evm t2 =[\ X] evm t1.
  + apply: eq_exT htt1; apply: eq_exI (eq_exS (vrvP hwx)).
    SvD.fsetdec.
  apply: ih hrec hsubxs hvs hw hc _ htt2.
  by apply: st_eq_onI hts2; SvD.fsetdec.
Qed.

Lemma toec_zeroext_destsP fii X ii tg xs tys tys' xs' c vs0 (t s t1 t' : estate) :
  toec_zeroext_dests fresh_var_ident fii X ii tg xs tys tys' = ok (xs', c) ->
  Sv.Subset (vars_lvals xs) X ->
  List.map type_of_val vs0 = map eval_atype tys' ->
  st_eq_on X t s ->
  write_lvals (wdb := true) (p_globs p') t xs' vs0 = ok t1 ->
  esem p' ev c t1 = ok t' ->
  exists2 s', write_lvals (wdb := true) (p_globs p') s xs (map2 zeroext_val tys vs0) = ok s'
            & st_eq_on X t' s'.
Proof.
  elim: xs tys tys' xs' c vs0 t s => [|x xs ih] [|ty tys] [|ty' tys'] xs' c vs0 t s //.
  - move=> [<- <-] _; case: vs0 => [|//] _ hts [<-] [<-].
    by exists s.
  cbn [toec_zeroext_dests]; move=> + hsub.
  case: eqP => [<- | _] hdests htys hts.
  - (* the destination keeps its type: the base operator writes it *)
    move: hdests; t_xrbindP => -[xs1 c1] hrec [<- <-].
    rewrite vars_lvals_cons /vars_lval in hsub.
    have hsubxs : Sv.Subset (vars_lvals xs) X by SvD.fsetdec.
    case: vs0 htys => [|v vs0] //= [hv hvs].
    t_xrbindP => t2 hw hw' hc.
    rewrite zeroext_val_id //.
    have hx : Sv.Subset (read_rv x) X by SvD.fsetdec.
    have [s2 hs2 hts2] := write_lval_st_eq_on hx hts hw.
    rewrite hs2 /=.
    apply: ih hrec hsubxs hvs _ hw' hc.
    by apply: st_eq_onI hts2; SvD.fsetdec.
  move=> hw hc; apply: (toec_zeroext_extended_destsP hdests hsub htys hw hc) => //.
  have [hmem' hfresh _] := toec_zeroext_extended_destsS hdests.
  case: hts => hscs hmem hvm; split.
  - by rewrite (write_lvals_escs hw).
  - by rewrite -(write_lvals_memP hmem' hw).
  move=> z hz.
  have hzw : ~ Sv.In z (vrvs xs') by move: (hfresh z); SvD.fsetdec.
  by rewrite -(vrvsP hw hzw); apply: hvm.
Qed.

#[local] Lemma checker_st_eq_onP' : Checker_eq p' p checker_st_eq_on.
Proof using Hp. by apply checker_st_eq_onP; rewrite toec_zeroext_eq_globs. Qed.
#[local] Lemma checker_a_st_eq_onP' : Checker_a_eq p' p checker_a_st_eq_on.
Proof using Hp. by apply checker_a_st_eq_onP; rewrite toec_zeroext_eq_globs. Qed.

#[local] Hint Resolve checker_st_eq_onP' checker_a_st_eq_onP' : core.

Context {E E0 : Type -> Type} {wE : with_Error E E0} {rE : EventRels E0}.

Let Pi (i : instr) :=
  forall fii X c', Sv.Subset (vars_I i) X ->
  toec_zeroext_i fresh_var_ident strip_zeroext fii X i = ok c' ->
  wequiv_rec p' p ev ev eq_spec (st_eq_on X) c' [:: i] (st_eq_on X).

Let Pi_r (ir : instr_r) := forall ii, Pi (MkI ii ir).

Let Pc (c : cmd) :=
  forall fii X cs, Sv.Subset (vars_c c) X ->
  toec_zeroext_c (toec_zeroext_i fresh_var_ident strip_zeroext fii X) c = ok cs ->
  wequiv_rec p' p ev ev eq_spec (st_eq_on X) cs c (st_eq_on X).

Lemma toec_zeroext_body : forall c, Pc c.
Proof using strip_zeroextP Hp.
  apply (cmd_rect (Pr := Pi_r) (Pi := Pi) (Pc := Pc)).
  - done.
  - move=> fii X cs _ [<-].
    by apply wequiv_nil.
  - move=> i c hi hc fii X cs; rewrite vars_c_cons => hsub.
    rewrite /toec_zeroext_c /=; t_xrbindP => _ ci hci cs1 hcs1 <- <- /=.
    rewrite -cat1s; apply wequiv_cat with (st_eq_on X).
    + by apply: hi hci; SvD.fsetdec.
    by apply: (hc fii); [SvD.fsetdec | rewrite /toec_zeroext_c hcs1].
  - move=> x tg ty e ii fii X c' hsub [<-].
    rewrite vars_I_assgn /vars_lval in hsub.
    apply wequiv_assgn_rel_eq with checker_st_eq_on X => //.
    + by split; try done; SvD.fsetdec.
    by split; try done; SvD.fsetdec.
  - move=> xs tg o es ii fii X c' hsub /=.
    t_xrbindP => -[xs1 c1] hdests [<-].
    rewrite vars_I_opn in hsub.
    apply wequiv_basic_esem.
    + by rewrite /= (toec_zeroext_dests_basic hdests).
    (* the target runs the base operator, then the copies *)
    move=> t s t' hts; rewrite esem_cons /= /sem_sopn.
    t_xrbindP => t1 vs ves hves hvs hw hc.
    have [|ves' hves' ?] := read_es_st_eq_on _ hts hves; first by SvD.fsetdec.
    subst ves'.
    have [|s' hs' hts'] := toec_zeroext_destsP hdests _ (sopn_toutP hvs) hts hw hc; first by SvD.fsetdec.
    exists s' => //.
    by rewrite -toec_zeroext_eq_globs hves' /= (strip_zeroextP hvs) /= hs'.
  - move=> xs o es ii fii X c' hsub [<-].
    rewrite vars_I_syscall /vars_lvals in hsub.
    eapply wequiv_syscall_rel_eq_core with checker_st_eq_on X => //.
    + by split; try done; SvD.fsetdec.
    + by split; try done; SvD.fsetdec.
    move=> > -> H.
    by eexists; [exact H|].
  - move=> a ii fii X c' hsub [<-].
    rewrite vars_I_assert in hsub.
    eapply wequiv_assert_rel_eq with checker_a_st_eq_on => //.
    by split; try done; SvD.fsetdec.
  - move=> e c1 c2 hc1 hc2 ii fii X c' hsub /=.
    t_xrbindP => c1' hc1' c2' hc2' <-.
    rewrite vars_I_if in hsub.
    apply wequiv_if_rel_eq with checker_st_eq_on X X X => //.
    + by split; try done; SvD.fsetdec.
    + by apply: hc1 hc1'; SvD.fsetdec.
    by apply: hc2 hc2'; SvD.fsetdec.
  - move=> v dir lo hi c hc ii fii X c' hsub /=.
    t_xrbindP => c1 hc1 <-.
    rewrite vars_I_for in hsub.
    apply wequiv_for_rel_eq with checker_st_eq_on X X => //.
    + by split => //; rewrite /read_es /= read_eE; SvD.fsetdec.
    + by split; try done; SvD.fsetdec.
    by apply: hc hc1; SvD.fsetdec.
  - move=> a c1 e info c2 hc1 hc2 ii fii X c' hsub /=.
    t_xrbindP => c1' hc1' c2' hc2' <-.
    rewrite vars_I_while in hsub.
    apply wequiv_while_rel_eq with checker_st_eq_on X => //.
    + by split; try done; SvD.fsetdec.
    + by apply: hc1 hc1'; SvD.fsetdec.
    by apply: hc2 hc2'; SvD.fsetdec.
  move=> xs f es ii fii X c' hsub [<-].
  rewrite vars_I_call /vars_lvals in hsub.
  apply wequiv_call_rel_eq_wa with checker_st_eq_on X => //.
  - by split; try done; SvD.fsetdec.
  - by split; try done; SvD.fsetdec.
  - move=> s1 s2 vs [hscs hmem _].
    rewrite /mk_fstate hscs hmem.
    exact: toec_zeroext_sem_pre.
  - move=> ?? ->.
    exact: wequiv_fun_rec.
  move=> vs fr.
  exact: toec_zeroext_sem_post.
Qed.

Lemma toec_zeroext_l fn :
  wiequiv_f p' p ev ev (rpreF (eS := eq_spec)) fn fn (rpostF (eS := eq_spec)).
Proof using strip_zeroextP Hp.
  apply wequiv_fun_ind_wa => {}fn fn' fs' fs [<- <-] fd' hfd'.
  move: (toec_zeroext_get_fundef fn).
  case: get_fundef => [fd [fd'' hfd] | ]; last by rewrite hfd'.
  rewrite hfd' => -[?]; subst fd''.
  have [_ _ htyin hparams htyout hres hextra] := toec_zeroext_fun_inv hfd.
  exists fd => // hpre.
  split; first exact: toec_zeroext_sem_pre.
  move=> s hinit; exists s.
  - by apply: eq_initialize hinit; rewrite ?toec_zeroext_eq_extra.
  exists (st_eq_on (vars_fd fd)), (st_eq_on (vars_fd fd)); split => //.
  - move: hfd; rewrite /toec_zeroext_fun; t_xrbindP => cs hcs <-.
    by apply: toec_zeroext_body hcs; rewrite /vars_fd; SvD.fsetdec.
  - apply: wrequiv_weaken (st_eq_on_finalize (esym htyout) (esym hextra) (esym hres)) => //.
    by apply: st_eq_onI; rewrite -hres /vars_fd; SvD.fsetdec.
  by move=> fr1 fr2 ->; exact: toec_zeroext_sem_post.
Qed.

End PROOF.
