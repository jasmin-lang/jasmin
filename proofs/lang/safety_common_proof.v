(* * Semantic lemmas on the assertions of [safety_common.v].

   The safety passes conjoin the assertions they generate with [aands] and
   assert the conditions of the left values of an instruction before it, which
   [check_xs] licenses ([eq_ex_sem_aands]). [safe_assertP] relates a sequence
   of assertions run on one side to the empty command on the other. *)

From mathcomp Require Import ssreflect ssrfun ssrbool ssralg eqtype word_ssrZ.
From ITree Require Import Sum.
Require Import psem safety_common.
Import Utf8.

(* ------------------------------------------------------------------------- *)
(* Extended types and [wint] operators                                        *)

Lemma is_wi1P o :
  match is_wi1 o with
  | Some(s, oi) => o = Owi1 s oi
  | None =>
     let t := etype_of_op1 o in
     sign_of_etype t.1 = None /\ sign_of_etype t.2 = None
  end.
Proof. by case: o => // -[]. Qed.

Lemma is_wi2P o :
  match is_wi2 o with
  | Some(s, sz, oi) => o = Owi2 s sz oi
  | None =>
     let t := etype_of_op2 o in
     [/\ sign_of_etype t.1.1 = None
       , sign_of_etype t.1.2 = None
       & sign_of_etype t.2 = None]
  end.
Proof.
  case: o => //;
  match goal with
  | |- signedness -> _ => move=> ?
  | |- _ => idtac
  end; case => //=.
Qed.

Lemma esubtype_sign_of t1 t2 : esubtype t1 t2 -> sign_of_etype t2 = sign_of_etype t1.
Proof. by case: t1 t2 => [||ws1 l1| [[]|] sz1] [||ws2 l2|[[]|] sz2]. Qed.

Lemma sign_of_to_etype_None ty : sign_of_etype (to_etype None ty) = None.
Proof. by case: ty. Qed.

Lemma to_atypeK sg t : to_atype (to_etype sg t) = t.
Proof. by case: t. Qed.

Lemma to_etype_to_atype et : to_etype (sign_of_etype et) (to_atype et) = et.
Proof. by case: et => // -[]. Qed.

Lemma subtype_twint sg sz t : esubtype (twint sg sz) t -> t = twint sg sz.
Proof. by case: t => //= -[] // ??/andP[/eqP -> /eqP ->]. Qed.

Lemma eq_to_etype_eval s1 s2 ty1 ty2 :
  to_etype s1 ty1 = to_etype s2 ty2 -> eval_atype ty1 = eval_atype ty2.
Proof.
  by case: ty1 ty2 => [||w1 len1|w1] [||w2 len2|w2] //= [] h1 h2; rewrite h2 ?h1.
Qed.

Lemma read_aands as_ : Sv.Equal (read_eassert (aands as_)) (read_easserts as_).
Proof.
  elim: as_ => //= a l hrec; rewrite read_easserts_cons -hrec => {hrec}.
  case: l.
  + by rewrite /= /read_easserts /=; clear; SvD.fsetdec.
  move=> b l; move: (b::l) => {b} {}l.
  by rewrite read_eassert_Pand.
Qed.

Lemma use_mem_aands as_ : use_mem_eassert (aands as_) = has use_mem_eassert as_.
Proof.
  elim: as_ => //=.
  move=> a [ /= | a' l] hl.
  + by rewrite orbF.
  by move: (a'::l) hl => {a'} {}l <-.
Qed.

Lemma read_e_sc_to_e es c :
  Sv.Subset (read_e (sc_to_e eint_of_word es c)) (read_es es).
Proof.
elim: c => [b | z | k | o c ih | o c1 ih1 c2 ih2 | o c1 _ c2 _ c3 _] /=.
1,2,6: by rewrite /read_e /=; SvD.fsetdec.
- elim: es k => [ | e es ih] [ | k] /=; rewrite ?read_es_cons; try by rewrite /read_e /=; SvD.fsetdec.
  by have := ih k; SvD.fsetdec.
- by case: o => //= *; case: c ih => //=; rewrite read_e_Papp1.
by rewrite read_e_Papp2; SvD.fsetdec.
Qed.

Section LEMMAS.

Context
  {asm_op syscall_state : Type}
  {ep : EstateParams syscall_state}
  {spp : SemPexprParams}.

#[local] Existing Instance nosubword.
#[local] Existing Instance withassert.

(* ------------------------------------------------------------------------- *)
(* Conjunctions of assertions                                                 *)

Lemma aandE gd s a1 a2 :
  sem_eassert gd s (Pand a1 a2) = ok true <->
  sem_eassert gd s a1 = ok true /\ sem_eassert gd s a2 = ok true.
Proof.
  split.
  + rewrite /=; t_xrbindP => b1 h1 b2 h2 /andP [] hb1 hb2; split.
    + by rewrite h1 hb1.
    by rewrite h2 hb2.
  by move=> [] h1 h2; rewrite /= h1 h2.
Qed.

Lemma aandsE_cons gd s a as_ :
  sem_eassert gd s (aands (a::as_)) = ok true <->
  sem_eassert gd s a = ok true /\ sem_eassert gd s (aands as_) = ok true.
Proof.
  case: as_ => /=.
  + by split => [h | []].
  by move=> ??; rewrite aandE.
Qed.

Lemma aandsE_cat gd s as1 as2 :
  sem_eassert gd s (aands (as1 ++ as2)) = ok true <->
  sem_eassert gd s (aands as1) = ok true /\ sem_eassert gd s (aands as2) = ok true.
Proof.
  elim: as1 => /=.
  + by split => [h | []].
  by move=> a as1 hrec; rewrite !aandsE_cons hrec; tauto.
Qed.

(* ------------------------------------------------------------------------- *)
(* The conditions of the left values                                          *)

(* A conjunction of assertions reads the same in two states that agree outside
   [W], when it reads nothing of [W], and that have the same memory unless it
   does not use the memory. [check_xs] establishes the two side conditions for
   the conditions attached to the left values of an instruction, which are
   asserted before its writes. *)
Lemma eq_ex_sem_aands gd (sc : safety_asserts) s1 s2 okmem W :
  okmem || ~~ has use_mem_eassert sc ->
  disjoint (read_easserts sc) W ->
  evm s1 =[\W] evm s2 ->
  (okmem -> emem s1 = emem s2) ->
  sem_eassert gd s1 (aands sc) = sem_eassert gd s2 (aands sc).
Proof.
  rewrite -read_aands -use_mem_aands.
  move: (aands _) => a hokm /Sv.is_empty_spec hdisj hvm hmem.
  have ? : evm s1 =[read_eassert a] evm s2.
  + by move=> x hx; apply hvm; SvD.fsetdec.
  case: okmem hokm hmem => /=.
  + by move=> _ /(_ erefl) hmem; apply: eq_on_sem_eassert.
  by move=> huse _; apply: use_mem_eassertP_eq_on.
Qed.

(* ------------------------------------------------------------------------- *)
(* Running the generated assertions                                           *)

Section ASSERT_LEFT.

Context {sip : SemInstrParams asm_op syscall_state}.
#[local] Existing Instance progUnit.
#[local] Existing Instance indirect_c.

Context {E E0 : Type -> Type} {wE : with_Error E E0} {rE0 : EventRels E0}.
Context {sem_F1 sem_F2 : sem_Fun E} {keep1 keep2 : KeepAssumes E}.
Context {wa1 wa2 : WithAssert} {sm1 sm2 : SemMode}.
Variable (p1 p2 : uprog) (ev : extra_val_t).

Notation wequiv_k := (wequiv (wa1 := wa1) (wa2 := wa2) (sm1 := sm1) (sm2 := sm2)
  (keep1 := keep1) (keep2 := keep2) (sem_F1 := sem_F1) (sem_F2 := sem_F2) (rE0 := rE0)
  p1 p2 ev ev).

Notation gd := (p_globs p1).

(* An assertion of the left side alone, in any mode: in keep mode, an
   assumption has to hold; any other assertion that fails is an error. *)
Lemma wequiv_assert_left_keep (P Q : estate -> estate -> Prop) ii a :
  (assert_allowed (wa:=wa1) -> forall s t, P s t ->
     (isSome keep1 -> is_assume_label a.1 -> sem_eassert gd s a.2 = ok true) /\
     (sem_eassert gd s a.2 = ok true -> Q s t)) ->
  wequiv_k P [:: MkI ii (Cassert a)] [::] Q.
Proof.
  move=> h.
  case hk: (isSome keep1 && is_assume_label a.1).
  + move: hk => /andP [hk1 hk2]; apply wequiv_assume_left => ha s t /(h ha) [h1 h2].
    by have := h1 hk1 hk2; split => //; apply h2.
  apply wequiv_assert_esem_label.
  + by case: (keep1) hk => //= _ -> _.
  move=> s t s' hP; rewrite /sem_assert; t_xrbindP => ha b hb hbt _ <-.
  by exists t => //; have [_ ] := h ha _ _ hP; apply; rewrite hb; case: b hb hbt.
Qed.

(* A sequence of assertions of the left side alone. *)
Lemma wequiv_asserts_left_keep (P Q : estate -> estate -> Prop) ii (a_s : seq assertion) :
  assert_allowed (wa:=wa1) ->
  (forall s t, P s t ->
     (forall a, List.In a a_s -> isSome keep1 -> is_assume_label a.1 ->
        sem_eassert gd s a.2 = ok true) /\
     ((forall a, List.In a a_s -> sem_eassert gd s a.2 = ok true) -> Q s t)) ->
  wequiv_k P [seq MkI ii (Cassert a) | a <- a_s] [::] Q.
Proof.
  move=> ha h.
  apply wequiv_weaken with
    (fun s t => P s t /\ forall a, List.In a (@nil assertion) -> sem_eassert gd s a.2 = ok true) Q => //.
  have {h} : forall s t, P s t ->
     (forall a, List.In a a_s -> isSome keep1 -> is_assume_label a.1 ->
        sem_eassert gd s a.2 = ok true) /\
     ((forall a, List.In a ([::] ++ a_s) -> sem_eassert gd s a.2 = ok true) -> Q s t) by [].
  elim: a_s [::] => [ | a0 a_s hrec] /= a_s0 h.
  + apply wequiv_nil => s t [hP hpre]; apply: (h _ _ hP).2 => a; rewrite cats0; apply hpre.
  rewrite -(cat0s [::]) -cat1s.
  apply wequiv_cat with
    (fun s t => P s t /\ forall a, List.In a (a_s0 ++ [:: a0]) -> sem_eassert gd s a.2 = ok true).
  + apply wequiv_assert_left_keep => _ s t [hP hpre]; split.
    + by move=> hk hl; apply: (h _ _ hP).1 hk hl; left.
    by move=> h0; split => // a /List.in_app_iff [/hpre // | [<- // | []]].
  apply: hrec => s t hP; split.
  + by move=> a hin; apply: (h _ _ hP).1; right.
  by rewrite -catA; apply: (h _ _ hP).2.
Qed.

End ASSERT_LEFT.

Section SAFE_ASSERT.

Context {sip : SemInstrParams asm_op syscall_state}.
#[local] Existing Instance progUnit.
#[local] Existing Instance indirect_c.

Context {E E0 : Type -> Type} {wE : with_Error E E0} {rE : EventRels E0}.
Context {keep1 keep2 : KeepAssumes E}.
Variable (p1 p2 : uprog) (ev : extra_val_t).

Notation gd := (p_globs p1).

(* [safe_assert ii scs] leaves the state untouched and establishes that every
   condition of [scs] holds, while the right-hand side does nothing. The
   conditions are evaluated on the left, in the total mode. Their label is not
   one of the assumptions: in keep mode too, a failing one is an error. *)
Lemma safe_assertP {wa : WithAssert} {sm1 sm2 : SemMode} R spec ii scs :
  wequiv_rec (wa1:=wa) (wa2:=wa) (sm1:=sm1) (sm2:=sm2) (keep1:=keep1) (keep2:=keep2)
    p1 p2 ev ev spec R (safe_assert ii scs) [::]
    (fun s1 s2 => R s1 s2 /\ sem_eassert gd s1 (aands scs) = ok true).
Proof.
  apply wkequiv_eq_pred => s1 s2 hR.
  apply wequiv_weaken with (eq_init s1 s2)
    (fun t1 t2 => eq_init s1 s2 t1 t2 /\ sem_eassert gd s1 (aands scs) = ok true).
  - by move=> ?? [].
  - by move=> t1 t2 [[-> ->] h]; split.
  elim: scs => [| sc scs hrec].
  - by apply wequiv_nil => ?? [-> ->]; split.
  rewrite /= -(cats0 [::]) -cat1s.
  rewrite -/(aands (sc :: scs)).
  apply wequiv_cat with
    (fun t1 t2 => eq_init s1 s2 t1 t2 /\ sem_eassert gd s1 sc = ok true).
  - by apply wequiv_assert_left_keep => _ ?? [-> ->]; split => // h; split.
  apply wkequiv_eq_pred => t1 t2 [[-> ->] hsc].
  apply wequiv_weaken with (eq_init s1 s2)
    (fun u1 u2 => (u1 = s1 /\ u2 = s2) /\ sem_eassert gd s1 (aands scs) = ok true).
  - by move=> ?? [].
  - move=> u1 u2 [[-> ->] h]; split; first by [].
    by apply/aandsE_cons; split; [exact hsc | exact h].
  exact hrec.
Qed.

End SAFE_ASSERT.

Section SAME_ASSERT.

Context {sip : SemInstrParams asm_op syscall_state}.
#[local] Existing Instance progUnit.
#[local] Existing Instance indirect_c.

Context {E E0 : Type -> Type} {wE : with_Error E E0} {rE : EventRels E0}.
Context {keep : KeepAssumes E}.
Variable (p1 p2 : uprog) (ev : extra_val_t).

(* The same assertion on both sides, both in the default mode or both in keep
   mode, where its evaluations are equal: an assumption raises the same event
   on both sides. *)
Lemma wequiv_assert_same {wa : WithAssert} {sm1 sm2 : SemMode} (spec : EquivSpec)
    (P Q : estate -> estate -> Prop) ii1 ii2 lbl a1 a2 :
  (forall inj, keep = Some inj ->
     forall l, is_assume_label l -> EPreRel (rE0 := rE) (inj _ (Assume l)) (inj _ (Assume l))) ->
  (assert_allowed (wa:=wa) -> forall s t, P s t ->
     sem_eassert (p_globs p1) s a1 = sem_eassert (p_globs p2) t a2 /\
     (sem_eassert (p_globs p1) s a1 = ok true -> Q s t)) ->
  wequiv_rec (wa1:=wa) (wa2:=wa) (sm1:=sm1) (sm2:=sm2) (keep1:=keep) (keep2:=keep)
    p1 p2 ev ev spec P [:: MkI ii1 (Cassert (lbl, a1))] [:: MkI ii2 (Cassert (lbl, a2))] Q.
Proof.
  move=> hinj h.
  case hk: keep hinj => [inj | ] hinj.
  + case hl: (is_assume_label lbl).
    + eapply wequiv_assume with (inj1 := fun T e => inr1 (inj T e))
        (inj2 := fun T e => inr1 (inj T e)).
      1,2: by [].
      1,2: exact hl.
      + by move=> l /(hinj _ erefl); apply: EPreRel_rec_inr.
      move=> s t hP; rewrite /sem_assert /=.
      case ha: assert_allowed => //=.
      have [-> hQ] := h ha s t hP; split => //.
      t_xrbindP => b hb hbt.
      by move=> _; apply hQ; rewrite hb; case: b hb hbt.
    apply wequiv_assert_label; first by rewrite hl.
    move=> ha; split => // s t hP hs; have [heq hQ] := h ha s t hP.
    by rewrite /= -heq; split => //; apply hQ.
  apply (wequiv_assert (default1 := erefl)).
  move=> ha; split => // s t hP hs; have [heq hQ] := h ha s t hP.
  by rewrite /= -heq; split => //; apply hQ.
Qed.

End SAME_ASSERT.

End LEMMAS.

(* ------------------------------------------------------------------------- *)
(* The conjuncts of an assertion                                              *)

Section HOLDS.

Context
  {wsw : WithSubWord} {syscall_state : Type} {ep : EstateParams syscall_state}
  {spp : SemPexprParams} (gd : glob_decls).

Definition holds (s : estate) (a : eassert) := sem_eassert gd s a = ok true.

Lemma holds1 s a : holds s a <-> forall c, List.In c [:: a] -> holds s c.
Proof. by split => [h c [<- | []] | h]; [ | apply h; left]. Qed.

Lemma holds_and s a1 a2 : holds s (Pand a1 a2) <-> holds s a1 /\ holds s a2.
Proof.
  rewrite /holds /=; split; last by move=> [-> ->].
  by t_xrbindP => b1 -> b2 -> /= /andP [-> ->].
Qed.

Lemma holds_app s l1 l2 :
  (forall c, List.In c (l1 ++ l2) -> holds s c) <->
  (forall c, List.In c l1 -> holds s c) /\ (forall c, List.In c l2 -> holds s c).
Proof.
  by split => [h | [h1 h2] c /List.in_app_iff []]; [split => c hc; apply h; apply/List.in_app_iff; auto | apply h1 | apply h2].
Qed.

(* An assertion holds when all its conjuncts do. *)
Lemma conj_pexprP s e :
  holds s (Pexpr e) <-> forall c, List.In c (conj_pexpr e) -> holds s c.
Proof.
  elim/pexpr_ind: e; try by intros; apply holds1.
  move=> op e1 h1 e2 h2; case: op; try by intros; apply holds1.
  rewrite /= -/(conj_pexpr e1) -/(conj_pexpr e2) holds_app -h1 -h2 /holds /=.
  split.
  + t_xrbindP => v v1 -> v2 -> /=; rewrite /sem_sop2 /=.
    t_xrbindP => b1 /to_boolI -> b2 /to_boolI -> <- /=.
    by case: b1; case: b2.
  move=> [].
  by t_xrbindP => v1 -> /to_boolI -> v2 -> /to_boolI -> /=.
Qed.

Lemma conjunctsP s a :
  holds s a <-> forall c, List.In c (conjuncts a) -> holds s c.
Proof.
  elim: a => /=; try by intros; apply holds1.
  + by move=> e; apply conj_pexprP.
  by move=> a1 h1 a2 h2; rewrite holds_and h1 h2 holds_app.
Qed.

Lemma mk_andP s k ks :
  holds s (mk_and k ks) <-> forall c, List.In c (k :: ks) -> holds s c.
Proof.
  elim: ks k => [ | k' ks hrec] k /=; first by apply holds1.
  rewrite holds_and hrec /=.
  by split => [[hk h] c [<- // | hc] | h]; [apply h | split => [ | c hc]; apply h; auto].
Qed.

End HOLDS.

(* ------------------------------------------------------------------------- *)
(* Assumptions                                                                *)

(* An assertion that tests the initialisation of no variable. Under the
   relations of the passes that change the initialisation of variables that
   nothing reads, it evaluates alike on both sides. *)
Fixpoint no_var_init (a : eassert) : bool :=
  match a with
  | Pis_var_init _ => false
  | Pand a1 a2 => no_var_init a1 && no_var_init a2
  | Pexpr _ | PappN_safety _ _ | Pis_mem_init _ _ => true
  end.

Lemma no_var_init_mk_and a as_ :
  no_var_init (mk_and a as_) = no_var_init a && all no_var_init as_.
Proof. by elim: as_ a => [ | a' as_ ih] a /=; rewrite ?andbT // ih. Qed.

Section ASSUME_INIT.

Context {asm_op : Type} {asmop : asmOp asm_op} {pT : progT}.

(* The assumptions of the code test the initialisation of no variable. *)
Fixpoint assume_init_free_i (i : instr) : bool :=
  let: MkI _ ir := i in
  match ir with
  | Cassert a => is_assume_label a.1 ==> no_var_init a.2
  | Cif _ c1 c2 | Cwhile _ c1 _ _ c2 =>
    all assume_init_free_i c1 && all assume_init_free_i c2
  | Cfor _ _ c => all assume_init_free_i c
  | Cassgn _ _ _ _ | Copn _ _ _ _ | Csyscall _ _ _ | Ccall _ _ _ => true
  end.

Definition assume_init_free_c (c : cmd) : bool := all assume_init_free_i c.

Definition assume_init_free_prog (p : prog) : bool :=
  all (fun f => assume_init_free_c f.2.(f_body)) (p_funcs p).

Lemma assume_init_free_get (p : prog) fn fd :
  assume_init_free_prog p -> get_fundef (p_funcs p) fn = Some fd ->
  assume_init_free_c fd.(f_body).
Proof.
move=> + /get_fundef_in'; rewrite /assume_init_free_prog.
by elim: (p_funcs p) => //= -[fn' fd'] l ih /andP [hfd' hl] [[_ <-] // | /(ih hl)].
Qed.

End ASSUME_INIT.

