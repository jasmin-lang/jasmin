(* * Semantic lemmas on the assertions of [safety_common.v].

   The safety passes conjoin the assertions they generate with [aands] and
   assert the conditions of the left values of an instruction before it, which
   [check_xs] licenses ([eq_ex_sem_aands]). [safe_assertP] relates a sequence
   of assertions run on one side to the empty command on the other. *)

From mathcomp Require Import ssreflect ssrfun ssrbool ssralg eqtype word_ssrZ.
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

Section SAFE_ASSERT.

Context {sip : SemInstrParams asm_op syscall_state}.
#[local] Existing Instance progUnit.
#[local] Existing Instance indirect_c.

Context {E E0 : Type -> Type} {wE : with_Error E E0} {rE : EventRels E0}.
Variable (p1 p2 : uprog) (ev : extra_val_t).

Notation gd := (p_globs p1).

(* [safe_assert ii scs] leaves the state untouched and establishes that every
   condition of [scs] holds, while the right-hand side does nothing. The
   conditions are evaluated on the left, in the total mode. *)
Lemma safe_assertP {wa : WithAssert} {sm1 sm2 : SemMode} R spec ii scs :
  wequiv_rec (wa1:=wa) (wa2:=wa) (sm1:=sm1) (sm2:=sm2) p1 p2 ev ev spec R (safe_assert ii scs) [::]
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
  - by apply wequiv_assert_left => _ ?? [-> ->] h; split.
  apply wkequiv_eq_pred => t1 t2 [[-> ->] hsc].
  apply wequiv_weaken with (eq_init s1 s2)
    (fun u1 u2 => (u1 = s1 /\ u2 = s2) /\ sem_eassert gd s1 (aands scs) = ok true).
  - by move=> ?? [].
  - move=> u1 u2 [[-> ->] h]; split; first by [].
    by apply/aandsE_cons; split; [exact hsc | exact h].
  exact hrec.
Qed.

End SAFE_ASSERT.

End LEMMAS.
