(* * The language of the safety conditions.

   A safety condition is a boolean expression on the arguments of an
   operation: [IVar n] denotes its n-th argument and the expression operators
   themselves are used to compute. Conditions are interpreted with the
   *total* semantics of [sem_op_total.v], so that their meaning does not
   depend on the failures they are there to rule out.

   This file holds the language, its typing, the check [check_safe] that an
   operation performs on the values of its arguments, the construction
   [mk_sem_op] of a partial semantics from a total one guarded by conditions,
   the library of the conditions the operators are made of ([sc_toint],
   [sc_in_range], ...), and the conditions of the array and memory accesses
   ([sc_get], [sc_set], ...).
   Which conditions each expression operator carries is in [op_semi.v]. *)

(* ** Imports and settings *)
From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat seq eqtype ssralg.
From mathcomp Require Import word_ssrZ.
Require Export sem_op_total.
Require Import values.
Import Utf8.

Local Open Scope Z_scope.
Local Open Scope seq_scope.

(* -------------------------------------------------------------------- *)
(* ** Conditions on the arguments of an operation                        *)

(* A boolean expression on the arguments of an operation. [IVar n] refers to
   the n-th argument. *)
Inductive safety_cond :=
  | IBool of bool
  | IConst of Z
  | IVar of nat
  | IOp1 of sop1 & safety_cond
  | IOp2 of sop2 & safety_cond & safety_cond.

(* An assertion is a condition, or a predicate of the safety conditions
   ([opN_safety]) on expressions. The predicates all take three arguments, so
   they need no list. *)
Variant safety_assert :=
  | ICond of safety_cond
  | IOpN_safety of opN_safety & safety_cond & safety_cond & safety_cond.

Coercion ICond : safety_cond >-> safety_assert.

(* The interpretation goes through the *total* semantics of the operators, so
   that it does not depend on [sem_sop1_typed]/[sem_sop2_typed] failing. *)
Fixpoint sem_safety_cond (vs : values) (c : safety_cond) : exec value :=
  match c with
  | IBool b => ok (Vbool b)
  | IConst z => ok (Vint z)
  | IVar n => ok (nth undef_b vs n)
  | IOp1 o c =>
    Let v := sem_safety_cond vs c in
    Let x := of_val _ v in
    ok (to_val (sem_sop1_total o x))
  | IOp2 o c1 c2 =>
    Let v1 := sem_safety_cond vs c1 in
    Let v2 := sem_safety_cond vs c2 in
    Let x1 := of_val _ v1 in
    Let x2 := of_val _ v2 in
    ok (to_val (sem_sop2_total o x1 x2))
  end.

Definition sem_safety_assert (vs : values) (c : safety_assert) : exec value :=
  match c with
  | ICond c => sem_safety_cond vs c
  | IOpN_safety o c1 c2 c3 =>
    Let v1 := sem_safety_cond vs c1 in
    Let v2 := sem_safety_cond vs c2 in
    Let v3 := sem_safety_cond vs c3 in
    Let b := app_sopn _ (sem_prod_ok _ (sem_opN_safety_total o)) [:: v1; v2; v3] in
    ok (Vbool b)
  end.

(* A condition that is not a boolean (in particular an ill-typed one, whose
   interpretation is an error) counts as false. *)
Definition safety_cond_holds (vs : values) (c : safety_cond) : bool :=
  if sem_safety_cond vs c is Ok (Vbool b) then b else false.

Definition safety_assert_holds (vs : values) (a : safety_assert) : bool :=
  if sem_safety_assert vs a is Ok (Vbool b) then b else false.

(* On a condition, the two levels agree. *)
Lemma safety_assert_holdsE vs (c : safety_cond) :
  safety_assert_holds vs c = safety_cond_holds vs c.
Proof. by []. Qed.

(* -------------------------------------------------------------------- *)
(* ** Typing                                                             *)

(* [safety_cond_type tin c] is the type of [c] when the arguments have types
   [tin]. An operator expecting an argument of type [t] accepts a
   sub-condition of type [t'] as soon as [subctype t t'], which is exactly
   what [of_val] accepts (for words: a word of at least that size). *)
Fixpoint safety_cond_type (tin : seq ctype) (c : safety_cond) : option ctype :=
  match c with
  | IBool _ => Some cbool
  | IConst _ => Some cint
  | IVar n => if (n < size tin)%nat then Some (nth cbool tin n) else None
  | IOp1 o c =>
    let t := type_of_op1 o in
    if safety_cond_type tin c is Some t1 then
      if subctype (eval_atype t.1) t1 then Some (eval_atype t.2) else None
    else None
  | IOp2 o c1 c2 =>
    let t := type_of_op2 o in
    if safety_cond_type tin c1 is Some t1 then
      if safety_cond_type tin c2 is Some t2 then
        if subctype (eval_atype t.1.1) t1 && subctype (eval_atype t.1.2) t2
        then Some (eval_atype t.2) else None
      else None
    else None
  end.

Definition safety_assert_type (tin : seq ctype) (c : safety_assert) : option ctype :=
  match c with
  | ICond c => safety_cond_type tin c
  | IOpN_safety o c1 c2 c3 =>
    if safety_cond_type tin c1 is Some t1 then
      if safety_cond_type tin c2 is Some t2 then
        if safety_cond_type tin c3 is Some t3 then
          if all2 subctype (map eval_atype (type_of_opN_safety o).1) [:: t1; t2; t3]
          then Some cbool else None
        else None
      else None
    else None
  end.

(* A well-typed condition is one that evaluates to a boolean. *)
Definition safety_cond_wt (tin : seq ctype) (c : safety_cond) : bool :=
  safety_cond_type tin c == Some cbool.

Definition safety_assert_wt (tin : seq ctype) (c : safety_assert) : bool :=
  safety_assert_type tin c == Some cbool.

Lemma safety_assert_wtE tin (c : safety_cond) : safety_assert_wt tin c = safety_cond_wt tin c.
Proof. by []. Qed.

(* The variables of a condition are among the first [n] arguments. *)
Fixpoint safety_cond_below (n : nat) (c : safety_cond) : bool :=
  match c with
  | IBool _ | IConst _ => true
  | IVar k => (k < n)%nat
  | IOp1 _ c => safety_cond_below n c
  | IOp2 _ c1 c2 => safety_cond_below n c1 && safety_cond_below n c2
  end.

Definition safety_assert_below (n : nat) (c : safety_assert) : bool :=
  match c with
  | ICond c => safety_cond_below n c
  | IOpN_safety _ c1 c2 c3 =>
    [&& safety_cond_below n c1, safety_cond_below n c2 & safety_cond_below n c3]
  end.

(* Extra arguments do not change the type of a condition: the descriptors that
   extend the arguments of an instruction ([mk_cond], the shifted variants)
   need this to keep their conditions well typed. *)
Lemma safety_cond_type_cat tin tin' c t :
  safety_cond_type tin c = Some t -> safety_cond_type (tin ++ tin') c = Some t.
Proof.
elim: c t => //=.
+ move=> k t; case: ifP => // hk [<-].
  by rewrite nth_cat hk size_cat (ltn_addr _ hk).
+ move=> o c ih t; case heq: (safety_cond_type tin c) => [t1|] //=; case: ifP => // hsub [<-].
  by rewrite (ih _ heq) /= hsub.
move=> o c1 ih1 c2 ih2 t.
case heq1: (safety_cond_type tin c1) => [t1|] //=.
case heq2: (safety_cond_type tin c2) => [t2|] //=.
case: ifP => // hsub [<-].
by rewrite (ih1 _ heq1) (ih2 _ heq2) /= hsub.
Qed.

Lemma safety_cond_wt_cat tin tin' c :
  safety_cond_wt tin c -> safety_cond_wt (tin ++ tin') c.
Proof. by rewrite /safety_cond_wt => /eqP /safety_cond_type_cat ->. Qed.

Lemma all_safety_cond_wt_cat tin tin' l :
  all (safety_cond_wt tin) l -> all (safety_cond_wt (tin ++ tin')) l.
Proof. by apply: sub_all => c; apply: safety_cond_wt_cat. Qed.

(* The variables of a well-typed condition are among the arguments. *)
Lemma safety_cond_type_below tin c t :
  safety_cond_type tin c = Some t -> safety_cond_below (size tin) c.
Proof.
elim: c t => //=.
+ by move=> k t; case: ifP.
+ move=> o c ih t; case heq: (safety_cond_type tin c) => [t1|] //=; case: ifP => // _ _.
  by apply: ih heq.
move=> o c1 ih1 c2 ih2 t.
case heq1: (safety_cond_type tin c1) => [t1|] //=.
case heq2: (safety_cond_type tin c2) => [t2|] //=.
case: ifP => // _ _.
by rewrite (ih1 _ heq1) (ih2 _ heq2).
Qed.

(* The interpretation only depends on the arguments the condition reads. *)
Lemma sem_safety_cond_cat (vs vs' : values) c :
  safety_cond_below (size vs) c -> sem_safety_cond (vs ++ vs') c = sem_safety_cond vs c.
Proof.
elim: c => //=.
+ by move=> k hk; rewrite nth_cat hk.
+ by move=> o c ih h; rewrite ih.
by move=> o c1 ih1 c2 ih2 /andP [h1 h2]; rewrite ih1 // ih2.
Qed.

(* A well-typed condition evaluates to a value on arguments of the announced
   types. *)
Lemma safety_cond_type_ok tin (vs : values) c t :
  List.Forall2 (fun (t : ctype) v => exists x : sem_t t, v = to_val x) tin vs ->
  safety_cond_type tin c = Some t ->
  exists x : sem_t t, sem_safety_cond vs c = ok (to_val x).
Proof.
move=> hall; elim: c t => /=.
1,2: by move=> x t [<-]; eexists.
+ move=> k t; case: ifP => // hk [<-].
  by have [x hx] := Forall2_nth hall cbool undef_b hk; exists x; rewrite hx.
+ move=> o c ih t.
  case heq: (safety_cond_type tin c) => [t1|] //=; case: ifP => // hsub [<-].
  have [x1 ->] := ih _ heq.
  have [y hy] := of_val_subctype_ok x1 hsub.
  by rewrite /= hy /=; eexists.
move=> o c1 ih1 c2 ih2 t.
case heq1: (safety_cond_type tin c1) => [t1|] //=.
case heq2: (safety_cond_type tin c2) => [t2|] //=.
case: ifP => // /andP [hsub1 hsub2] [<-].
have [x1 ->] := ih1 _ heq1; have [x2 ->] := ih2 _ heq2.
have [y1 hy1] := of_val_subctype_ok x1 hsub1.
have [y2 hy2] := of_val_subctype_ok x2 hsub2.
by rewrite /= hy1 /= hy2 /=; eexists.
Qed.

(* -------------------------------------------------------------------- *)
(* ** Checking the conditions                                            *)

(* The safety check: in the [partial] mode, if one of the conditions fails,
   the operation raises the error it declares; in the [total] mode nothing is
   checked. *)
Definition check_safe {sm : SemMode} (vs : values) (safe : seq safety_assert) (err : error) :
    exec unit :=
  if is_total || all (safety_assert_holds vs) safe then ok tt else Error err.

(* The arguments are collected, as values, in [vs] along the [sem_prod], and
   [P] is applied to them and to the result. *)
Fixpoint mk_semi_aux {T T'} (P : values -> T -> exec T') (vs : values) (tin : seq ctype) :
  sem_prod tin T -> sem_prod tin (exec T') :=
  match tin return sem_prod tin T -> sem_prod tin (exec T') with
  | [::] => fun t => P vs t
  | t :: tin => fun o v => @mk_semi_aux T T' P (rcons vs (to_val v)) tin (o v)
  end.
Arguments mk_semi_aux {T T'} P vs tin _ : assert.

(* -------------------------------------------------------------------- *)
(* ** The semantics of an operation from its conditions                  *)

(* An operation with exactly one output: the conditions are checked on the
   arguments, then the total semantics is returned. *)
Definition mk_sem_op {sm : SemMode} (tin : seq ctype) (t : ctype) (safe : seq safety_assert)
    (err : error) (f : sem_prod tin (sem_t t)) : sem_prod tin (exec (sem_t t)) :=
  mk_semi_aux (fun vs r => Let _ := check_safe vs safe err in ok r) [::] tin f.
Arguments mk_sem_op {sm tin t} safe err f : assert.

(* -------------------------------------------------------------------- *)
(* ** The library of conditions                                          *)

Definition sc_toint sg ws k    := IOp1 (Oint_of_word sg ws) (IVar k).
Definition sc_not c            := IOp1 Onot c.
Definition sc_and c1 c2        := IOp2 Oand c1 c2.
Definition sc_or c1 c2         := IOp2 Oor c1 c2.
Definition sc_eqi c1 c2        := IOp2 (Oeq Op_int) c1 c2.
Definition sc_neqi c1 c2       := IOp2 (Oneq Op_int) c1 c2.
Definition sc_lei c1 c2        := IOp2 (Ole Cmp_int) c1 c2.
Definition sc_addi c1 c2       := IOp2 (Oadd Op_int) c1 c2.
Definition sc_muli c1 c2       := IOp2 (Omul Op_int) c1 c2.
Definition sc_lti c1 c2        := IOp2 (Olt Cmp_int) c1 c2.
Definition sc_divi sg c1 c2    := IOp2 (Odiv sg Op_int) c1 c2.
Definition sc_modi sg c1 c2    := IOp2 (Omod sg Op_int) c1 c2.

Definition sc_in_range lo hi c := sc_and (sc_lei (IConst lo) c) (sc_lei c (IConst hi)).

Definition sc_not_zero ws k    := sc_neqi (sc_toint Unsigned ws k) (IConst 0).

(* The condition that never holds. *)
Definition sc_false : safety_cond := IBool false.

(* The [k]-th argument, a word of size [ws], is zero. *)
Definition sc_is_zero ws k     := sc_eqi (sc_toint Unsigned ws k) (IConst 0).

(* The [k]-th argument, read as an unsigned word of size [ws], is below [z]. *)
Definition sc_ult ws k z       := sc_lti (sc_toint Unsigned ws k) (IConst z).

(* The [k]-th argument, read as an unsigned word of size [ws], is at least [z]. *)
Definition sc_uge ws z k       := sc_lei (IConst z) (sc_toint Unsigned ws k).

(* The sum of the arguments [k1] and [k2], read as unsigned words of size
   [ws], is at most [z]. *)
Definition sc_uadd_le ws k1 k2 z :=
  sc_lei (sc_addi (sc_toint Unsigned ws k1) (sc_toint Unsigned ws k2)) (IConst z).

(* The [k]-th argument, read as an unsigned word of size [ws] modulo 32, is
   between [i] and [j]. *)
Definition sc_in_range_mod32 ws i j k :=
  sc_in_range i j (sc_modi Unsigned (sc_toint Unsigned ws k) (IConst 32)).

(* The [size] cells of the [ka]-th argument, an array of [len] bytes, that
   start at [start] are initialised. *)
Definition sc_is_arr_init (len : Z) (ka : nat) (start : safety_cond) (size : Z) :
    safety_assert :=
  IOpN_safety (Ois_arr_init len) (IVar ka) start (IConst size).

(* Every cell of the [k]-th argument, an array of [len] words of size [ws],
   is initialised. *)
Definition sc_all_init ws len k :=
  sc_is_arr_init (arr_size ws len) k (IConst 0) (arr_size ws len).

(* The condition [c] is required only when the [k]-th argument, a boolean,
   is true. *)
Definition sc_guarded (k : nat) (c : safety_cond) : safety_cond := sc_or (sc_not (IVar k)) c.

(* A guarded condition: when the guard is false the condition is not
   required, when it is true it amounts to the guarded condition. *)
Lemma safety_cond_holds_guarded (vs0 vs2 : values) (b : bool) (c : safety_cond) (bb : bool) :
  safety_cond_below (size vs0) c ->
  sem_safety_cond vs0 c = ok (Vbool bb) ->
  safety_cond_holds (vs0 ++ Vbool b :: vs2) (sc_guarded (size vs0) c) = (~~ b) || bb.
Proof.
move=> hb hev; rewrite /safety_cond_holds /sc_guarded /sc_or /sc_not /=.
rewrite nth_cat ltnn subnn /=.
by rewrite (sem_safety_cond_cat (Vbool b :: vs2) hb) hev /=.
Qed.

(* A condition guarded by the boolean argument that follows the arguments it
   reads is well typed. *)
Lemma safety_cond_wt_guarded tin tin' c :
  safety_cond_wt tin c -> safety_cond_wt (tin ++ cbool :: tin') (sc_guarded (size tin) c).
Proof.
rewrite /safety_cond_wt /sc_guarded /sc_or /sc_not /=
  => /eqP /safety_cond_type_cat -> /=.
rewrite size_cat /= nth_cat ltnn subnn /=.
by have -> : (size tin < size tin + (size tin').+1)%nat by rewrite -addn1 leq_add2l.
Qed.

Lemma safety_cond_holds_guarded_wt (ts : seq ctype) (vs0 vs2 : values) (b : bool) (c : safety_cond) :
  List.Forall2 (fun t v => exists x : sem_t t, v = to_val x) ts vs0 ->
  safety_cond_wt ts c ->
  safety_cond_holds (vs0 ++ Vbool b :: vs2) (sc_guarded (size ts) c)
  = (~~ b) || safety_cond_holds vs0 c.
Proof.
move=> hall hwt.
have hsz : size ts = size vs0 by apply: Forall2_size hall.
have [x hx] := safety_cond_type_ok hall (eqP hwt).
have hbelow : safety_cond_below (size vs0) c.
+ by rewrite -hsz; apply: (safety_cond_type_below (eqP hwt)).
have -> : safety_cond_holds vs0 c = x by rewrite /safety_cond_holds hx.
by rewrite hsz; apply: (@safety_cond_holds_guarded vs0 vs2 b c x hbelow hx).
Qed.

(* The mask seen by the generic construction under a guard: everything is
   defined when the guard is false, and the original mask otherwise. *)
Lemma safety_cond_holds_guarded_map (ts : seq ctype) (vs0 : values) (init : seq safety_cond) (b : bool)
    (vs2 : values) (n : nat) :
  List.Forall2 (fun t v => exists x : sem_t t, v = to_val x) ts vs0 ->
  all (safety_cond_wt ts) init ->
  size init = n ->
  map (safety_cond_holds (rcons vs0 (Vbool b) ++ vs2)) (map (sc_guarded (size ts)) init)
  = (if b then map (safety_cond_holds vs0) init else nseq n true).
Proof.
move=> hall hwt <-; rewrite cat_rcons.
elim: init hwt => [ | c init ih] /=; first by case: b.
move=> /andP [hwc hwt].
rewrite (safety_cond_holds_guarded_wt vs2 b hall hwc) (ih hwt) => {ih}.
by case: b.
Qed.

(* The result of a [wint] operation fits in its type. *)
Definition sc_wi_range sg sz (c : safety_cond) : safety_cond :=
  signed (sc_in_range 0 (wmax_unsigned sz) c)
         (sc_in_range (wmin_signed sz) (wmax_signed sz) c) sg.

(* The divisor is not zero and, in the signed case, the division does not
   overflow. *)
Definition sc_divmod sg sz (k1 k2 : nat) : seq safety_assert :=
  ICond (sc_not_zero sz k2) ::
  signed [::]
    [:: ICond (sc_not (sc_and (sc_eqi (sc_toint sg sz k1) (IConst (wmin_signed sz)))
                              (sc_eqi (sc_toint sg sz k2) (IConst (-1))))) ] sg.

(* The x86 division of the double word made of the arguments 0 (high part)
   and 1 (low part) by the argument 2: the divisor is not zero and the
   quotient fits in a word of size [sz]. *)
Definition sc_x86_division (sz : wsize) (sg : signedness) : safety_cond :=
  match sg with
  | Signed =>
    let hi := sc_toint Signed sz 0 in
    let lo := sc_toint Unsigned sz 1 in
    let dd := sc_addi (sc_muli (IConst (wbase sz)) hi) lo in
    let dv := sc_toint Signed sz 2 in
    let q  := sc_divi Signed dd dv in
    let ov := sc_or (sc_lti q (IConst (wmin_signed sz)))
                    (sc_lti (IConst (wmax_signed sz)) q) in
    sc_and (sc_neqi dv (IConst 0)) (sc_not ov)
  | Unsigned =>
    let hi := sc_toint Unsigned sz 0 in
    let lo := sc_toint Unsigned sz 1 in
    let dd := sc_addi (sc_muli (IConst (wbase sz)) hi) lo in
    let dv := sc_toint Unsigned sz 2 in
    let q  := sc_divi Unsigned dd dv in
    let ov := sc_lti (IConst (wmax_unsigned sz)) q in
    sc_and (sc_neqi dv (IConst 0)) (sc_not ov)
  end.

(* -------------------------------------------------------------------- *)
(* ** The conditions of the array and memory accesses                    *)

(* The conditions checked in order, each with its own error: an array read
   raises [ErrAddrInvalid], [ErrOob] or [ErrAddrUndef] depending on which guard
   fails, so the single error of [check_safe] does not suffice for the
   accesses. *)
Definition check_safe_seq (vs : values) (scs : seq (safety_assert * error)) : exec unit :=
  foldM (fun ce _ => assert (safety_assert_holds vs ce.1) ce.2) tt scs.

(* The scaled index of an array access: [i * mk_scale aa ws], where [i] is the
   [k]-th argument. *)
Definition sc_arr_scaled (aa : arr_access) ws (k : nat) : safety_cond :=
  sc_muli (IVar k) (IConst (mk_scale aa ws)).

(* [is_aligned_if al (i * mk_scale aa ws) ws]: a scaled access is always
   aligned, and an unaligned access has nothing to check. *)
Definition sc_arr_aligned (al : aligned) (aa : arr_access) ws (k : nat) : safety_cond :=
  if (al == Unaligned) || (aa == AAscale) then IBool true
  else sc_eqi (sc_modi Unsigned (sc_arr_scaled aa ws k) (IConst (wsize_size ws))) (IConst 0).

(* The [size] bytes read or written at [i * mk_scale aa ws] are inside an array
   of length [len]. *)
Definition sc_arr_in_bound (len : Z) (aa : arr_access) ws (k : nat) (size : Z) : safety_cond :=
  sc_and (sc_lei (IConst 0) (sc_arr_scaled aa ws k))
         (sc_lei (sc_addi (sc_arr_scaled aa ws k) (IConst size)) (IConst len)).

(* They are moreover initialised, in the array argument [ka]. *)
Definition sc_arr_init (len : Z) (aa : arr_access) ws (ka k : nat) (size : Z) : safety_assert :=
  sc_is_arr_init len ka (sc_arr_scaled aa ws k) size.

(* The conditions of an access to the cells of an array, alignment and
   bounds; a write needs nothing else, a read also needs the cells
   initialised. *)
Definition sc_arr_access (len : Z) al aa ws : seq (safety_assert * error) :=
  [:: (ICond (sc_arr_aligned al aa ws 1), ErrAddrInvalid);
      (ICond (sc_arr_in_bound len aa ws 1 (wsize_size ws)), ErrOob) ].

(* The conditions of the four array accesses, on the arguments
   [:: Varr a; Vint i]. *)
Definition sc_set (len : Z) al aa ws := sc_arr_access len al aa ws.

Definition sc_get (len : Z) al aa ws : seq (safety_assert * error) :=
  sc_arr_access len al aa ws ++ [:: (sc_arr_init len aa ws 0 1 (wsize_size ws), ErrAddrUndef) ].

Definition sc_get_sub (len : Z) aa ws n : seq (safety_assert * error) :=
  [:: (ICond (sc_arr_in_bound len aa ws 1 (arr_size ws n)), ErrOob) ].

Definition sc_set_sub (len : Z) aa ws n : seq (safety_assert * error) :=
  [:: (ICond (sc_arr_in_bound len aa ws 1 (arr_size ws n)), ErrOob) ].

Section MEM_COND.

Context {pd : PointerData}.

(* The validity of a memory access depends on the memory, not only on the
   arguments: it is not a condition. Only the alignment of the pointer is a
   condition on the value of an argument. *)
Definition sc_mem_aligned (al : aligned) sz (k : nat) : safety_cond :=
  if al == Unaligned then IBool true
  else sc_eqi (sc_modi Unsigned (sc_toint Unsigned Uptr k) (IConst (wsize_size sz)))
              (IConst 0).

End MEM_COND.

(* -------------------------------------------------------------------- *)
(* ** What the conditions of the library compute                         *)

(* Only the lemmas that the descriptors need are here; the others are in
   [safety_cond_facts.v]. *)

Lemma safety_cond_holds_is_zero ws k (vs : values) (w : word ws) :
  nth undef_b vs k = Vword w -> safety_cond_holds vs (sc_is_zero ws k) = (w == 0%w).
Proof.
by move=> h;
  rewrite /safety_cond_holds /sc_is_zero /sc_eqi /sc_toint /= h /= truncate_word_u /=.
Qed.

(* The cells of an array of [len] words of size [ws] are all initialised
   exactly when each of the [len] words can be read. *)
Lemma all_init_getE ws len (t : WArray.array (arr_size ws len)) :
  WArray.all_init t 0 (arr_size ws len)
  = all (fun i => is_ok (WArray.get Unaligned AAscale ws t i)) (ziota 0 len).
Proof.
rewrite /WArray.all_init.
have hws := wsize_size_pos ws.
apply/idP/idP => [/allP h | /allP h]; apply/allP.
+ move=> i; rewrite in_ziota !zify => hi.
  rewrite WArray.is_ok_get; apply/allP => k; rewrite in_ziota !zify => hk.
  split; first by rewrite arr_sizeE; Lia.nia.
  by apply: h; rewrite in_ziota !zify arr_sizeE; Lia.nia.
move=> j; rewrite in_ziota !zify => hj; rewrite arr_sizeE in hj.
have hq : (0 <= j / wsize_size ws < len)%Z.
+ by split; [apply: Z.div_pos | apply: Z.div_lt_upper_bound]; Lia.lia.
have hin : ((j / wsize_size ws)%Z \in ziota 0 len).
+ by rewrite in_ziota !zify; Lia.lia.
have hr := Z.mod_pos_bound j _ hws.
have hin2 : ((j mod wsize_size ws)%Z \in ziota 0 (wsize_size ws)).
+ by rewrite in_ziota !zify; Lia.lia.
move: (h _ hin); rewrite WArray.is_ok_get => /allP /(_ _ hin2) /andP [] _.
by rewrite Z.mul_comm -Z_div_mod_eq_full.
Qed.

Lemma safety_assert_holds_all_init ws len k (vs : values) (t : WArray.array (arr_size ws len)) :
  nth undef_b vs k = Varr t ->
  safety_assert_holds vs (sc_all_init ws len k)
  = all (fun i => is_ok (WArray.get Unaligned AAscale ws t i)) (ziota 0 len).
Proof.
move=> h.
rewrite /safety_assert_holds /sc_all_init /sc_is_arr_init /= h /=
        /sem_opN_safety_total /= arr_sizeE wsize8 Z.mul_1_l to_arrK.
exact: all_init_getE.
Qed.

(* -------------------------------------------------------------------- *)
(* ** The types of the conditions of the library                         *)

Lemma safety_cond_type_op1E tin o c :
  safety_cond_type tin (IOp1 o c) =
  if safety_cond_type tin c is Some t1 then
    if subctype (eval_atype (type_of_op1 o).1) t1 then Some (eval_atype (type_of_op1 o).2)
    else None
  else None.
Proof. by []. Qed.

Lemma safety_cond_type_op2E tin o c1 c2 :
  safety_cond_type tin (IOp2 o c1 c2) =
  if safety_cond_type tin c1 is Some t1 then
    if safety_cond_type tin c2 is Some t2 then
      if subctype (eval_atype (type_of_op2 o).1.1) t1
         && subctype (eval_atype (type_of_op2 o).1.2) t2
      then Some (eval_atype (type_of_op2 o).2) else None
    else None
  else None.
Proof. by []. Qed.

Lemma safety_cond_type_toint tin sg ws k :
  ssrnat.leq (S k) (size tin) -> nth cbool tin k = cword ws ->
  safety_cond_type tin (sc_toint sg ws k) = Some cint.
Proof. by move=> h1 h2; rewrite /sc_toint safety_cond_type_op1E /= h1 h2 /= cmp_le_refl. Qed.

(* -------------------------------------------------------------------- *)
(* ** Well-typedness of the conditions of the library                   *)

(* Only the lemmas that a descriptor needs for its [id_wf] field are here. *)

Lemma safety_cond_wt_not_zero tin ws k :
  ssrnat.leq (S k) (size tin) -> nth cbool tin k = cword ws ->
  safety_cond_wt tin (sc_not_zero ws k).
Proof.
by move=> h1 h2;
  rewrite /safety_cond_wt /sc_not_zero /sc_neqi safety_cond_type_op2E
    (safety_cond_type_toint Unsigned h1 h2) /=.
Qed.

Lemma safety_cond_wt_is_zero tin ws k :
  ssrnat.leq (S k) (size tin) -> nth cbool tin k = cword ws ->
  safety_cond_wt tin (sc_is_zero ws k).
Proof.
by move=> h1 h2;
  rewrite /safety_cond_wt /sc_is_zero /sc_eqi safety_cond_type_op2E
    (safety_cond_type_toint Unsigned h1 h2) /=.
Qed.

Lemma safety_assert_wt_all_init tin ws len k :
  ssrnat.leq (S k) (size tin) -> nth cbool tin k = carr (arr_size ws len) ->
  safety_assert_wt tin (sc_all_init ws len k).
Proof.
move=> h1 h2; rewrite /safety_assert_wt /sc_all_init /sc_is_arr_init /= h1 h2.
have -> : arr_size U8 (arr_size ws len) = arr_size ws len.
+ by rewrite arr_sizeE wsize8 Z.mul_1_l.
by rewrite /= !eqxx.
Qed.

Lemma safety_cond_wt_x86_division tin sz sg :
  ssrnat.leq 3 (size tin) ->
  nth cbool tin 0 = cword sz -> nth cbool tin 1 = cword sz -> nth cbool tin 2 = cword sz ->
  safety_cond_wt tin (sc_x86_division sz sg).
Proof.
move=> hs h0 h1 h2.
have l0 : ssrnat.leq 1 (size tin) by apply: ssrnat.leq_trans hs.
have l1 : ssrnat.leq 2 (size tin) by apply: ssrnat.leq_trans hs.
by rewrite /safety_cond_wt /sc_x86_division; case: sg => /=;
  rewrite l0 l1 hs h0 h1 h2 /= !cmp_le_refl.
Qed.
