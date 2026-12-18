(* * Syntax and semantics of the Jasmin source language *)

(* ** Imports and settings *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssralg.
From mathcomp Require Import word_ssrZ.
Require Import xseq.
Require Export warray_ word sem_type.
Import Utf8.

Set SsrOldRewriteGoalsOrder.  (* change Set to Unset when porting the file, then remove the line when requiring MathComp >= 2.6 *)

(* ----------------------------------------------------------- *)

Definition is_undef_t (t: ctype) := [|| t == cbool, t == cint | t == cword U8].

Lemma is_undef_tE t : is_undef_t t -> [\/ t = cbool, t = cint | t = cword U8].
Proof. by case/or3P => /eqP; firstorder. Qed.

Lemma is_undef_t_cword s : is_undef_t (cword s) -> s = U8.
Proof. by case: s. Qed.

Lemma is_undef_t_not_carr t : is_undef_t t -> is_not_carr t.
Proof. by case: t. Qed.

Definition undef_t t := if is_cword t then cword U8 else t.
Arguments undef_t _ : clear implicits.

Lemma is_undef_t_undef_t t : is_not_carr t -> is_undef_t (undef_t t).
Proof. by case: t. Qed.

Lemma subctype_undef_tP t1 t2 :
  subctype (undef_t t1) t2 <-> undef_t t1 = undef_t t2.
Proof. by case: t1 => [ | | len1 | ws1]; case: t2 => [ | | len2 | ws2] //=; split => /eqP. Qed.

Lemma undef_tK t : undef_t (undef_t t) = undef_t t.
Proof. by case: t. Qed.

Lemma undef_t_subctype ty : subctype (undef_t ty) ty.
Proof. by rewrite subctype_undef_tP. Qed.
#[global] Hint Resolve undef_t_subctype : core.

Lemma compat_ctype_undef_t b t1 t2 : compat_ctype b t1 t2 -> undef_t t1 = undef_t t2.
Proof. by move=> /compat_ctype_subctype h; rewrite -subctype_undef_tP (subctype_trans _ h). Qed.

(* ** Values
  * -------------------------------------------------------------------- *)

Variant value : Type :=
  | Vbool  :> bool -> value
  | Vint   :> Z    -> value
  | Varr   : forall len, WArray.array len -> value
  | Vword  : forall s, word s -> value
  | Vundef : forall (t:ctype), is_undef_t t -> value.
Arguments Vundef _ _ : clear implicits.

Definition is_Varr (v : value) : option { len & WArray.array len } :=
  if v is Varr len a then Some (existT _ len a) else None.

Lemma Varr_inj n n' t t' (e: @Varr n t = @Varr n' t') :
  exists en: n = n', eq_rect n (λ s, WArray.array s) t n' en = t'.
Proof.
  case: e => ?; subst n'; exists erefl.
  exact: (Eqdep_dec.inj_pair2_eq_dec _ Z.eq_dec).
Qed.

Corollary Varr_inj1 n t t' : @Varr n t = @Varr n t' -> t = t'.
Proof.
  by move=> /Varr_inj [en ]; rewrite (Eqdep_dec.UIP_dec Z.eq_dec en erefl).
Qed.

Lemma Vword_inj sz sz' w w' (e: @Vword sz w = @Vword sz' w') :
  exists e : sz = sz', eq_rect sz (λ s, (word s)) w sz' e = w'.
Proof. by case: e => ?; subst sz' => [[<-]]; exists erefl. Qed.

Lemma ok_word_inj E sz sz' w w' :
  ok (@Vword sz w) = Ok E (@Vword sz' w') →
  ∃ e : sz = sz', eq_rect sz word w sz' e = w'.
Proof. by move => h; have /Vword_inj := ok_inj h. Qed.

Notation undef_b := (Vundef cbool erefl).
Notation undef_i := (Vundef cint erefl).
Notation undef_w := (Vundef (cword U8) erefl).

Definition undef_v t (h: is_not_carr t) :=
  Vundef (undef_t t) (is_undef_t_undef_t h).
Arguments undef_v _ _ : clear implicits.

Definition undef_addr t :=
  match t with
  | carr n => Varr (WArray.empty n)
  | t0 => undef_v t0 erefl
  end.

(* The default value of a type: what an uninitialised variable reads as in
   the [total] mode. *)
Definition dfl_val (t : ctype) : value :=
  match t with
  | cbool => Vbool false
  | cint => Vint 0
  | cword ws => Vword (0%w : word ws)
  | carr n => Varr (WArray.empty n)
  end.

Definition values := seq value.

Definition is_defined v := if v is Vundef _ _ then false else true.

Definition arr_is_fully_defined (n : Z) (a : WArray.array n) : bool :=
  all (WArray.is_init a) (ziota 0 n).

Definition is_fully_defined (v : value) : bool :=
  if is_Varr v is Some (existT _ a) then arr_is_fully_defined a
  else is_defined v.

Lemma undef_x_vundef t h : Vundef t h =
  match t with
  | cbool => undef_b
  | cint => undef_i
  | cword ws => undef_w
  | _ => Vundef t h
  end.
Proof.
  by case: t h => [||//|_ /[dup] /is_undef_t_cword ->] ?;
    f_equal; exact: Eqdep_dec.UIP_refl_bool.
Qed.

Lemma Vundef_eq t1 t2 i1 i2 :
  t1 = t2 ->
  Vundef t1 i1 = Vundef t2 i2.
Proof. by move=> ?; subst t2; rewrite (Eqdep_dec.UIP_dec Bool.bool_dec i1 i2). Qed.

Lemma is_undef_undef_t t :
  is_undef_t t ->
  undef_t t = t.
Proof. by move=> /or3P [] /eqP ->. Qed.

Lemma undef_addr_eq t1 t2 (i : is_undef_t t2) :
  undef_t t1 = t2 ->
  undef_addr t1 = Vundef t2 i.
Proof. by move=> ?; subst t2; case: t1 i => //= *; apply Vundef_eq. Qed.

(* ** Type of values
  * -------------------------------------------------------------------- *)

Definition type_of_val v :=
  match v with
  | Vbool _ => cbool
  | Vint  _ => cint
  | Varr n _ => carr n
  | Vword s _ => cword s
  | Vundef t _ => t
  end.

Lemma type_of_valI v t :
  type_of_val v = t ->
  match t with
  | cbool => v = undef_b \/ exists b: bool, v = b
  | cint => v = undef_i \/ exists i: Z, v = i
  | carr len => exists a, v = @Varr len a
  | cword ws => v = undef_w \/ exists w, v = @Vword ws w
  end.
Proof.
  by move=> <-; case: v; last case; move=> > //=; eauto; rewrite undef_x_vundef; eauto.
Qed.

(* A defined value has the shape of its type. *)
Lemma is_definedI v ty :
  is_defined v ->
  type_of_val v = ty ->
  match ty with
  | cbool => exists b, v = Vbool b
  | cint => exists i, v = Vint i
  | carr len => exists a : WArray.array len, v = Varr a
  | cword ws => exists w : word ws, v = Vword w
  end.
Proof. by case: v => [b|i|len a|ws w|//] _ <- /=; eexists; reflexivity. Qed.

Definition check_ty_val (ty:ctype) (v:value) :=
  subctype ty (type_of_val v).

Definition is_word v := is_cword (type_of_val v).

Lemma is_wordI v : is_word v → subctype (cword U8) (type_of_val v).
Proof. by case: v => // [> | [] > //] _; exact: wsize_le_U8. Qed.

Class enforce_defined_variables := wdb: bool.
Definition do_enforce_defined_variables : enforce_defined_variables := true.

Definition DB {wdb: enforce_defined_variables} v :=
  ~~wdb || (is_defined v || (type_of_val v == cbool)).

(* ** Test for extension of values
  * -------------------------------------------------------------------- *)

Definition value_uincl (v1 v2:value) :=
  match v1, v2 with
  | Vbool b1, Vbool b2 => b1 = b2
  | Vint n1, Vint n2   => n1 = n2
  | Varr n1 t1, Varr n2 t2 => WArray.uincl t1 t2
  | Vword sz1 w1, Vword sz2 w2 => word_uincl w1 w2
  | Vundef t _, _ => subctype t (type_of_val v2)
  | _, _ => False
  end.

Definition values_uincl := List.Forall2 value_uincl.

Lemma value_uinclE v1 v2 :
  value_uincl v1 v2 →
  match v1 with
  | Varr n1 t1 => exists2 t2, v2 = @Varr n1 t2 & WArray.uincl t1 t2
  | Vword sz1 w1 => exists sz2 w2, v2 = @Vword sz2 w2 /\ word_uincl w1 w2
  | Vundef t _ => subctype t (type_of_val v2)
  | _ => v2 = v1
  end.
Proof.
  case: v1 => >; case: v2 => > //= h; subst; eauto.
  have ?:= WArray.uincl_len h; subst; eauto.
Qed.

Lemma value_uincl_refl v: value_uincl v v.
Proof. by case: v => //=. Qed.
#[global]Hint Resolve value_uincl_refl : core.

Lemma value_uincl_subctype v1 v2 :
  value_uincl v1 v2 ->
  subctype (type_of_val v1) (type_of_val v2).
Proof.
  case: v1 => [||||t h] > /value_uinclE; try by move=> ->.
  + by case=> ?->.
  by move=> [? [? [-> ]]] /= /andP [].
Qed.

Lemma value_uincl_trans v2 v1 v3 :
  value_uincl v1 v2 -> value_uincl v2 v3 -> value_uincl v1 v3.
Proof.
  case: v1 => > /value_uinclE; try by move=> -> /value_uinclE ->.
  + by move=> [? -> /WArray.uincl_trans h] /value_uinclE [? -> /h].
  + by move=> [? [? [-> /word_uincl_trans h]]] /value_uinclE [? [? [-> /h]]].
  by move=> h /value_uincl_subctype; apply: subctype_trans.
Qed.

Lemma values_uincl_refl {va} : values_uincl va va.
Proof. apply (List_Forall2_refl va value_uincl_refl). Qed.
#[global]Hint Resolve values_uincl_refl : core.

Lemma values_uincl_trans {va vb vc} :
  values_uincl va vb → values_uincl vb vc → values_uincl va vc.
Proof. apply (Forall2_trans (la := va) (lb := vb) (lc := vc) value_uincl_trans). Qed.

Lemma check_ty_val_uincl v1 x v2 :
  check_ty_val x v1 → value_uincl v1 v2 → check_ty_val x v2.
Proof.
  rewrite /check_ty_val => h /value_uincl_subctype.
  by apply: subctype_trans.
Qed.

Lemma type_of_undef t : type_of_val (undef_addr t) = undef_t t.
Proof. by case: t. Qed.

Lemma is_defined_undef_addr ty :
  is_defined (undef_addr ty) -> exists len, ty = carr len.
Proof. case: ty => //=; eauto. Qed.

Lemma subctype_value_uincl_undef t v :
  subctype (undef_t t) (type_of_val v) ->
  value_uincl (undef_addr t) v.
Proof. by case: t => //= p /eqP /(@sym_eq ctype) /type_of_valI [a ->]; apply WArray.uincl_empty. Qed.

Lemma value_uincl_undef t v :
  undef_t t = undef_t (type_of_val v) ->
  value_uincl (undef_addr t) v.
Proof. move=> /subctype_undef_tP; apply subctype_value_uincl_undef. Qed.

Lemma value_uincl_undef_t t1 t2 :
  undef_t t1 = undef_t t2 ->
  value_uincl (undef_addr t1) (undef_addr t2).
Proof. by move=> h; apply value_uincl_undef; rewrite type_of_undef h undef_tK. Qed.

Lemma Array_set_uincl n1 n2
   (a1 a1': WArray.array n1) (a2 : WArray.array n2) wz al aa i (v:word wz):
  value_uincl (Varr a1) (Varr a2) ->
  WArray.set a1 al aa i v = ok a1' ->
  exists2 a2', WArray.set a2 al aa i v = ok a2' &
    value_uincl (Varr a1) (Varr a2).
Proof. move=> /= hu hs; have [?[]]:= WArray.uincl_set hu hs; eauto. Qed.

(* ** Conversions between values and sem_t
  * -------------------------------------------------------------------- *)

Definition to_bool v :=
  match v with
  | Vbool b => ok b
  | Vundef cbool _ => undef_error
  | _ => type_error
  end.

Lemma to_boolI x b : to_bool x = ok b → x = b.
Proof. by case: x => //= => [? [->] | []]. Qed.

Lemma to_bool_undef v : to_bool v = undef_error -> v = undef_b.
Proof. by case: v => //= - [] // e; rewrite (Eqdep_dec.UIP_refl_bool _ e). Qed.

Definition to_int v :=
  match v with
  | Vint i => ok i
  | Vundef cint _ => undef_error
  | _ => type_error
  end.

Lemma to_intI v n: to_int v = ok n → v = n.
Proof. by case: v => //= [? [<-] | [] ]. Qed.

Lemma to_int_undef v : to_int v = undef_error -> v = undef_i.
Proof. by case: v => //= -[] // e; rewrite (Eqdep_dec.UIP_refl_bool _ e). Qed.

Definition to_arr len (v: value) : exec (sem_t (carr len)) :=
  match v with
  | Varr len' t => if len' =P len is ReflectT h then ok (ecast n (WArray.array n) h t) else type_error
  | _ => type_error
  end.

Lemma to_arrK len (a: WArray.array len) : to_arr len (Varr a) = ok a.
Proof. by rewrite /=; case: eqP => // h; rewrite (Eqdep_dec.UIP_dec Z.eq_dec h erefl). Qed.

Lemma to_arrI n v t : to_arr n v = ok t -> v = Varr t.
Proof. by case: v => //= n' t'; case: eqP => // ? /ok_inj; subst => ->. Qed.

Lemma to_arr_undef p v : to_arr p v <> undef_error.
Proof. by case: v => //= ??; case: eqP. Qed.

Global Opaque to_arr.

Lemma to_arr_empty (len len': Z) (a: WArray.array len):
  to_arr len (Varr (WArray.empty len')) = ok a →
  a = WArray.empty len.
Proof. by case/to_arrI/Varr_inj => ??; subst. Qed.

Definition to_word s v : exec (word s) :=
  match v with
  | Vword s' w => truncate_word s w
  | Vundef (cword s') _ => undef_error
  | _ => type_error
  end.

Notation to_pointer := (to_word Uptr).

Lemma to_wordI sz v w : to_word sz v = ok w ->
  exists sz' (w': word sz'), v = Vword w' /\ truncate_word sz w' = ok w.
Proof. by case: v => //=; eauto; case => //. Qed.

Lemma to_wordI' sz v w : to_word sz v = ok w -> exists sz' (w': word sz'),
  [/\ (sz <= sz')%CMP, v = Vword w' & w = zero_extend sz w'].
Proof.
  move=> /to_wordI[sz' [w' [? /truncate_wordP[??]]]]; eexists _, _.
  by constructor; eauto.
Qed.

Lemma to_word_undef s v :
  to_word s v = undef_error -> v = undef_w.
Proof.
  by case: v => //= [> /truncate_word_errP |] [] // ??; rewrite undef_x_vundef.
Qed.

(* ----------------------------------------------------------------------- *)

Definition of_val t : value -> exec (sem_t t) :=
  match t return value -> exec (sem_t t) with
  | cbool => to_bool
  | cint => to_int
  | carr n => to_arr n
  | cword s => to_word s
  end.

Lemma of_val_typeE t v v' : of_val t v = ok v' ->
  match t, v' with
  | carr len, vt => v = Varr vt
  | cword ws, vt => exists ws' (w: word ws'),
    v = Vword w /\ truncate_word ws w = ok vt
  | cbool, vt => v = vt
  | cint, vt => v = vt
  end.
Proof.
  case: t v' => /= >.
  + exact: to_boolI.
  + exact: to_intI.
  + exact: to_arrI.
  exact: to_wordI.
Qed.

Lemma of_valE t v v' : of_val t v = ok v' ->
  match v with
  | Vbool b => exists h: t = cbool, eq_rect _ _ v' _ h = b
  | Vint i => exists h: t = cint, eq_rect _ _ v' _ h = i
  | Varr len a => exists (h: t = carr len), eq_rect _ _ v' _ h = a
  | Vword ws w => exists ws' (h: t = cword ws') w',
    truncate_word ws' w = ok w' /\ eq_rect _ _ v' _ h = w'
  | Vundef t h => False
  end.
Proof.
  by case: t v' => > /of_val_typeE; try (simpl=> ->; exists erefl; eauto);
    simpl=> > [? [? [-> ]]]; eexists; exists erefl; eauto.
Qed.

Lemma of_val_subctype t v sv : of_val t v = ok sv -> subctype t (type_of_val v).
Proof.
  case: t sv => > /of_val_typeE; try by move=> ->.
  by case=> ? [? [-> /truncate_wordP[]]].
Qed.

Lemma of_value_uincl ty v v' vt :
  value_uincl v v' -> of_val ty v = ok vt ->
  match v' with
  | Varr len a => exists (h: ty = carr len), WArray.uincl (eq_rect _ _ vt _ h) a
  | _ => of_val ty v' = ok vt
  end.
Proof.
  case: v => > /value_uinclE + /of_valE //;
   try (by move=> -> [? ]; subst=> /= ->).
  + by move=> [t2 ->] h [?]; subst => /= ->; exists erefl.
  move=> [sz2 [w2 [-> h]]] [ws' [? [w' []]]]; subst => /= h1 ->.
  exact: word_uincl_truncate h1.
Qed.

(* can be use to shorten proofs drastically, see psem/vuincl_sem_sop1 *)
Lemma of_value_uincl_te ty v v' vt :
  value_uincl v v' -> of_val ty v = ok vt ->
  match ty as ty return sem_t ty -> Prop with
  | carr n => fun vt =>
    exists2 vt', of_val (carr n) v' = ok vt' & WArray.uincl vt vt'
  | _ => fun _ => of_val ty v' = ok vt
  end vt.
Proof.
  case: v => [ b | z | len a | sz w | t ht ] /value_uinclE + /of_valE //; try (by move=> -> [? ]; subst=> /= ->).
  + by case => a' -> h [?] ?; subst; exists a'; first exact: to_arrK.
  move: vt => + [? [? [-> +]]] [? [? [? []]]]; subst=> /= _ ++ ->.
  exact: word_uincl_truncate.
Qed.

(* ----------------------------------------------------------------------- *)

Definition to_val t : sem_t t -> value :=
  match t return sem_t t -> value with
  | cbool => Vbool
  | cint => Vint
  | carr n  => @Varr n
  | cword s => @Vword s
  end.

Lemma to_val_inj t (v1 v2: sem_t t) : to_val v1 = to_val v2 -> v1 = v2.
Proof. by case: t v1 v2 => /= > => [[]|[]| /Varr_inj1 |[]]. Qed.

Lemma of_val_to_val t (v : sem_t t) : of_val t (to_val v) = ok v.
Proof.
  case: t v => //.
  + move => len a; exact: to_arrK.
  by move=> ws w; rewrite /= truncate_word_u.
Qed.

Lemma to_valI t (x: sem_t t) v : to_val x = v ->
  match v with
  | Vbool b => exists h: t = cbool, eq_rect _ _ x _ h = b
  | Vint i => exists h: t = cint, eq_rect _ _ x _ h = i
  | Varr len a => exists h: t = carr len, eq_rect _ _ x _ h = a
  | Vword ws w => exists h: t = cword ws, eq_rect _ _ x _ h = w
  | Vundef _ _ => False
  end.
Proof. by case: t x => /= > <-; exists erefl. Qed.

Lemma type_of_to_val t (s: sem_t t) : type_of_val (to_val s) = t.
Proof. by case: t s. Qed.

Definition oto_val t : sem_ot t -> value :=
  match t return sem_ot t -> value with
  | cbool => fun ob => if ob is Some b then Vbool b else undef_b
  | x => @to_val x
  end.

Lemma type_of_oto_val t (s: sem_ot t) : type_of_val (oto_val s) = t.
Proof. by case: t s => //= -[]. Qed.

Lemma oto_val_sem_prod_id t (w : sem_t t) : oto_val (sem_prod_id w) = to_val w.
Proof. by case: t w. Qed.

Definition val_uincl (t1 t2:ctype) (v1:sem_t t1) (v2:sem_t t2) :=
  value_uincl (to_val v1) (to_val v2).

Lemma val_uincl_alt t1 t2 : @val_uincl t1 t2 =
  match t1, t2 return sem_t t1 -> sem_t t2 -> Prop with
  | carr _, carr _ => WArray.uincl
  | cword s1, cword s2 => @word_uincl s1 s2
  | t1', t2' => if boolP (t1' == t2') is AltTrue h
    then eq_rect _ (fun x => sem_t t1' -> sem_t x -> Prop) eq _ (eqP h)
    else fun _ _ => False
  end.
Proof.
  have ctype_eq_dec := Bool.reflect_dec _ _ (ctype_eqb_OK _ _).
  by case: t1; case: t2 => >; rewrite /val_uincl //=;
    case: {-}_/ boolP => // h >;
    rewrite (Eqdep_dec.UIP_dec ctype_eq_dec (eqP h)).
Qed.

Lemma val_uinclEl t1 t2 v1 v2 :
  val_uincl v1 v2 ->
  match t1 return sem_t t1 -> sem_t t2 -> Prop with
  | carr len => fun v1 v2 => exists (h: t2 = carr len),
    WArray.uincl v1 (eq_rect _ _ v2 _ h)
  | cword ws => fun v1 v2 => exists ws' (h: t2 = cword ws'),
    word_uincl v1 (eq_rect _ _ v2 _ h)
  | t => fun v1 v2 => exists h: t2 = t, v1 = eq_rect _ _ v2 _ h
  end v1 v2.
Proof.
  case: t1 v1 => /=; case: t2 v2 => //=; try (exists erefl; done);
   rewrite /val_uincl /=.
  + by move=> > /[dup] /WArray.uincl_len ? ?; subst; exists erefl.
  by eexists; exists erefl.
Qed.

Lemma val_uinclE t1 t2 v1 v2 :
  val_uincl v1 v2 ->
  match t2 return sem_t t1 -> sem_t t2 -> Prop with
  | carr len => fun v1 v2 => exists (h: t1 = carr len),
    WArray.uincl (eq_rect _ _ v1 _ h) v2
  | cword ws => fun v1 v2 => exists ws' (h: t1 = cword ws'),
    word_uincl (eq_rect _ _ v1 _ h) v2
  | t => fun v1 v2 => exists h: t1 = t, v2 = eq_rect _ _ v1 _ h
  end v1 v2.
Proof.
  case: t1 v1 => /=; case: t2 v2 => //=; try (exists erefl; done);
    rewrite /val_uincl /=.
  + by move=> > /[dup] /WArray.uincl_len ? ?; subst; exists erefl.
  by eexists; exists erefl.
Qed.

Lemma val_uincl_refl t v: @val_uincl t t v v.
Proof. by rewrite /val_uincl. Qed.
#[global]
Hint Resolve val_uincl_refl : core.

Lemma val_uincl_of_val ty v v' vt :
  value_uincl v v' -> of_val ty v = ok vt ->
  exists2 vt', of_val ty v' = ok vt' & val_uincl vt vt'.
Proof.
  case: v => > /value_uinclE + /of_valE //;
    try (by move=> -> [? ]; subst => /= ->; eauto).
  + by case => ??? [] ??; subst; rewrite /of_val to_arrK; eauto.
  move: vt => + [? [? [-> +]]] [s [x [? []]]]; subst=> /= _ ++ ->.
  move=> /word_uincl_truncate h/h{h} ->; eauto.
Qed.

Lemma value_uincl_is_defined v1 v2 :
  value_uincl v1 v2 -> is_defined v1 -> is_defined v2.
Proof.
case: v1 => [b | z| len t| ws w | t i] /value_uinclE //; try by move=> ->.
+ by move=> [? ->].
by move=> [? [? [-> _]]].
Qed.

Lemma array_uincl_init n1 n2 (a1 : WArray.array n1) (a2 : WArray.array n2) :
  WArray.uincl a1 a2 ->
  arr_is_fully_defined a1 ->
  arr_is_fully_defined a2.
Proof.
move=> [? h]; subst n2; apply: subpred_in_all => i hi h1.
have /is_okP [w /h hw] : is_ok (read a1 Aligned i U8).
+ by rewrite WArray.is_ok_read8 h1 andbT /WArray.in_bound -in_ziota.
have : is_ok (read a2 Aligned i U8) by rewrite hw.
by rewrite WArray.is_ok_read8 => /andP[].
Qed.

Lemma value_uincl_fully_defined v1 v2 :
  value_uincl v1 v2 ->
  is_fully_defined v1 ->
  is_fully_defined v2.
Proof.
case: v1 => [b | z | len t | ws w | t i] /value_uinclE //; try by move=> ->.
- move=> [? ->]; exact: array_uincl_init.
move=> [? [? [-> ?]]]; exact: value_uincl_is_defined.
Qed.

Lemma value_uincl_defined wdb v1 v2 :
  value_uincl v1 v2 -> wdb || is_defined v1 -> wdb || is_defined v2.
Proof. case: wdb => //; exact: value_uincl_is_defined. Qed.

Lemma value_uincl_DB {wdb: enforce_defined_variables} v1 v2 :
  value_uincl v1 v2 -> DB v1 -> DB v2.
Proof.
  case: wdb => //.
  case: v1 => [b | z| len t| ws w | t i] /value_uinclE; try by move=> ->.
  + by move=> [? ->]. + by move=> [? [? [-> _]]].
  by rewrite /DB => /= + /eqP ?; subst t => /eqP <-; rewrite eqxx orbT.
Qed.

(* ** Values implicit downcast (upcast is explicit because of signedness)
  * -------------------------------------------------------------------- *)

Definition truncate_val (ty: ctype) (v: value) : exec value :=
  of_val ty v >>= λ x, ok (to_val x).

Lemma truncate_val_typeE ty v vt :
  truncate_val ty v = ok vt ->
  match ty with
  | cbool => exists2 b: bool, v = b & vt = b
  | cint => exists2 i: Z, v = i & vt = i
  | carr len => exists2 a : WArray.array len, v = Varr a & vt = Varr a
  | cword ws => exists w ws' (w': word ws'),
    [/\ truncate_word ws w' = ok w, v = Vword w' & vt = Vword w]
  end.
Proof.
  rewrite /truncate_val; t_xrbindP; case: v => > /of_valE; case=> ?;
    try (by subst=> /= -> <-; eauto); case=> ? [? []]; subst=> /= hv -> <-.
  by eexists; eexists; eexists; constructor; auto.
Qed.

Lemma truncate_valE ty v vt :
  truncate_val ty v = ok vt ->
  match v with
  | Vbool b => ty = cbool /\ vt = b
  | Vint i => ty = cint /\ vt = i
  | Varr len a => ty = carr len /\ vt = Varr a
  | Vword ws w => exists ws' w',
    [/\ ty = cword ws', truncate_word ws' w = ok w' & vt = Vword w']
  | Vundef _ _ => False
  end.
Proof.
  case: ty => > /truncate_val_typeE
    => [ [] | [] | [] | [? [? [? []]]] ] ? -> -> //.
  by eexists; eexists; split; auto.
Qed.

Lemma truncate_valI ty v vt :
  truncate_val ty v = ok vt ->
  match vt with
  | Vbool b => ty = cbool /\ v = b
  | Vint i => ty = cint /\ v = i
  | Varr len a => ty = carr len /\ v = Varr a
  | Vword ws w => exists ws' (w': word ws'),
    [/\ ty = cword ws, truncate_word ws w' = ok w & v = Vword w']
  | Vundef _ _ => False
  end.
Proof.
  by case: ty => > /truncate_val_typeE
    => [ [] | [] | [] | [? [? [? []]]] ] ? -> -> //;
    eexists; eexists; split; auto.
Qed.

Lemma truncate_val_subctype ty v v' :
  truncate_val ty v = ok v' →
  subctype ty (type_of_val v).
Proof.
  by case: v => > /truncate_valE
   => [ [] | [] | [] | [?[?[+/truncate_wordP[??]]]]|//] => ->.
Qed.

Lemma truncate_val_has_type ty v v' :
  truncate_val ty v = ok v' →
  type_of_val v' = ty.
Proof.
  by case: v' => > /truncate_valI
    => [[]|[]|[]|[?[?[+/truncate_wordP[??]]]]|//]
    => ->.
Qed.

Lemma mapM2_truncate_val_has_type tys vs vs' :
  mapM2 ErrType truncate_val tys vs = ok vs' -> List.map type_of_val vs' = tys.
Proof.
  elim: tys vs vs' => [|ty tys ih] [|v vs] vs' //=; first by move=> [<-].
  by t_xrbindP => v' /truncate_val_has_type <- vs'' /ih <- <-.
Qed.

Lemma truncate_val_subctype_eq ty v v' :
  truncate_val ty v = ok v' ->
  subctype (type_of_val v) ty ->
  v = v'.
Proof.
  move=> /truncate_valE; case: v => [b | z | len a | ws w | //]; try by move=> [_ ->].
  move=> [ws' [w' [-> /truncate_wordP [h ->]->]]] /= /(cmp_le_antisym h) ?; subst ws'.
  by rewrite zero_extend_u.
Qed.

Lemma truncate_val_idem (t : ctype) (v v' : value) :
  truncate_val t v = ok v' -> truncate_val t v' = ok v'.
Proof.
  move=> /truncate_valI; case: v' => [b[]|z[]|len a[]|ws w[?[?[]]]| ] //= -> //=.
  + by move=> _; rewrite /truncate_val /of_val to_arrK.
  by move=> _ _; rewrite /truncate_val /= truncate_word_u.
Qed.

Lemma subctype_truncate_val_idem ty1 ty2 v v1 v2 :
  subctype ty2 ty1 ->
  truncate_val ty1 v = ok v1 ->
  truncate_val ty2 v1 = ok v2 ->
  truncate_val ty2 v = ok v2.
Proof.
  move=> /subctypeE hsub /truncate_valE htr.
  case: v htr hsub => //.
  + by move=> b [-> ->] _.
  + by move=> z [-> ->] _.
  + by move=> len a [-> ->] _.
  move=> ws w [ws1 [w1 [-> /truncate_wordP [hcmp1 ->] ->]]] [ws2 [-> hcmp2]].
  rewrite /truncate_val /= truncate_word_le //= => -[<-].
  rewrite truncate_word_le /=; last by apply (cmp_le_trans hcmp2 hcmp1).
  by rewrite zero_extend_idem.
Qed.

Lemma subctype_truncate_val ty1 ty2 v v1 :
  subctype ty2 ty1 ->
  truncate_val ty1 v = ok v1 ->
  exists v2, truncate_val ty2 v1 = ok v2.
Proof.
  move=> /subctypeE hsub /truncate_valI htr.
  case: v1 htr hsub => //.
  + by move=> b [-> _] ->; eexists; reflexivity.
  + by move=> z [-> _] ->; eexists; reflexivity.
  + move=> len a [-> _] ->.
    by rewrite /truncate_val /of_val to_arrK; eexists; reflexivity.
  move=> ws1 w1 [_ [_ [-> _ _]]] [ws2 [-> hcmp2]].
  rewrite /truncate_val /= truncate_word_le //.
  by eexists; reflexivity.
Qed.

Lemma of_val_truncate_val t t' v v' :
  subctype t' t -> truncate_val t v = ok v' -> of_val t' v' = of_val t' v.
Proof.
  move=> hsub htr.
  have [v2 htr'] := subctype_truncate_val hsub htr.
  have := subctype_truncate_val_idem hsub htr htr'.
  move: htr'; rewrite /truncate_val; t_xrbindP.
  by move=> x -> <- x' -> /to_val_inj ->.
Qed.

(* The value of a typed data is its own truncation at its type, and can be
   read at any smaller type. *)
Lemma truncate_val_to_val t (x : sem_t t) : truncate_val t (to_val x) = ok (to_val x).
Proof. by rewrite /truncate_val of_val_to_val. Qed.

Lemma of_val_subctype_ok t t' (x : sem_t t) :
  subctype t' t -> exists y : sem_t t', of_val t' (to_val x) = ok y.
Proof.
move=> hsub; have [v2] := subctype_truncate_val hsub (truncate_val_to_val x).
by rewrite /truncate_val; case hof: (of_val t' (to_val x)) => [y|e] //= _; exists y.
Qed.

Lemma truncate_val_defined ty v v' : truncate_val ty v = ok v' -> is_defined v'.
Proof. by move=> /truncate_valI; case: v'. Qed.

Lemma truncate_val_DB {wdb: enforce_defined_variables} ty v v' : truncate_val ty v = ok v' -> DB v'.
Proof. by case: wdb => //; move=> /truncate_valI; case: v'. Qed.

(* ----------------------------------------------------------------------- *)
Lemma value_uincl_truncate_r_gen ty y x' :
  value_uincl x' y →
  is_defined x' → type_of_val x' = ty →
  exists2 y', truncate_val ty y = ok y' & value_uincl x' y'.
Proof.
  case: x' => [b|z|len a|ws w|//] /value_uinclE
    => [ -> | -> | [a2 -> hincl] | [ws2 [w2 [-> hincl]]] ] _ <-;
    rewrite /truncate_val /=.
  + by eexists; first by reflexivity.
  + by eexists; first by reflexivity.
  + rewrite to_arrK.
    by eexists; first by reflexivity.
  rewrite (word_uincl_truncate hincl (truncate_word_u _)).
  eexists; first by reflexivity.
  by apply word_uincl_refl.
Qed.

Lemma value_uincl_truncate_r ty x y x' :
  value_uincl x' y →
  truncate_val ty x = ok x' →
  exists2 y', truncate_val ty y = ok y' & value_uincl x' y'.
Proof.
  move=> hincl htr.
  by apply (value_uincl_truncate_r_gen hincl (truncate_val_defined htr) (truncate_val_has_type htr)).
Qed.

Lemma truncate_value_uincl t v1 v2 : truncate_val t v1 = ok v2 -> value_uincl v2 v1.
Proof.
  rewrite /truncate_val; case: t; t_xrbindP=> > /=.
  + by move=> /to_boolI -> <-.
  + by move=> /to_intI -> <-.
  + by move=> /to_arrI -> <-.
  by move=> /to_wordI [? [? [-> ? <-]]] /=; exact: truncate_word_uincl.
Qed.

Lemma value_uincl_truncate ty x y x' :
  value_uincl x y →
  truncate_val ty x = ok x' →
  exists2 y', truncate_val ty y = ok y' & value_uincl x' y'.
Proof.
  move=> hincl htr.
  have {}hincl := value_uincl_trans (truncate_value_uincl htr) hincl.
  by apply (value_uincl_truncate_r hincl htr).
Qed.

Lemma truncate_val_word ws w v :
  truncate_val (cword ws) v = ok (Vword w) <-> to_word ws v = ok w.
Proof.
split.
- by move=> /truncate_valI [ws' [w' [_ <- ->]]].
by rewrite /truncate_val => /to_wordI [ws' [w' [-> /= ->]]].
Qed.

Lemma uincl_arr_is_fully_defined_array_eq
  n1 n2 (a1 : WArray.array n1) (a2 : WArray.array n2) :
  WArray.uincl a1 a2 ->
  arr_is_fully_defined a1 ->
  array_eq a1 a2.
Proof.
move=> [? h] /allP def; subst n2; split=> // i hi.
rewrite -!(read_get8 (al := Aligned)).
suff : exists w, [elaborate read a1 Aligned i U8 ] = ok w.
- by move=> [w /[dup] /h ->].
apply /is_okP. by rewrite WArray.is_ok_read8 hi def // in_ziota.
Qed.

Definition value_eq (v1 v2 : value) : Prop :=
  match v1, v2 with
  | Vbool b1, Vbool b2 => b1 == b2
  | Vint z1, Vint z2 => z1 == z2
  | Varr n1 a1, Varr n2 a2 => array_eq a1 a2
  | Vword sz1 w1, Vword sz2 w2 => [&& sz1 == sz2 & w1 == zero_extend sz1 w2 ]
  | Vundef t1 _, Vundef t2 _ => t1 == t2
  | _, _ => false
  end.

Lemma value_eqP v1 v2 :
  value_eq v1 v2 <-> value_uincl v1 v2 /\ value_uincl v2 v1.
Proof.
case: v1 => [b1 | z1 | n1 a1 | sz1 w1 | t1 ?];
  case: v2 => [b2 | z2 | n2 a2 | sz2 w2 | t2 ?];
  split=> [|[]] //=;
  try (by move=> /eqP -> || by move=> -> /[!eqxx]).
- by move=> /array_eqP.
- move=> h1 h2; exact/array_eqP.
- move=> /andP [] /eqP ? /eqP ?; subst sz2 w1.
  by rewrite zero_extend_u word_uincl_refl.
- move=> /andP [h1 /eqP <-] /andP [h2 _].
  have ? := cmp_le_antisym h1 h2; subst sz2.
  by rewrite !eqxx.
by move=> /subctype_antisymm /[apply] ->.
Qed.

Lemma is_Varr_truncate_val t v v' :
  truncate_val t v = ok v' ->
  is_Varr v' = is_Varr v.
Proof.
case: v => [b | z | n a | ws w | ??] /truncate_valE //.
1-3: by move=> [_ ->].
by move=> [? [? [_ _ ->]]].
Qed.

Lemma is_fully_defined_truncate_val t v v' :
  is_fully_defined v ->
  truncate_val t v = ok v' ->
  is_fully_defined v'.
Proof.
move=> + tr; rewrite /is_fully_defined (is_Varr_truncate_val tr).
case: (is_Varr v) => [[n a]|] // _; exact: truncate_val_defined tr.
Qed.

Lemma value_uincl_fully_defined_value_eq t v1 v2 v1' :
  is_fully_defined v1 ->
  value_uincl v1 v2 ->
  truncate_val t v1 = ok v1' ->
  exists2 v2', value_eq v1' v2' & truncate_val t v2 = ok v2'.
Proof.
move=> def uincl tr1.
have [v2' tr2 uincl'] := value_uincl_truncate uincl tr1.
rewrite tr2; exists v2' => //.
case: v1' tr1 uincl' => [b | z | n1 a1 | ws1 w1 |??] tr1.
- by move=> /value_uinclE -> /=.
- by move=> /value_uinclE -> /=.
- move=> /value_uinclE [a2 ->] uincl'.
  apply: (uincl_arr_is_fully_defined_array_eq uincl').
  exact: is_fully_defined_truncate_val def tr1.
- move=> uincl'.
  have [_ [_ [? _ _]]] := truncate_valI tr1; subst t.
  have [w2' [_ [_ [_ _ ?]]]] := truncate_val_typeE tr2; subst v2'.
  by rewrite /= zero_extend_u (word_uincl_eq uincl') !eqxx.
by have := is_fully_defined_truncate_val def tr1.
Qed.

Lemma mapM2_truncate_value_uincl tyin vargs1 vargs1' :
  mapM2 ErrType truncate_val tyin vargs1 = ok vargs1' ->
  values_uincl vargs1' vargs1.
Proof.
  move/mapM2_Forall3.
  elim {vargs1 vargs1'} => //.
  move=> _ v1 v1' _ vargs1 vargs1' /truncate_value_uincl huincl _ ih.
  by constructor.
Qed.

Lemma mapM2_truncate_val tys vs1' vs1 vs2' :
  mapM2 ErrType truncate_val tys vs1' = ok vs1 ->
  values_uincl vs1' vs2' ->
  exists2 vs2, mapM2 ErrType truncate_val tys vs2' = ok vs2 &
    values_uincl vs1 vs2.
Proof.
  elim: tys vs1' vs1 vs2' => [ | t tys hrec] [|v1' vs1'] //=.
  + by move => ? ? [<-] /List_Forall2_inv_l ->; eauto.
  move=> vs1 vs2';t_xrbindP => v1 htr vs2 htrs <- /List_Forall2_inv_l [v] [vs] [->] [hv hvs].
  have [v2 -> hv2 /=]:= value_uincl_truncate hv htr.
  have [vs2'' -> hvs2 /=] := hrec _ _ _ htrs hvs;eexists; first reflexivity.
  by constructor.
Qed.

(* ----------------------------------------------------------------------- *)

Fixpoint list_ltuple (ts:list ctype) : sem_tuple ts -> values :=
  match ts return sem_tuple ts -> values with
  | [::] => fun (u:unit) => [::]
  | t :: ts =>
    let rec := @list_ltuple ts in
    match ts return (sem_tuple ts -> values) -> sem_tuple (t::ts) -> values with
    | [::] => fun _ x => [:: oto_val x]
    | t1 :: ts' =>
      fun rec (p : sem_ot t * sem_tuple (t1 :: ts')) =>
       oto_val p.1 :: rec p.2
    end rec
  end.

Lemma type_of_val_ltuple tout (p : sem_tuple tout) :
  List.map type_of_val (list_ltuple p) = tout.
Proof.
  elim: tout p => //= t1 [|t2 tout] /=.
  + by rewrite /sem_tuple /= => _ x;rewrite type_of_oto_val.
  by move=> hrec [] x xs /=; rewrite type_of_oto_val hrec.
Qed.

(* ----------------------------------------------------------------------- *)

Definition app_sopn := app_sopn of_val.

Arguments app_sopn {A} ts _ _.

Definition app_sopn_v tin tout (semi: sem_prod tin (exec (sem_tuple tout))) vs :=
  Let t := app_sopn _ semi vs in
  ok (list_ltuple t).

Lemma app_sopn_truncate_val T l f vargs (t:T) :
  app_sopn l f vargs = ok t ->
  exists vargs',
    mapM2 ErrType truncate_val l vargs = ok vargs' /\
    app_sopn l f vargs' = ok t.
Proof.
  elim: l f vargs => /= [|ty l ih] f [|v vargs] //.
  + move=> ->.
    by eexists; split; first by reflexivity.
  t_xrbindP=> w hv /ih [vargs' [htr hvargs']].
  rewrite /truncate_val hv /= htr /=.
  eexists; split; first by reflexivity.
  by rewrite /= of_val_to_val /=.
Qed.

Lemma truncate_val_app_sopn T l f vargs vargs' (t : T) :
  mapM2 ErrType truncate_val l vargs = ok vargs' ->
  app_sopn l f vargs' = ok t ->
  app_sopn l f vargs = ok t.
Proof.
  move => htr; move/mapM2_Forall3: htr f.
  elim => {l vargs vargs'} //=.
  move=> ty v v' tys vargs vargs' htr _ ih f.
  t_xrbindP=> w' ok_w' ok_t.
  move: htr => /[dup] /truncate_val_idem.
  rewrite /truncate_val ok_w' /=.
  t_xrbindP=> <- _ -> /to_val_inj -> /=.
  by apply ih.
Qed.

Lemma vuincl_sopn T ts o vs vs' (v: T) :
  all is_not_carr ts -> values_uincl vs vs' ->
  app_sopn ts o vs = ok v -> app_sopn ts o vs' = ok v.
Proof.
  elim: ts o vs vs' => /= [ | t ts Hrec] o [] //.
  + by move => vs' _ /List_Forall2_inv_l -> ->; eauto using List_Forall2_refl.
  move => n vs vs'' /andP [] ht hts /List_Forall2_inv_l [v'] [vs'] [->] {vs''} [/value_uinclE hv hvs].
  t_xrbindP; case: t o ht => [ | | // | sz ] o _ + /of_val_typeE;
    try by simpl=> ??; subst; subst=> /(Hrec _ _ _ hts hvs).
  simpl=> ? [? [? [? /word_uincl_truncate h]]]; subst.
  by move: hv => [? [? [? /h]]]; subst => /= -> /(Hrec _ _ _ hts hvs).
Qed.

Lemma vuincl_app_sopn_v_eq tin tout (semi: sem_prod tin (exec (sem_tuple tout))) :
  all is_not_carr tin -> forall vs vs' v, values_uincl vs vs' ->
  app_sopn_v semi vs = ok v -> app_sopn_v semi vs' = ok v.
Proof.
  rewrite /app_sopn_v => hall vs vs' v hu; t_xrbindP => v' h1 h2.
  by rewrite (vuincl_sopn hall hu h1) /= h2.
Qed.

Lemma vuincl_app_sopn_v tin tout (semi: sem_prod tin (exec (sem_tuple tout))) :
  all is_not_carr tin ->
  forall vs vs' v, values_uincl vs vs' ->
  app_sopn_v semi vs = ok v ->
  exists2 v' : values, app_sopn_v semi vs' = ok v' & values_uincl v v'.
Proof.
  move=> /vuincl_app_sopn_v_eq h ?? v /h{}h/h{}h.
  by exists v => //; exact: List_Forall2_refl.
Qed.

Section FORALL.
  Context  (T:Type) (P:T -> Prop).

  Definition mk_forall (l:seq ctype) : sem_prod l (exec T) -> Prop :=
    sem_forall (fun o => forall t, o = ok t -> P t) l.

  Lemma mk_forallP l f vargs t : @mk_forall l f -> app_sopn l f vargs = ok t -> P t.
  Proof.
    elim: l vargs f => [ | a l hrec] [ | v vs] //= f hall; first by apply hall.
    by t_xrbindP => w _;apply: hrec.
  Qed.

  Context (P2:T -> T -> Prop).

  Fixpoint mk_forall_ex (l:seq ctype) : sem_prod l (exec T) -> sem_prod l (exec T) -> Prop :=
    match l as l0 return sem_prod l0 (exec T) -> sem_prod l0 (exec T) -> Prop with
    | [::] => fun o1 o2 => forall t, o1 = ok t -> exists2 t', o2 = ok t' & P2 t t'
    | t::l => fun o1 o2 => forall (x:sem_t t), @mk_forall_ex l (o1 x) (o2 x)
    end.

  Lemma mk_forall_exP l f1 f2 vargs t : @mk_forall_ex l f1 f2 -> app_sopn l f1 vargs = ok t ->
    exists2 t', app_sopn l f2 vargs = ok t' & P2 t t'.
  Proof.
    elim: l vargs f1 f2 => [ | a l hrec] [ | v vs] //= f1 f2 hall; first by apply hall.
    by t_xrbindP => w ->; apply/hrec.
  Qed.

  Fixpoint mk_forall2 (l:seq ctype) : sem_prod l (exec T) -> sem_prod l (exec T) -> Prop :=
    match l as l0 return sem_prod l0 (exec T) -> sem_prod l0 (exec T) -> Prop with
    | [::] => fun o1 o2 => forall t1 t2, o1 = ok t1 -> o2 = ok t2 -> P2 t1 t2
    | t::l => fun o1 o2 => forall (x:sem_t t), @mk_forall2 l (o1 x) (o2 x)
    end.

  Lemma mk_forall2P l f1 f2 vargs t1 t2 : @mk_forall2 l f1 f2 -> app_sopn l f1 vargs = ok t1 -> app_sopn l f2 vargs = ok t2 -> P2 t1 t2.
  Proof.
    elim: l vargs f1 f2 => [ | a l hrec] [ | v vs] //= f1 f2 hall; first by apply hall.
    by t_xrbindP => w -> happ1 ? [<-]; apply: hrec happ1.
  Qed.

End FORALL.

Definition value_eqb (v1 v2:value) :=
  match v1, v2 with
  | Vbool b1, Vbool b2 => b1 == b2
  | Vint n1, Vint n2   => n1 == n2
  | Vword sz1 w1, Vword sz2 _ =>
    if sz1 == sz2 then
      match to_word sz1 v2 with
      | Ok w2 => w1 == w2
      | _ => false
      end
    else false
  | Vundef t1 _, Vundef t2 _ => t1 == t2
  | _, _ => false
  end.

Lemma value_eqb_eq v1 v2 : value_eqb v1 v2 -> v1 = v2.
Proof.
  case: v1 v2 =>
   [b1 | n1 | ?? | sz1 w1 | t1 ht1] [b2 | n2 | ?? | sz2 w2 | t2 ht2] //=.
  1,2: by move=> /eqP ->.
  + case: eqP => // ?; subst sz2.
    by rewrite truncate_word_u => /eqP ->.
  move=> /eqP; apply Vundef_eq.
Qed.

Lemma value_eqb_refl v :
   match v with
   | Varr _ _ => false
   | _ => true
   end ->
  value_eqb v v.
Proof.
  by case: v => //= sz w _; rewrite eqxx truncate_word_u.
Qed.


