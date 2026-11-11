From ITree Require Import
     Basics
     ITree
     ITreeFacts
     Events.Exception
     Interp.Recursion
     MonadState.
Import Basics.Monads.

From mathcomp Require Import ssreflect ssrfun ssrbool eqtype.

Require Import utils it_exec.
Import MonadNotation.
Local Open Scope monad_scope.

(**** Error semantics ******************************************)
Section Errors.

(* error events *)
Definition ErrEvent : Type -> Type := exceptE error.

(* execT (itree E) R = itree E (execS R) *)
Definition handle_Err {E} : ErrEvent ~> execT (itree E) :=
  fun _ e =>
    match e with
    | Throw e' => Ret (Error e')
    end.

(* ErrEvnt handler *)
Definition ext_handle_Err {E: Type -> Type} :
  ErrEvent +' E ~> execT (itree E) :=
  fun _ e =>
  match e with
  | inl1 e' => handle_Err e'
  | inr1 e' => Vis e' (pure (fun x => ok x)) end.

(* ErrEvent interpreter *)
Definition interp_Err {E: Type -> Type} {A}
  (t: itree (ErrEvent +' E) A) : execT (itree E) A :=
  interp_exec ext_handle_Err t.

(*** auxiliary error functions *)

Definition ioget {E: Type -> Type} `{ErrEvent -< E} {V} (err: error) (o: option V) : itree E V :=
  match o with
  | Some v => Ret v
  | None => throw err
  end.

Definition iresult {E: Type -> Type} `{ErrEvent -< E} :
  result error ~> itree E :=
  fun _ t => match t with
             | Ok v => Ret v
             | Error e => throw e end.

End Errors.

(** Type function isomorphism class *)
Class FIso (E1 E2: Type -> Type) : Type := FI {
    mfun1 : E1 -< E2 ;
    mfun2 : E2 -< E1 ;
    mid12 : forall T (x : E2 T), mfun1 (mfun2 x) = x ;
    mid21 : forall T (x : E1 T), mfun2 (mfun1 x) = x ;
}.

Notation with_Error E E0 := (FIso E (ErrEvent +' E0)).

#[global] Instance fromErr E E0 {wE : with_Error E E0} : ErrEvent -< E :=
  fun T (e:ErrEvent T) => mfun2 (inl1 e).

(**** Assumptions *********************************************)

(* The event raised by a failing assumption, i.e. an assertion whose label is
   an assumption label (see [is_assume_label]). *)
Variant AssumeEvent : Type -> Type :=
  | Assume : assertion_label -> AssumeEvent void.

(* The mode of the semantics. In the default mode, [None], given by the hint
   below, a failing assertion raises the error [ErrAssert]. In keep mode,
   [Some inj], a failing assumption raises the event [inj (Assume l)]
   instead. *)
Class KeepAssumes (E : Type -> Type) := keep_assumes : option (AssumeEvent ~> E).
#[global] Hint Mode KeepAssumes ! : typeclass_instances.
#[global] Hint Extern 10 (KeepAssumes _) => exact None : typeclass_instances.

(* The mode on [E] seen on [F +' E], for the semantics of recursive calls. *)
#[global] Instance keep_assumes_there {F E} {keep : KeepAssumes E} : KeepAssumes (F +' E) | 1 :=
  if keep is Some inj then Some (fun T e => inr1 (inj T e)) else None.

(* The assumption of the rules that hold in the default mode only, which
   instance resolution discharges for [None]. *)
Class IsDefaultMode {E} (keep : KeepAssumes E) : Prop := is_default_mode : keep = None.
#[global] Instance default_mode_none {E} : IsDefaultMode (E:=E) None := erefl.

Definition iassume {E} (inj : AssumeEvent ~> E) {T} (l : assertion_label) : itree E T :=
  Vis (inj _ (Assume l)) (fun v : void => match v with end).

Definition isem_assume {E} (inj : AssumeEvent ~> E) `{ErrEvent -< E} (r : exec unit) : itree E unit :=
  match r with
  | Ok _ => Ret tt
  | Error e =>
    if e is ErrAssert l then
      if is_assume_label l then iassume inj l else throw e
    else throw e
  end.

Definition is_error {E E0 : Type -> Type} (wE : with_Error E E0) (T : Type) (e : E T) :=
  match mfun1 e with
  | inl1 _ => true
  | inr1 _ => false
  end.

(* with_Error (ErrEvent +' void1) void1 *)
#[global]
Instance FIsoId E : FIso E E :=
  {| mfun1 := fun T x => x
   ; mfun2 := fun T x => x
   ; mid12 := fun T x => erefl
   ; mid21 := fun T x => erefl |}.

(* with_Error E E0 -> with_Error (E1 +' E) (E1 +' E0) *)
Section FIso_suml.
Context (E1 E E0 Err : Type -> Type) {FI : FIso E (Err +' E0)}.

Definition mfun1_suml T (e : (E1 +' E) T) : (Err +' (E1 +' E0)) T :=
  match e with
  | inl1 e1 => inr1 (inl1 e1)
  | inr1 e =>
    match mfun1 e with
    | inl1 err => inl1 err
    | inr1 e0  => inr1 (inr1 e0)
    end
  end.

Definition mfun2_suml T (e : (Err +' (E1 +' E0)) T) : (E1 +' E) T :=
  match e with
  | inl1 err => inr1 (mfun2 (inl1 err))
  | inr1 e10 =>
    match e10 with
    | inl1 e1 => inl1 e1
    | inr1 e0  => inr1 (mfun2 (inr1 e0))
    end
  end.

Lemma mfun_suml_12 T (x : (Err +' (E1 +' E0)) T) :
  mfun1_suml (mfun2_suml x) = x.
Proof. by case: x => [err | [e1 | e0]] //=; rewrite ?(mid12, mid21). Qed.

Lemma mfun_suml_21 T (x : (E1 +' E) T) :
  mfun2_suml (mfun1_suml x) = x.
Proof.
  case: x => [e1 | e] //=.
  by case heq : (mfun1 e) => [err | e0] /=; rewrite -heq ?(mid12, mid21).
Qed.

Instance FIso_suml : FIso (E1 +' E) (Err +' (E1 +' E0)) :=
  {| mfun1 := mfun1_suml
   ; mfun2 := mfun2_suml
   ; mid12 := mfun_suml_12
   ; mid21 := mfun_suml_21 |}.
End FIso_suml.

#[global] Hint Extern 1 (FIso (_ +' _) (_ +' _)) => simple apply FIso_suml : typeclass_instances.

Lemma bind_throw E E0 {wE : with_Error E E0} A B e (F : A -> itree E B):
    ITree.bind (Exception.throw e) F
    ≅ Exception.throw e.
Proof.
  rewrite /Exception.throw /= bind_vis.
  apply eqit_Vis; case.
Qed.

Lemma bind_iassume E (inj : AssumeEvent ~> E) A B l (F : A -> itree E B):
    ITree.bind (iassume inj l) F ≅ iassume inj l.
Proof.
  rewrite /iassume /= bind_vis.
  apply eqit_Vis; case.
Qed.
