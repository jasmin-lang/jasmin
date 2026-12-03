(* -------------------------------------------------------------------- *)
From mathcomp Require Import ssreflect ssrfun ssrbool ssrnat eqtype ssralg.
From Coq Require Import Utf8.
Require Import global.

Set SsrOldRewriteGoalsOrder.  (* change Set to Unset when porting the file, then remove the line when requiring MathComp >= 2.6 *)

Variant label_kind :=
  | InternalLabel
  | ExternalLabel
.

(* ==================================================================== *)
Definition label := positive.
Bind Scope positive_scope with label.

Definition remote_label := (funname * label)%type.

(* Indirect jumps use labels encoded as pointers: we assume such an encoding exists.
  The encoding and decoding functions are parameterized by a domain:
  they are assumed to succeed on this domain only.
*)

Section WITH_POINTER_DATA.
Context {pd: PointerData}.

(* The domain should be small enough, otherwise it is not possible to associate
     a distinct word to each label. *)
Definition small_dom (dom : seq remote_label) :=
  (Z.of_nat (size dom) <=? wbase Uptr)%Z.

Class label_layout := {
  encode_label: seq remote_label → remote_label → option pointer;
  decode_label: seq remote_label → pointer → option remote_label;
  decode_encode_label:
    ∀ dom lbl,
      small_dom dom →
      lbl \in dom →
      obind (decode_label dom) (encode_label dom lbl) = Some lbl;
}.

Section CONSISTENCY.

#[local] Obligation Tactic := idtac.

#[local, program]
Instance label_layout_consistent : label_layout := {|
  encode_label := λ dom lbl,
          let r := find (pred1 lbl) dom in
          if r < size dom
          then Some (wrepr Uptr (Z.of_nat r))
          else None;
  decode_label := λ dom p, oseq.onth dom (Z.to_nat (wunsigned p));
|}.
Next Obligation.
  move => dom lbl /ZleP small_dom.
  rewrite -has_pred1 => /[dup] => lbl_in_dom.
  rewrite has_find => /= /[dup] /ltP found -> /=.
  rewrite wunsigned_repr_small; last first.
  - move: (find _ _) (size _) small_dom found => n m; Lia.lia.
  rewrite Nat2Z.id oseq.onth_nth.
  rewrite (nth_map lbl); last exact/ltP.
  by have /eqP -> := nth_find lbl lbl_in_dom.
Qed.

End CONSISTENCY.

Context {lbll: label_layout}.

Lemma encode_label_dom :
  ∀ dom lbl, small_dom dom → lbl \in dom → encode_label dom lbl ≠ None.
Proof.
  move=> dom lbl small_dom hmem.
  have := [elaborate decode_encode_label small_dom hmem].
  by case: encode_label.
Qed.

Definition rencode_label
  (lbls : seq remote_label) (lbl : remote_label) : exec (word Uptr) :=
  o2r ErrType (encode_label lbls lbl).

Definition rdecode_label
  (lbls : seq remote_label) (w : word Uptr) : exec remote_label :=
  o2r ErrType (decode_label lbls w).

End WITH_POINTER_DATA.
