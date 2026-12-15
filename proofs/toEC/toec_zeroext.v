From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
Require Import expr compiler_util normalize_calls.

(* Replace each operator [o] by [strip_zeroext o] and make the zero
   extension of its outputs explicit. *)

Section TOEC_ZEROEXT.

Context `{asmop : asmOp} {pd : PointerData} {msfsz : MSFsize}.
Context (fresh_var_ident : v_kind -> instr_info -> PrimInt63.int -> string -> atype -> Ident.ident).
Context (strip_zeroext : sopn -> sopn).

Definition toec_zeroext_error ii := pp_internal_error_s_at "toec zeroext" ii.

Section FUNDEF.

Context (fii : instr_info) (X : Sv.t).

Definition fresh_aux_ext ii (acc : Sv.t) (ty : atype) : cexec (Sv.t * var_i) :=
  let name := fresh_var_ident (Reg (Normal, Direct)) fii (aux_rank acc ty) "aux_ext" ty in
  let x := Var ty name in
  Let _ := assert (~~ Sv.mem x (Sv.union X acc))
                  (toec_zeroext_error ii "fresh variable not fresh") in
  ok (Sv.add x acc, {| v_var := x; v_info := var_info_of_ii ii |}).

(* We assume that the outputs whose type changes come last. *)
Fixpoint toec_zeroext_extended_dests ii tg (acc : Sv.t) (xs : lvals) (tys tys' : seq atype) :
  cexec (lvals * cmd) :=
  match xs, tys, tys' with
  | [::], [::], [::] => ok ([::], [::])
  | x :: xs, aword ws :: tys, aword ws' :: tys' =>
    if x is Lnone vi ty0 then
      Let _ := assert (ty0 == aword ws) (toec_zeroext_error ii "unexpected type of _") in
      Let: (xs, c) := toec_zeroext_extended_dests ii tg acc xs tys tys' in
      ok (Lnone vi (aword ws') :: xs, c)
    else
      Let: (acc, y) := fresh_aux_ext ii acc (aword ws') in
      Let: (xs, c) := toec_zeroext_extended_dests ii tg acc xs tys tys' in
      let e := Papp1 (Ozeroext ws ws') (Plvar y) in
      ok (Lvar y :: xs, MkI ii (Cassgn x tg (aword ws) e) :: c)
  | _, _, _ => Error (toec_zeroext_error ii "not a zero extension")
  end.

(* The outputs before keep their destination. *)
Fixpoint toec_zeroext_dests ii tg (xs : lvals) (tys tys' : seq atype) : cexec (lvals * cmd) :=
  match xs, tys, tys' with
  | [::], [::], [::] => ok ([::], [::])
  | x :: xs, ty :: tys, ty' :: tys' =>
    if ty == ty' then
      Let: (xs, c) := toec_zeroext_dests ii tg xs tys tys' in
      ok (x :: xs, c)
    else toec_zeroext_extended_dests ii tg Sv.empty (x :: xs) (ty :: tys) (ty' :: tys')
  | _, _, _ => Error (toec_zeroext_error ii "not a zero extension")
  end.

Definition toec_zeroext_c toec_zeroext_i (c : cmd) : cexec cmd :=
  Let cs := mapM toec_zeroext_i c in
  ok (flatten cs).

Fixpoint toec_zeroext_i (i : instr) : cexec cmd :=
  let 'MkI ii ir := i in
  match ir with
  | Cassgn _ _ _ _ | Csyscall _ _ _ | Cassert _ | Ccall _ _ _ => ok [:: i]
  | Copn xs tg o es =>
    let o' := strip_zeroext o in
    Let: (xs, c) := toec_zeroext_dests ii tg xs (sopn_tout o) (sopn_tout o') in
    ok (MkI ii (Copn xs tg o' es) :: c)
  | Cif e c1 c2 =>
    Let c1 := toec_zeroext_c toec_zeroext_i c1 in
    Let c2 := toec_zeroext_c toec_zeroext_i c2 in
    ok [:: MkI ii (Cif e c1 c2)]
  | Cfor x r c =>
    Let c := toec_zeroext_c toec_zeroext_i c in
    ok [:: MkI ii (Cfor x r c)]
  | Cwhile a c1 e ii' c2 =>
    Let c1 := toec_zeroext_c toec_zeroext_i c1 in
    Let c2 := toec_zeroext_c toec_zeroext_i c2 in
    ok [:: MkI ii (Cwhile a c1 e ii' c2)]
  end.

End FUNDEF.

Section PROGT.
Context {pT : progT}.

Definition toec_zeroext_fun (f : fundef) : cexec fundef :=
  let fii := entry_info_of_fun_info (f_info f) in
  Let cs := toec_zeroext_c (toec_zeroext_i fii (vars_fd f)) (f_body f) in
  ok (with_body f cs).

Definition toec_zeroext_prog (p : prog) : cexec prog :=
  Let fds := map_cfprog toec_zeroext_fun (p_funcs p) in
  ok {| p_funcs := fds; p_globs := p_globs p; p_extra := p_extra p |}.

End PROGT.
End TOEC_ZEROEXT.
