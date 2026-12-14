From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq.
Require Import expr compiler_util normalize_calls.

(* This pass replaces each [_] destination by a fresh variable of the right
   type. Holes of one instruction get distinct variables; the n-th hole of a
   given type is the same variable in every instruction of the function. *)

Section TOEC_REMOVE_HOLES.

Context `{asmop : asmOp} {pd : PointerData} {msfsz : MSFsize}.
Context (fresh_var_ident : v_kind -> instr_info -> PrimInt63.int -> string -> atype -> Ident.ident).

Definition toec_remove_holes_error ii := pp_internal_error_s_at "toec remove holes" ii.

Section FUNDEF.

Context (fii : instr_info) (X : Sv.t).

Definition toec_remove_holes_fresh acc ty :=
  Var ty (fresh_var_ident (Reg (Normal, Direct)) fii (aux_rank acc ty) "hole" ty).

Definition toec_remove_holes_lval ii (acc : Sv.t) (x : lval) : cexec (Sv.t * lval) :=
  if x is Lnone vi ty then
    let y := toec_remove_holes_fresh acc ty in
    Let _ := assert (~~ Sv.mem y (Sv.union X acc))
                    (toec_remove_holes_error ii "fresh variable not fresh") in
    ok (Sv.add y acc, Lvar {| v_var := y; v_info := vi |})
  else ok (acc, x).

Definition toec_remove_holes_lvals ii (xs : lvals) : cexec lvals :=
  Let: (_, xs) := fmapM (toec_remove_holes_lval ii) Sv.empty xs in
  ok xs.

Fixpoint toec_remove_holes_i (i : instr) : cexec instr :=
  let toec_remove_holes_c := mapM toec_remove_holes_i in
  let 'MkI ii ir := i in
  Let ir :=
    match ir with
    | Cassgn x tg ty e =>
      Let: (_, x) := toec_remove_holes_lval ii Sv.empty x in
      ok (Cassgn x tg ty e)
    | Copn xs tg o es =>
      Let xs := toec_remove_holes_lvals ii xs in
      ok (Copn xs tg o es)
    | Csyscall xs o es =>
      Let xs := toec_remove_holes_lvals ii xs in
      ok (Csyscall xs o es)
    | Ccall xs f es =>
      Let xs := toec_remove_holes_lvals ii xs in
      ok (Ccall xs f es)
    | Cassert _ => ok ir
    | Cif e c1 c2 =>
      Let c1 := toec_remove_holes_c c1 in
      Let c2 := toec_remove_holes_c c2 in
      ok (Cif e c1 c2)
    | Cfor x r c =>
      Let c := toec_remove_holes_c c in
      ok (Cfor x r c)
    | Cwhile a c1 e ii' c2 =>
      Let c1 := toec_remove_holes_c c1 in
      Let c2 := toec_remove_holes_c c2 in
      ok (Cwhile a c1 e ii' c2)
    end
  in
  ok (MkI ii ir).

End FUNDEF.

Section PROGT.
Context {pT : progT}.

Definition toec_remove_holes_fun (f : fundef) : cexec fundef :=
  let fii := entry_info_of_fun_info (f_info f) in
  Let c := mapM (toec_remove_holes_i fii (vars_fd f)) (f_body f) in
  ok (with_body f c).

Definition toec_remove_holes_prog (p : prog) : cexec prog :=
  Let fds := map_cfprog toec_remove_holes_fun (p_funcs p) in
  ok {| p_funcs := fds; p_globs := p_globs p; p_extra := p_extra p |}.

End PROGT.
End TOEC_REMOVE_HOLES.
