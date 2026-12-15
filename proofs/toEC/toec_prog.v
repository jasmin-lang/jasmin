From Coq Require Import Uint63.
Require Import toec_for toec_while normalize_calls toec_zeroext toec_remove_holes for_to_while toec_cast toec_norm_cond.
Require Import arch_decl arch_extra.
Import compiler_util expr.

#[local] Instance toec_LoopCounter : LoopCounter :=
  {| loop_counter := 100; loop_counterP := eq_refl; |}.

Section TOEC.
Context `{asmOp} {pd : PointerData} {msfsz : MSFsize}.
Context (fresh_var_ident: v_kind -> instr_info -> int -> string -> atype -> Ident.ident).
Context (arrays_by_size : bool).
Context (strip_zeroext : sopn -> sopn).

Definition toec_prog {pT : progT} (p : prog) : cexec prog :=
  let fresh_var_ident0 k ii := fresh_var_ident k ii 0%uint63 in
  let p := toec_while_prog p in
  Let p := toec_for_prog fresh_var_ident0 p in
  Let p := toec_zeroext_prog fresh_var_ident strip_zeroext p in
  Let p := normalize_calls_prog fresh_var_ident arrays_by_size p in
  Let p := toec_remove_holes_prog fresh_var_ident p in
  Let p := for_to_while_prog fresh_var_ident0 p in
  let p := toec_cast_prog p in
  let p := norm_cond_prog p in
  ok p.

End TOEC.

Section ARCH.

Context
  {reg regx xreg rflag cond asm_op extra_op : Type}
  {asm_e : asm_extra reg regx xreg rflag cond asm_op extra_op}.
Context (fresh_var_ident: v_kind -> instr_info -> int -> string -> atype -> Ident.ident).
Context (arrays_by_size : bool).

Definition toec_arch_prog {pT : progT} : prog -> cexec prog :=
  toec_prog fresh_var_ident arrays_by_size strip_base_op_zeroext.

Definition toec_arch_uprog : _uprog -> cexec _uprog :=
  toec_arch_prog : (@prog _ _ progUnit -> _).

End ARCH.
