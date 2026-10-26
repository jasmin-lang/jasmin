From Coq Require Import Uint63.
Require Import toec_for toec_while normalize_calls for_to_while toec_cast toec_norm_cond contracts_to_asserts safety explicit_init
  simplify_asserts assert_facts dead_args drop_asserts.
Import compiler_util expr.

#[local] Instance toec_LoopCounter : LoopCounter :=
  {| loop_counter := 100; loop_counterP := eq_refl; |}.

Section TOEC.
Context `{asmOp} {pd : PointerData} {msfsz : MSFsize}.
Context (fresh_var_ident: v_kind -> instr_info -> int -> string -> atype -> Ident.ident).
Context (arrays_by_size : bool).

(* The loops are put in the form that EasyCrypt expects: the [for] loops
   become [while] loops. Then the implicit truncations are made explicit,
   and the comparisons [>] and [>=] are replaced by [<] and [<=]. *)
Definition toec_prog {pT : progT} (p : prog) : cexec prog :=
  let fresh_var_ident0 k ii := fresh_var_ident k ii 0%uint63 in
  let p := toec_while_prog p in
  Let p := toec_for_prog fresh_var_ident0 p in
  Let p := normalize_calls_prog fresh_var_ident arrays_by_size p in
  Let p := for_to_while_prog fresh_var_ident0 p in
  ok (norm_cond_prog (toec_cast_prog p)).

Definition toec_uprog : _uprog -> cexec _uprog :=
  toec_prog : (@prog _ _ progUnit -> _).

(* The extraction for safety. The contracts become assertions once the
   destinations of the calls are normalised: the results of a call are then in
   distinct variables, which the postcondition of the callee reads. The safety
   conditions are added next, so that they describe the instructions that are
   extracted, those of the contracts included, and before [toec_while], which
   moves the condition part of a loop, where they go, out of it;
   [explicit_init] checks the form [normalize_calls] produces. In the result,
   the contracts are not checks but specifications: the semantics of the
   extracted program evaluates its assertions, not its contracts. Last, the
   assertions are simplified with what holds where they are
   ([simplify_asserts]): the constants, among them the masks of the scalars,
   and the masks of the arrays known to be full; then the conjuncts that an
   earlier assertion establishes are removed ([assert_facts]). Then the code
   that computes nothing used is removed, with the parameters and the results
   of the functions that nothing uses ([dead_args]): among them the masks that
   no assertion reads. [protect] tells the parameters and results that are
   kept, [dead_info protect] those that are dead. The variables that
   [contracts_to_asserts] introduces are named by [fresh_removable_ident]. *)
Definition toec_uprog_safety
    (fresh_removable_ident : v_kind -> instr_info -> int -> string -> atype -> Ident.ident)
    (mask : var -> var) (protect : funname -> var -> bool)
    (dead_info : (funname -> var -> bool) -> _uprog ->
                 funname -> option (seq bool) * option (seq bool))
    (p : _uprog) : cexec _uprog :=
  let fresh_var_ident0 k ii := fresh_var_ident k ii 0%uint63 in
  Let p := normalize_calls_prog (pT := progUnit) fresh_var_ident arrays_by_size p in
  Let p := contracts_to_asserts_prog fresh_removable_ident p in
  Let p := sc_prog p in
  let p := toec_while_prog (pT := progUnit) p in
  Let p := toec_for_prog (pT := progUnit) fresh_var_ident0 p in
  Let p := explicit_init_prog mask p in
  let p := assert_facts_prog (simplify_asserts_prog p) in
  Let p := dead_args_prog protect (dead_info protect) p in
  ok (norm_cond_prog (pT := progUnit) (toec_cast_prog (pT := progUnit) p)).

(* The plain extraction through the extraction for safety: once the
   assertions are removed, the masks compute nothing used, and are removed
   with the rest of the dead code. [protect_safety] tells the parameters and
   results kept by the extraction for safety, [protect] those kept in the
   result. *)
Definition toec_uprog_via_safety
    (fresh_removable_ident : v_kind -> instr_info -> int -> string -> atype -> Ident.ident)
    (mask : var -> var)
    (protect_safety protect : funname -> var -> bool)
    (dead_info : (funname -> var -> bool) -> _uprog ->
                 funname -> option (seq bool) * option (seq bool))
    (p : _uprog) : cexec _uprog :=
  Let p := toec_uprog_safety fresh_removable_ident mask protect_safety dead_info p in
  dead_args_prog protect (dead_info protect) (drop_asserts_prog (pT := progUnit) p).

End TOEC.
