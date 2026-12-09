From Coq Require Import Uint63.
Require Import wint_int toec_for toec_while normalize_calls for_to_while toec_cast toec_norm_cond
  contracts_to_asserts safety explicit_init simplify_asserts assert_facts type_checking dead_args
  drop_asserts.
Import compiler_util expr.

#[local] Instance toec_LoopCounter : LoopCounter :=
  {| loop_counter := 100; loop_counterP := eq_refl; |}.

Section TOEC.
Context `{asmOp} {pd : PointerData} {msfsz : MSFsize}.
Context (fresh_var_ident: v_kind -> instr_info -> int -> string -> atype -> Ident.ident).
Context (arrays_by_size : bool).

(* [wi2i_prog] turns the machine words annotated [wint] into integers;
   [get_info] tells the integer variable of each such word variable. *)
Context (get_info : _uprog -> Sv.t * (var -> option (signedness * var))).

(* The passes common to both extractions: the words annotated [wint] become
   integers when [wi2i] holds (on a program without [wint], [wi2i_prog] is the
   identity); then the loops are put in the form that EasyCrypt expects, the
   destinations of the calls are normalised, so that the results of a call
   are in distinct variables, and the [for] loops become [while] loops. Last,
   the implicit truncations are made explicit, and the comparisons [>] and
   [>=] are replaced by [<] and [<=]. *)
Definition toec_uprog_common (wi2i : bool) (p : _uprog) : cexec _uprog :=
  let fresh_var_ident0 k ii := fresh_var_ident k ii 0%uint63 in
  Let p := if wi2i then wi2i_prog get_info p else ok p in
  let p := toec_while_prog (pT := progUnit) p in
  Let p := toec_for_prog (pT := progUnit) fresh_var_ident0 p in
  Let p := normalize_calls_prog (pT := progUnit) fresh_var_ident arrays_by_size p in
  Let p := for_to_while_prog (pT := progUnit) fresh_var_ident0 p in
  ok (norm_cond_prog (pT := progUnit) (toec_cast_prog (pT := progUnit) p)).

(* The plain extraction: the common passes, then the assertions of the source
   are removed. *)
Definition toec_uprog (wi2i : bool) (p : _uprog) : cexec _uprog :=
  Let p := toec_uprog_common wi2i p in
  ok (drop_asserts_prog (pT := progUnit) p).

(* The extraction for safety. After the common passes, the contracts become
   assertions and assumptions, each condition checked on one side of a call
   and assumed on the other: the postcondition of a callee reads the results
   of the call, which are in distinct variables; the source may not use the
   labels of the assumptions. The safety conditions are added next, so
   that they describe the instructions that are extracted, those of the
   contracts included. [sc_prog] puts the conditions of a loop
   [while {c1} e {c2}] in [c1], which EasyCrypt does not have: [toec_while]
   moves it out again. Then the initialisation state of the variables is made
   explicit ([explicit_init], with the masks given by [mask]); the assertions
   are simplified with what holds where they are ([simplify_asserts]): the
   constants, among them the masks of the scalars, and the masks of the arrays
   known to be full; then the conjuncts that an earlier assertion
   establishes are removed ([assert_facts]). The result is type checked
   ([check_prog]): [dead_args] is correct on a well typed program. Last, the
   code that computes nothing used is removed, with the parameters and the
   results of the functions that nothing uses ([dead_args]): among them the
   masks that no assertion reads and the copies that [contracts_to_asserts]
   introduces, named by [fresh_copy_ident].
   [protect] tells the parameters and results that are kept, [dead_info
   protect] those that are dead. In the result, the contracts are not checks
   but specifications: the semantics of the extracted program evaluates its
   assertions, not its contracts. *)
Context (fresh_copy_ident : v_kind -> instr_info -> int -> string -> atype -> Ident.ident).

Definition toec_uprog_safety (wi2i : bool) (mask : var -> var)
    (protect : funname -> var -> bool)
    (dead_info : (funname -> var -> bool) -> _uprog ->
                 funname -> option (seq bool) * option (seq bool))
    (p : _uprog) : cexec _uprog :=
  Let p := toec_uprog_common wi2i p in
  Let p := contracts_to_asserts_prog fresh_copy_ident p in
  Let p := sc_prog p in
  let p := toec_while_prog (pT := progUnit) p in
  Let p := explicit_init_prog mask p in
  let p := assert_facts_prog (simplify_asserts_prog p) in
  Let _ := check_prog p in
  dead_args_prog protect (dead_info protect) p.

End TOEC.
