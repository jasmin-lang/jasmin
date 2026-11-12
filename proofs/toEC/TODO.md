# Extraction to EasyCrypt: what remains to do

Points left for later on the extraction (`jasmin2ec`) and on its safety
variant (`jasmin2ec --safety`).

## Passes to add

- **Explicit size extension of operator outputs.** An operator that extends
  the size of its outputs, `BaseOp (Some ws, o)`, for instance
  `?{}, b = (64u)#ADD_32(a, 1)`, has `b : u64` as output type (`instr_desc`
  gives the extended type to the word outputs), while the EasyCrypt operator
  `ADD_32` returns the outputs at their base size. The printer bridges the
  gap with an auxiliary variable, `(oF, cF, sF, pF, zF, aux) <- (ADD_32 a
  (W32.of_int 1)); b <- (zeroextu64 aux);`, the only auxiliary variable it
  still creates (`ec_dests` in `toEC.ml`). A proved pass should produce this
  shape in the Jasmin program: the operator at its base size writes a
  variable of the base type, followed by an assignment that zero-extends it
  into the destination. `normalize_calls` does not cover this case: every
  destination already fits the output type, the mismatch only exists between
  the Jasmin type and the result type of the EasyCrypt operator.
- **Explicit casts in expressions.** An operator applied to an argument of a
  larger word type truncates it implicitly, `x_32 +32 y_64`. A proved pass
  should write the truncation in the source, `x_32 +32 (32u)y_64`, so that
  the printer prints expressions as they stand instead of inserting the
  casts itself (`ec_cast`, `truncateu*` in `toEC.ml`).

Both passes are needed by the plain extraction and by the safety extraction.

## Printer

- **`witness` only where needed.** `toec_fun` initialises every local array
  to `witness`, sorted by name. Compute instead the variables live at the
  entry of the function (the liveness of `dead_code`, with the results and
  the memory live at exit), and initialise only the local arrays of that set
  that are not parameters. Writing a cell (`Laset`, `Lasub`) reads the array,
  so the stack arrays filled cell by cell stay initialised; the `reg ptr`
  locals assigned from a stack array, the results of `#copy` and of calls,
  and the `_` destinations lose their initialisation. Many extracted files
  change: a printer change of its own, with the corpus replayed before and
  after. Open question: the non-array locals live at entry are never
  initialised (reading one is a safety error in Jasmin).
- **Name of the output file.** The file of `--safety-specs` requires the
  theory of the extracted file, named after the file given by `-o`; a name
  that is not an EasyCrypt identifier (`-o call-export.ec` gives
  `require import Call-export.`) makes the specification file unusable.
  `jasmin2ec` should reject such a name with a message when
  `--safety-specs` is given.

## Safety: contracts

- **Copies around the calls.** `contracts_to_asserts` copies every argument
  of a call to a function with a contract into a fresh variable (`ip := es`),
  and the parameters into the contract variables in the callee
  (`iparams := params`), because the postcondition may read them. With the
  default contract the postcondition reads only the results, so these copies
  (`a_0 <- a; xx <- x; b_xx <- b_x;` before `g (a_0, xx, b_xx)`, and
  `b_x_0 <- b_x` before the requires test) are dead weight. Copy only what
  the postcondition reads, or nothing when it reads no parameter: a change of
  the pass and of its proof.

## Safety: simplification of the assertions

- **Bounds of the array accesses.** The condition of an access `x[i]` with
  `i : u64` is `0 <= to_uint i * 8 /\ to_uint i * 8 + 8 <= 32`.
  - The lower half needs only a context-free interval evaluation of the
    integer expressions: `to_uint` of a word is in `[0, 2^n)`, a literal has
    its value, sums and products of intervals are computed; `lo <= e` is
    `true` when the lower bound of `e` is at least `lo`, symmetrically for
    the upper bound. The proof is a lemma on the evaluation of an
    expression: the interval contains the value, and the operations covered
    do not fail in the total mode, so the rewriting drops nothing that could
    fail.
  - The upper half needs the guard `i \ult 4`. The guard of a `while` holds
    in its body and that of an `if` in its branches: a new fact `Aival lo hi`
    on the scalar variables the guard compares to constants, killed at the
    writes as the other facts are, and not part of the fixpoint at the head
    of the loop (it comes from the guard of the current iteration). The
    interval evaluation then reads the facts of the variables. Heavier
    proof: the soundness of the facts a guard gives.
## Safety: assumptions

The postcondition a function proves is removed from the code by
`simplify_asserts`, but the EasyCrypt specification still states it, and the
EasyCrypt proof has to establish it again: the loop invariant
`is_init b_x 0 32` of `double_safe` in
`compiler/examples/extraction-safety-unit-tests/proofs.ec` serves only the
postcondition of the specification. The design below keeps such a proved
assertion in the program as an *assumption*: an assertion whose failure
EasyCrypt may ignore. The source never contains assumptions; only the passes
introduce them.

- **Labels.** An assumption is an assertion whose label belongs to a closed
  list of labels, one per pass that introduces assumptions, kept next to
  `assertion_label` and distinct from the labels of the source (`"safety"`,
  the labels of the contracts). Its failure is the error `ErrAssert label`
  as for any assertion; nothing changes in `expr.v` nor in the semantics.
- **Hoare logic.** The hypothesis proved in EasyCrypt,
  `hoare [M.f : pre ==> post | Assert_failure => false]` with
  `Assume_failure` unconstrained, is `hoare_f` with the instance of `InvErr`
  that maps an assumption label to `True` and any other error to `False`.
  No Hoare proof per pass.
- **Semantics and relational logic** (done: `it_sems_core_defs.v`,
  `it_sems_core.v`, `hoare_logic.v`, `relational_logic.v`). The semantics
  takes a mode `KeepAssumes E := option (AssumeEvent ~> E)`. In the default
  mode, `None`, resolved by a hint and the literal the existing proofs see,
  a failing assumption raises `ErrAssert` as any assertion. In keep mode,
  `Some inj`, it raises the event `inj (Assume l)`, which the error cutoff
  lets through: the target may not raise it unless the source raises the
  same one (`assume_rels`: equal labels). A pass proves its judgement in
  keep mode on both sides: an assumption it inserts has no counterpart, so
  the obligation is that it holds under the precondition
  (`wequiv_assume_left`), the soundness of the analysis proved with the
  transformation as for a removal; an assumption of an earlier pass is
  copied (`wequiv_assume`) and gives its fact to the continuation; an
  assertion simplified or removed keeps the rules of today, stated in the
  default mode through the hypothesis `IsDefaultMode`. The rules for the
  labels that are not assumptions are generic in the mode
  (`wequiv_assert_label`).
- **Composition** (done). The passes from `contracts_to_asserts` to
  `dead_args` are proved in keep mode on both sides, but
  `contracts_to_asserts`, whose source has no assumption
  (`no_assume_prog` and the preconditions of the contracts, checked by
  the pass), in the default mode: transitivity gives
  `wiequiv_f (keep := Some inj) Pn P` for the chain. The relation between
  the arguments requires the precondition of the source of
  `contracts_to_asserts` (`safety_spec`): the assumption of the
  precondition at the entry of a function holds on these arguments only.
  The EasyCrypt hypothesis is `safe_f (keep := Some inj) Pn`;
  `wiequiv_f_safe_f` gives the safety of `P` on the arguments that
  satisfy its precondition (`toec_uprog_safety_safe_all`, the trivial
  specification).
- **Policy of `contracts_to_asserts`** (done). The callers prove the
  precondition (an assertion with the label of the contract) and the
  callee assumes it at its entry; the callee proves the postcondition (an
  assertion `ensures_lbl` at its exit) and the callers assume it after
  the call. The assumptions carry `contracts_lbl`.
- **Policy of `simplify_asserts`** (done). Inserting an assumption and
  inserting nothing have the same proof obligation, so the choice is a
  policy of the pass (`assume_for`) with no effect on its proof: only the
  postconditions. `contracts_to_asserts` gives the label `ensures_lbl` to
  the assertions it generates for a postcondition, at the exit of the
  callee; every assertion is handled
  conjunct by conjunct, and for a postcondition the pass emits `assume
  (proved conjuncts); assert (remaining conjuncts)`, the assumption with
  the label `simplify_asserts_lbl`. Open: with the trivial specifications,
  the callers assume the postcondition after the call, so the assumption
  of its proved conjuncts at the exit of the callee serves no EasyCrypt
  proof; dropping these conjuncts (`assume_for` always false) is the same
  proof obligation. The
  assumptions at the head and at the exit of a loop, translating the state
  of the fixpoint (`Afull x` gives `is_barr_init x 0 len`, `Ainit l` a
  conjunction on its intervals, `Aconst c` gives `x = c`), remain an option
  for a remaining assertion that needs a fact of the analysis, not done.
- **Passes after `contracts_to_asserts`** (done). `sc_prog`,
  `toec_while`, `explicit_init`, `assert_facts` and `dead_args` run on
  programs with assumptions, so their judgements are in
  keep mode on both sides; they copy an assumption (`wequiv_assume`) and
  `assert_facts` takes its facts. `dead_args` needs the invariant
  `assume_init_free_prog`: no assumption tests the initialisation of a
  variable. The relation `st_dc` of `dead_code` only gives "target
  initialised implies source initialised", because the pass removes the
  copies `x := x` even when `x` is live and such a copy initialises `x` in
  the mode `total_init`; an assumption `is_var_init x` could then fail in
  the target and hold in the source. The invariant holds since
  `explicit_init` leaves no `Pis_var_init` (`explicit_init_init_free`) and
  `simpl_a` never proves one. `explicit_init` rewrites the assumptions as
  the other assertions, and its rewriting evaluates exactly as the
  original (`explicit_init_aE`). A `dead_code` that keeps such copies in
  `total_init` would remove the invariant.
- **Printer** (done). Two exceptions, `Assertion_failure` and
  `Assumption_failure`, the label deciding which one `ec_assert` raises.
  The specification of every function with a contract is
  `hoare [M.f : true ==> true | Assertion_failure => false]`, without
  parameter: the contract is in the code. EasyCrypt leaves an exception
  absent from the clause unconstrained (`_ => true`), and `wp` through
  `if (!pre) raise Assumption_failure;` gives `pre => Q`.
- **Infrastructure kept.** Every lemma of the logic files has a user:
  `hoare_assume` and `hoare_assert_label` build `hoare_assert_any`, which
  `it_writeP` needs in every mode; the relations `assume_rels` and the
  lemmas lifting a judgement by `no_assume_prog` (`LIFT`, then
  `wiequiv_f_keep_none`) had none and are gone. The EasyCrypt
  hypothesis is `safe_f (keep := Some inj)` with `inj` and `rE` abstract;
  the Hoare form with `InvErr` true on the assumption labels is not used.
