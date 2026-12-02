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

## Order of the passes

- **`normalize_calls` before `wint_int`.** `wint_int` runs first, on the
  source program (`do_wint_int` in `commonCLI.ml`; `wi2i_prog` before
  `normalize_calls_prog` in `toec_prog.v`), so when it runs, a call, a system
  call or an operator with several destinations may still write an array
  cell, a sub-array or the memory. The conditions that `wint_int` attaches to
  such a destination (the overflow conditions of the `wint` operators of its
  index) are asserted before the instruction, and `check_xs` checks that they
  read nothing the instruction writes before them and, for a call, that they
  do not use the memory (`eq_ex_sem_aands` in `safety_common_proof.v`). With
  `normalize_calls` first, these destinations are variables, their conditions
  are empty, and `check_xs`, `okmem` and `eq_ex_sem_aands` disappear:
  `sc_prog` already relies on that normal form (`check_dest_i`). The
  obstacle: a fresh variable of `normalize_calls` takes the type of the
  result it copies, while `wint_int` reads the signedness of a word variable
  from its `wint` annotation through the oracle (`toec_wint_info`); the fresh
  variable of a `wint` result must carry the annotation, or `normalize_calls`
  must be told the signedness and the oracle must know its fresh variables.

## Printer

- **The default value instead of `witness`.** The printer writes `witness`
  for the value of an array that nothing has initialised: `Parr_init`, as an
  expression and as the right-hand side of an assignment (`toec_expr`,
  `toec_instr`), and every local array at the entry of a function
  (`toec_fun`). Nothing in the Jasmin model corresponds to `witness`.
  `Parr_init` and an undefined local evaluate to `WArray.empty`, and in the
  total mode, the one the extraction for safety models, every cell of such
  an array reads as 0 (`get8_total`). `witness` is a fixed but unknown
  value: the extracted program agrees with the Jasmin semantics only on the
  programs that never read an uninitialised cell, and a correctness
  statement of the printer cannot say that `witness` is the default value.
  No pass justifies these `witness`: `explicit_init` gives `Parr_init` the
  empty mask (`eempty_mask`) and keeps its value; the other passes do not
  touch it. The printer should write the array of the default value,
  `Array<n>.create W<ws>.zero`, at the three sites. The default
  `witness<:W<ws>.t>` that `of_list_dfl` gives to `Array.of_list` for the
  array literals and the global arrays is harmless: the lists have the
  length of the array, the default is never read.
- **Initialisation of the local arrays only where needed.** `toec_fun`
  initialises every local array, sorted by name. Compute instead the variables live at the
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

An *assumption* is an assertion whose failure EasyCrypt may ignore. The
contracts of the source become assumptions where the other side of a call
checks them: the precondition at the entry of the callee, the postcondition
after the call in the caller. The EasyCrypt proof of a function then starts
from its precondition and uses the postconditions of its callees without
proving them again; the specification of every function is trivial. The
source never contains assumptions; only the passes introduce them.

- **Labels.** An assumption is an assertion whose label belongs to a closed
  list of labels, one per pass that introduces assumptions (only
  `contracts_to_asserts` does), kept next to `assertion_label` and distinct
  from the labels of the source (`"safety"`, the labels of the contracts). Its failure is the error `ErrAssert label`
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
- **`simplify_asserts`** (done). Every assertion is handled conjunct by
  conjunct and the proved conjuncts are removed. Inserting an assumption of
  them instead has the same proof obligation, but no reader: with the
  trivial specifications, the callers assume the postcondition after the
  call, and no EasyCrypt proof reads what the callee establishes at its
  exit. The pass inserts no assumption; it copies those of
  `contracts_to_asserts` and takes their facts (the precondition at the
  entry, the postcondition of a callee after the call).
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
