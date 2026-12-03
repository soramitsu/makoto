# makoto-interp — notes

## Public API

```rust
Interpreter::new(&Program) -> Result<Interpreter, Error>        // runs makoto_validate::validate_partial
    .with_limits(Limits) / .with_contract_checking(bool)
    .run_entry(&mut dyn Write) -> Result<EntryRun, Error>         // EntryRun { run: Run, exit_status: Option<u8> }
    .run_function(FnId, &[Value], &[SpecValue], &mut dyn Write) -> Result<Run, Error>
    .run_function_batch(FnId, &[(Vec<Value>, Vec<SpecValue>)]) -> Result<Vec<Run>, Error>
    .run_tests(&mut dyn Write) -> Result<TestsReport, Error>      // every #[test], after check_constants
    .run_examples(&mut dyn Write) -> Result<ExamplesReport, Error>
    .check_constants() -> Result<ConstantsReport, Error>          // once per Interpreter (cached);
                                                                   // a redundant self-check of the front end
Run { outcome: Outcome, output, violations, unknown, domain_violations, stats, dropped_records, steps, referents }
Outcome::{Returned(Value), Fault(Fault), ResourceLimit(ResourceLimit)}
Fault { item, site, class: FaultClass, ordinal, span }.id() == "<module>::<item>#s<site>.<class>.<n>"
CheckId { item, loc: CheckLoc::{Site, Decl, Entry}, class: CheckClass, ordinal }  (Display = the obligation id)
Value, SpecValue, to_exec, fits, FaultClass, Limits, Verdict, CheckRecord, DomainViolation, CheckStats
```

Output is buffered during a run and written to the sink when the run ends (it is also in
`Run::output`). Every run executes on a dedicated thread with a 1 GiB stack (virtual), so
deep Core recursion and recursive spec functions are bounded only by `Limits`
(`max_call_depth` 2000, `max_spec_depth` 1000 by default), never by the host stack.

Within a run, the interpreter keeps the last successful evaluation of each recursive
specification function. This lets loop invariants reuse the previous prefix of a checksum
or message schedule. A hit requires equal arguments and enough remaining steps and
recursion depth for the original evaluation. It charges the same steps and coercion checks.
With a tighter budget the interpreter evaluates the call again so it can report the first
failing check. Speculative branches and undecided quantifier cases disable reuse for that
evaluation.

## Spec questions (and the reading implemented)

1. **Contract violations do not stop execution.** Ch. 03 §4.2: ghost statements have no
   effect on execution, and a failed check is "a reported contract violation, distinct from a
   fault". The interpreter records the violation and continues, so the outcome and output
   with checking on are those with checking off (tested on every sample). A violated
   `requires` is followed by the callee's actual behaviour (e.g. a later fault).
2. **References** are implemented by copy-in/copy-out (ch. 03 §4.1 permits either).
3. **Ordinals of `refinement` checks at a call or lemma call.** Ch. 04 §2.4 step 1 raises the
   `refinement` obligations of `Coerce` nodes in ghost arguments (lemma arguments, §2.8)
   before the `requires` clauses. So the `n`-th `requires` clause of origin `Refinement` is
   checked as `refinement.<k + n>`, `k` the number of coercion predicates in the arguments
   (statically counted: one per missing predicate of each `Coerce`, plus one for `nat`).
4. **`Coerce` nodes inside clauses, assertions and ghost values** (not in a constant): a
   failed predicate is reported as a *domain violation* of the check being evaluated (with
   the node's span and the refinement's name), not as a separately numbered
   `#s<site>.refinement.<n>` check. Numbering those exactly would require replicating
   Ukehi's whole `spec_wf`/`refinement` emission traversal.
5. **Identical expanded refinement clauses** at one `Return` are checked once (ch. 04 §2.5);
   identity ignores spans.
6. **Example obligation (1)** (well-formedness of the entry tuple and outcome, preserved
   `&mut` slice lengths) is one obligation, `#d.example.1`; then one per `requires`
   (`.2` …), then the (negated) conjunction of the `ensures`. The run of the callee on an
   example does not re-check its `requires` at entry (obligation 2 covers them); its own
   `ensures` are checked at its returns as usual (the *actual* outcome against the contract).
7. **Harness preconditions.** `run_function` checks the callee's `requires` at entry under the
   pseudo-identity `<item>#entry.<class>.<n>`, which is not an obligation of the program.
8. **Lemma calls** check the lemma's `requires` at the call site and, for a lemma with a body,
   the instance of each `ensures` clause as `<lemma>#d.lemma.<n>`. An axiom's conclusions and
   `assume` statements are not evaluated (they are assumptions, not checks).
9. **`assert forall` with ranged binders** is executed per instance in the ranges (guard,
   then the proof steps, then the conclusion) and reported as one check `assert.1`; a typed
   binder makes it unknown. Typed quantifier binders are always unknown, also over finite
   types (ch. 05 §8: "unbounded quantifiers are uncheckable").
10. **Ghost `if`/`match` on an unknown condition** enters no branch (counted in
    `CheckStats::unexplored_ghost_branches`).
11. **Measures** are evaluated at every pre-head state; the descent check (strict
    lexicographic decrease with the decreasing component non-negative, ch. 02 §3.2) is made
    at every back edge against the previous pre-head state, and at every self-recursive call
    against the caller's entry measure.
12. **Constants raise no obligation** (`ConstDef` doc). `check_constants` re-evaluates each
    literal tree, deciding the refinement predicate of each `Coerce` leaf, and checks `wf` at
    the declared type; a failure is a `ConstantInconsistency` ("front end admitted a constant
    that violates its type"), an undecidable check is listed in `undecided`. No
    `#d.refinement.<n>` identities are produced for constants.
13. **Spec-function `requires`** are well-definedness conditions: a false one at a call is a
    domain violation of the enclosing check, never a truth value.

14. **Loops whose head never completes normally** (empty body, condition `false`): the
    pre-head checks (`invariant_entry`, the measure) are made once, then the head runs and
    returns or faults; the condition is never read.

## Requests

None.
