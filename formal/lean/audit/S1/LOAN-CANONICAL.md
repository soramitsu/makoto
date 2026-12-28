# A decoded family of counters

The [nested release](LOAN-SPARSE.md) uses one particular inner loop.
Its first composition rule works on a tree of operations. The Core
reader groups adjacent instructions and associates sequences to the
right. In particular, a dispatch immediately after the increment joins
the preceding run. Requiring the original tree as the exact result of
that reader excludes such a program.

## From a fragment to a decoded body

[The new emitter](LoanCanonicalCode.lean) takes a continuation.
It handles an empty fragment, a borrowed dispatch, a nested loop,
an outer continue, sequencing and a choice on the remaining count.
It assigns new Boolean temporaries in source order. The theorem
`normalized` equates typed verification conditions for the abstract
tree and the grouped body at every layout, postcondition and state.
Run grouping can change the choice cursor and the required interpreter
fuel. The theorem compares the conditions. Execution uses the actual
decoded grouping.

[The syntax proof](LoanCanonicalSyntax.lean) produces Core statements
for each fragment. `consume` proves the result of reading them ahead of
any readable tail, with a sufficient syntax budget. [The layout proof](LoanCanonicalJoin.lean)
checks every test slot, including separate slots on both sides of a
branch. [The typed rule](LoanCanonicalTyped.lean) proves `Valid` and
then successful return, progress and completion from every reached
configuration. It needs the indicated slot layout, decoded shape,
service interface and scalar rules for entry, an iteration and return.

[The witness](LoanCanonicalWitness.lean) supplies a concrete
`Schema.Program` for every finite fragment. It replaces the counter
body and temporaries while retaining the service procedures.
`realizable` proves the result for all input bytes, four arbitrary
rows and legal schedules. [The unbounded family](LoanCanonicalInfinite.lean)
has exactly `n + 4` operations in the first run of the outer loop body,
for each natural number `n`. These decoded bodies are pairwise distinct.
The synthetic statements have placeholder sites and no proof
annotations. Their purpose is to witness the operational decoder
and typed conditions. They carry no production receipt claim.

## A third production release

[The source](LoanCanonical.mkt) calls dispatch after each increment,
then chooses between entering the inner loop and continuing the outer
loop. The compiled count has ten locals. The additional tests use slots
7, 8 and 9. The first run in the loop body has six operations. An
explicit empty fragment produces no statement. The proof checks this
shape against the release's 20,200 Core bytes.

The ordinary and locked native releases verified and matched with
Lean hidden and the evidence cache disabled. The release stayed at S0.
It proved 29 obligations with no open goals or assumptions. Its 29
evidence files contain 9,114 bytes. The [driver](loan_recognize.py)
checks the complete pinned archive and recomputes the receipt identities.
The [Makoto generator](loan_cases/src/receipts.mkt) derives proposition
types and proofs from the inventory. The
first 16 goals and definitions are identical to the earlier nested
release. The borrower proof applies those propositions to obtain
the service guarantee.

[The path proof](LoanCanonicalPaths.lean) derives all three scalar
rules from the live statements at positions 17 through 22 and 25
through 29. It instantiates the actual entry array, the step's
writeback, the additional dispatch and the two reachable exits.
Positions 23 and 24 refer to the inner continue. Reaching it would
require the same unchanged local to pass and fail the same positive
test. Both propositions are proved by that contradiction and are
excluded from the proof of execution.

[The release theorem](LoanCanonicalRelease.lean) checks the declared
count and step contracts and both loop annotations. It gives the
borrower guarantee, step behavior on its positive byte domain, and
count behavior on every byte and array. The count theorem checks
the decoded postcondition on the returned value. The private
procedures are called directly. The source `main` is empty.

The production verifier checks all serialized evidence. The Lean
argument for this third release uses independent arithmetic proofs
of the scalar statements. It trusts the checked inventory projection
and does not yet derive those propositions from the 29 new witness
payloads or regenerate arbitrary Ukehi goals. The execution model
retains the [structured control](LOAN-CONTROL.md) and service limits.
General refinement to the Rust interpreter remains open.

## Measurements

The replay adds 11 modules to 526 checked parents. The theorem audit
covers 250 declarations. A dependency walk from `Release.runs`
requires 33 dependencies, including the 11 live scalar proofs, and
excludes 11 alternatives, including both impossible-path proofs and
the earlier counter's execution conclusion. [Kernel controls](LoanCanonicalControls.lean)
reject the old grouping, reversed arms, an escaping jump, a shared
loan in place of an exclusive loan, exhausted syntax fuel, insufficient
temporary slots and an invalid step input.

The Rust interpreter ran 256 count calls and 255 valid step calls with
generated arrays. It performed 4,558,723 steps and 557,695 contract
checks. [The Lean VM](LoanCanonicalVM.lean) reproduced all 511 inputs,
scalar returns and 14,308 writeback bytes. Nine altered comparisons
were refused. Three source edits were rejected at a bound, a
precondition and a disjointness requirement. An altered evidence
file was rejected with `O0804`.

## Reproduction

Set `prior` to the extracted Sail qualification, `s` to the dispatch
qualification's `s1` directory, and `work` to a fresh scratch directory.
Use Python 3.12 and Kamotsu built from this checkout. The offline
comparison requires no Lean installation. Run
`sh formal/lean/audit/S1/loan_cases/check.sh --rust` from the repository
root to regenerate all three Core samples and check the 74 audit targets,
33 required dependencies and 11 exclusions.

```sh
x=formal/lean/audit/S1
run_canonical_audit() {
  python3.12 -OBS "$x/loan_recognize.py" --canonical --bundle "$prior/s1" --dispatch "$s" "$@"
}
run_canonical_audit --archive "$s/canonical"
```

With Lean and `leanchecker` 4.30.0 on `PATH`, recheck from source.
To reuse the previously checked [sparse proof](LOAN-SPARSE.md) tree,
add `--checked "$work/sparse"` to the replay. That mode matches every
reconstructed parent source and trusts the corresponding earlier object.

```sh
if [ "$(uname)" = Darwin ]; then ulimit -S -s 65520; fi
run_canonical_audit --work "$work/check" --jobs 2
cmp "$work/check/report.json" "$s/canonical/report.json"
cmp "$work/check/executions.jsonl" "$s/canonical/executions.jsonl"
```

For fresh production use the same frozen compiler and observer as
[the first counter](LOAN-MACHINE.md). Both executable digests are
checked before use. The Rust probe builds against locked offline
dependencies.

```sh
python3.12 -OBS "$x/loan_recognize.py" --canonical --produce "$work/production" \
  --kamotsu "$tools/kamotsu" --observer "$tools/observe"
cmp "$work/production/release.json" "$s/canonical/release.json"
cmp "$work/production/rust.json" "$s/canonical/rust.json"
run_canonical_audit --inputs "$work/production" --work "$work/repeat" --jobs 2
cmp "$work/repeat/report.json" "$s/canonical/report.json"
```

## Frame and schedule corollary

[The additional theorem](LoanCanonicalFrames.lean) applies the
[frame proof](LOAN-FRAME.md) to every decoded family member and the
third release. At every ordinary or traced execution prefix a changed
slot lies above zero and below the local count. For the release these
are slots 1 through 9. Each change has an executed block with a matching
destination. Slot 1 can only change through a call. The traced histories,
returned values, frames and final cursor agree across all legal schedules.
`strengthen` uses the ordinary and traced evaluators at a common sufficient
fuel to transfer the declared postcondition to the shared traced result.

Use Kamotsu built from this checkout to prepare the [assumption audit](loan_cases/src/stages.mkt).
This replay checked one additional module and 14 declarations against
575 earlier modules with matching sources. To compare its archived report
and recompile it from source, run the following in the same shell.
The checked-object mode accepts both the previous counter check and
the complete frame proof's object directory via repeated `--checked DIR`.

```sh
run_canonical_frames() {
  python3.12 -OBS "$x/loan_recognize.py" --frames --bundle "$prior/s1" --dispatch "$s" "$@"
}
run_canonical_frames --archive "$s/canonical-frames"
run_canonical_frames --work "$work/frame-check" --jobs 2
cmp "$work/frame-check/report.json" "$s/canonical-frames/report.json"
```
