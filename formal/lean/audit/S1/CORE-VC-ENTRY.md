# Scalar execution from the released entry point

[Entry.total](CoreVCEntryRelease.lean) takes one successful check of
a qualified arithmetic kernel, Prelude octets, the original Core and
Ofuda octets and named certificate bytes. Every decoding of that Core
has an entry and a unique terminating execution under the entry semantics.
It also has the original all-input private procedure correctness property.

## Scalar releases with observed arithmetic calls

[ScalarHost.entryTotal](ScalarHostEntry.lean) proves the same entry
conclusion for the original scan from direct verifier observations.
[ScalarHost.structuredTotal](ScalarHostStructured.lean) handles a
[structured main](CORE-VC-MIXED.md#which-entry-is-checked) that contributes
its own obligations. It includes arithmetic, conditionals, ranked loops
and calls with preconditions. It preserves the ordered call history
and the all-procedure result.

The [package check](ScalarHostRelease.lean) takes Core, Ofuda, Prelude
and named witness bytes. It parses both documents, checks their original
encodings, generates the goals, attaches evidence by name and verifies
the package identities. It checks a rules-2 inventory and a single
`main::main` entry. Every goal and receipt must have a matching
[verified observation](ScalarHostSeries.lean).

The [comparison](ScalarHostBoundary.lean) allows the verifier to use its
own decoder, writer, syntax type and generator. On each consumed receipt
it must agree on the decoded certificate, original canonical bytes and
ordered matrices. The [direct protocol](ScalarHostVerifier.lean)
checks the selector, identity, weights and branch count. Every paired
matrix and weight vector must have an accepting host observation.
No answer on an unrelated matrix is needed.

The [arithmetic connection](ScalarHostMatrices.lean) uses the reviewed
entry signature and erased kernel equations, together with the
[storage history premise](FrameSlotHistory.lean). It derives a common
sufficient Core replay budget across the observations. The proof can
increase the arithmetic allowance of a replay plan while keeping its
declaration IDs, branch hints, syntax depth and translation fuel fixed.
It proves correctness without asserting that the original 4,096 or
8,192 estimate always suffices.

A second [release proof](frame_raw_release.lean.inc) executes all
regenerated requests on the pinned source-value driver. Successful
execution determines the host relation and proves its histories.
For both entry routes the only premise is that the run on the supplied
package succeeds. The [replay instructions](FRAME-REPLAY.md#executing-a-scalar-release)
also give a comparison against the interpreter on a fresh release.

Use the [scalar host replay](scalar_host.sh) with Kamotsu, Lean 4.30.0
and `leanchecker` from the repository root. The general proof needs
no release archive. To reuse checked prerequisites from a previous
run, append `--checked "$previous/lean"`. The launcher compares each
source with its freshly collected copy and always rebuilds all nine
scalar host modules.

```sh
work=$(mktemp -d)
KAMOTSU="$PWD/target/makoto/bin/kamotsu" bash formal/lean/audit/S1/scalar_host.sh \
  --work "$work/host" --jobs 2
```

The [controls](ScalarHostControls.lean) check exact host words for
negative coefficients, skipped weights and all-zero weights. Swapped
vectors of unequal lengths, missing and trailing vectors, false verdicts and interpreter
errors cannot supply the required observations.

The remaining proof must connect actual acceptance by the verifier to these
comparisons and histories, including the outer package fields, goal
regeneration and ordered callback inputs. The result covers direct
receipts in these two scalar languages. Other selectors and arbitrary
Core programs remain open.

## What runs

The [entry reader](CoreVCEntry.lean) consumes the entire body, including
the final unit return. It accepts direct value calls, copies into fresh
locals and the final return. A call may pass literal integers, flags
or previously initialized values. The caller has no parameters, mutable
storage, contracts or effects. The release must select exactly
`main::main`. Calls cannot target builtins, the entry or a function
with preconditions. Callee argument slots must have the supplied types.
Return values have to fit the target slots. Ordinary private bodies keep
their existing semantics, including the checked loops or recursive calls
of the [scalar audit](CORE-VC-IDENTITY.md).

The entry scan tracks initialized slot numbers without executing any
callee. Its proof constructs well-typed callee frames and derives
admission for each invocation. Execution reads values from the actual
caller frame and uses `Auto.Runs` on the original program. It records
the target, concrete arguments, terminal callee frame and result at each
call. `Entry.complete` establishes a unique final caller frame and a
unique ordered trace. Every event satisfies `Calls.Answer`, including
the callee's postconditions and parameter preservation.

Only the [private verification condition generator](CoreVCEntryTable.lean)
sees an empty entry body and local list. Both the original unit entry
and the replacement fail the numeric procedure reader. The two numeric
interpreters on these tables coincide at **every** stack and block
budget. Transfer uses this equality, identical non-entry lookups and
the same loop classification. Neither the source identity check nor
entry execution uses replacement bytes.

## Reproduce

Use the original [direct receipt archive](CORE-VC-NATIVE.md#rebuild-the-archived-proofs-without-rust),
Python 3.12, Lean 4.30.0 and the matching `leanchecker`. Set `bundle` to
the extracted directory containing `s1` and `cold`. Run from the matching
source checkout.

```sh
work=$(mktemp -d)
export KAMOTSU="${KAMOTSU:-kamotsu}"
python3.12 -OB "$bundle/check_results.py"
nice -n 12 sh formal/lean/audit/S1/corevc_entry.sh \
  --bundle "$bundle" --jobs 2 --report "$work/entry.json"
sh formal/lean/audit/S1/corevc_entry.sh \
  --bundle "$bundle" --check-report "$work/entry.json"
```

The full replay rebuilds the 270 parent modules and then checks five
extension modules with Lean and `leanchecker`. For development against retained
parent objects, supply `--trusted-objects DIR --identity-report FILE`
alongside `--report`. This mode explicitly trusts the 212 source-matched
objects under `DIR/shared` and `DIR/loop`, after checking the pinned
parent report and reproducing its source bindings. The extension report
records the proofs, controls and the parent ledger. It does not attest
which build cache was used. The offline command validates the report
digest and all proof inputs without loading objects or invoking Lean.

The [fixture](entry_loop/main.mkt) adds two calls to the previous byte
counter. The [Core](entry_loop/core.json) and the [three changed Ofuda
fields](entry_loop/release-fields.json) come from that release. The driver
reconstructs the ledger from the archived loop release and the new source,
Core and code generation fields. It requires its complete canonical bytes to
match the observed ledger's SHA-256. All six evidence files are
byte-identical to the earlier loop release and are read from that archive.
For an optional native reproduction, add `--kamotsu PATH` pointing to
the matching executable with SHA-256
`397fa13b7835d1847ee53d1553a181b15cdf76d772ef35d3f4295d0febeae3c3`.
The driver rebuilds ordinary and locked temporary packages with Lean
outside the tool path, verifies each release and compares the result
with the fixture and archived evidence.

## Measured entry

The checker receives 6,510 Core bytes, 4,655 Ofuda bytes, the original
Prelude and the six named native proofs. The generated proof recomputes
the Core digest on the entire new program. The first 4,096 framed bytes
agree with the earlier digest computation by kernel reduction. The
remaining bytes include the new caller. The proof checks the full digest
against the new ledger. It also regenerates the complete private goal
list before applying the original receipt proofs in order.

[The concrete execution](CoreVCEntryExample.lean) derives the result of
`count(x)` for every unsigned byte from the loop postcondition and
parameter preservation. The entry calls it first with 9, then with 255.
Every terminating run has exactly those two return values and the same
two terminal callee frames. A run exists and the four caller slots hold
`[9, 9, 255, 255]` at its final unit return.

The [interpreter controls](CoreVCEntryExercise.lean) check both evidence
file orders, twelve changes to entry commands and four package changes.
One control changes the first argument from 9 to 8. It still passes
the command scan but fails the original release binding.

## Limits

The supported entry adds no arithmetic goals. Its static typing proof
is separate from the private procedure proof. Conditional entry blocks,
reference arguments, host calls, precondition-bearing entry calls and
caller arithmetic remain outside this extension. The private generator
still chooses a single mode per package. This result includes entry
calls to loop procedures. It does not extend the private loop generator
with arbitrary nested calls. The source frontend, deployed checker,
back end and machine execution remain external. The stage remains S0.
