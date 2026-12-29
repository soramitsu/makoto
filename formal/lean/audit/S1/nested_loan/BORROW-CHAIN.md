# Ranked calls with nested loans

These audits extend [the two fixed programs](PROGRAM.md).
They connect a projection of every ordinary function in a Core program to
S1 verification conditions, a terminating S1 run and a separate interpreter.
They leave the production verifier, translation and proof profiles unchanged.

## Reproduce

Use a frozen checkout, Bash, jq, the locked offline Cargo dependencies,
Lean 4.30.0 and the matching `leanchecker`. Point `tool` at one immutable
release build of `kamotsu`. Build the [Makoto observer](observer/src/main.mkt)
with a current `kamotsu` and `makotoc` on the tool path. The observer is
separate from the executable under test. From the repository root run

```sh
set -eu
here=formal/lean/audit/S1/nested_loan
out="$(mktemp -d)"
mkdir "$out/s1"
export CARGO_TARGET_DIR="$out/observer-target"
export ELAN_TOOLCHAIN="$(cat formal/lean/lean-toolchain)"
mkdir "$out/observer"
sh "$here/observer/build.sh" "$out/observer"
export S1_LOAN_OBSERVER="$out/observer/target/debug/s1_loans"
export S1_PRODUCTION_DRIVER="$(sh "$here/../service_build.sh" s1_production "$out/driver")"
bash "$here/borrow_chain.sh" --jobs 4 --kamotsu "$tool" \
  --save "$out/s1/nested" --report "$out/borrow-chain.json"
bash "$here/borrow_chain.sh" --audit sequence --jobs 4 --kamotsu "$tool" \
  --save "$out/sequence" --report "$out/borrow-sequence.json"
cp "$out/sequence"/* "$out/s1/nested/"
bash "$here/borrow_chain.sh" --audit gate --jobs 4 --bundle "$out" \
  --kamotsu "$tool" --report "$out/borrow-gate.json"
bash "$here/borrow_chain.sh" --audit indices --kamotsu "$tool" \
  --save "$out/s1/nested-indices" --report "$out/borrow-indices.json"
```

The Makoto observer reads [the reviewed Core and inventory
hashes](observer/pins.json) and reconstructs each edited source, statement
digest, Lean tree and indexed Core projection. The [Makoto production
driver](../../../../native/s1_production/src/borrow.mkt) assembles the
modules, hashes the sources, checks the [proof inventory](observer/proofs.json)
and orders the reports by numeric index. The shell adapter invokes Rust,
Kamotsu, Lean and leanchecker. Each Makoto tool can also be built on
demand from this checkout in a private directory.
The commands without `--bundle` build the Rust observer in a private
temporary directory. The first three commands check the Core and ordered
obligation inventories, compile Lean in a clean directory and replay
the modules with `leanchecker`.
A fresh Lean module checks the transitive assumptions of the named
conclusions against the [assumption allowlist](../../NativeProof/AxiomCheck.lean).
The reports record the hashes of the proof sources, including the generated
modules. Choose fresh paths for reports and saved inputs.

The archived observations have the source, Core and inventory triples
in `$bundle/s1/nested` and `$bundle/s1/nested-indices`. To reproduce from
these files run

```sh
bash "$here/borrow_chain.sh" --jobs 4 --bundle "$bundle" \
  --kamotsu "$tool" --report "$out/replayed-chain.json"
bash "$here/borrow_chain.sh" --audit sequence --jobs 4 --bundle "$bundle" \
  --kamotsu "$tool" --report "$out/replayed-sequence.json"
bash "$here/borrow_chain.sh" --audit gate --jobs 4 --bundle "$bundle" \
  --kamotsu "$tool" --report "$out/replayed-gate.json"
bash "$here/borrow_chain.sh" --audit indices --bundle "$bundle" \
  --kamotsu "$tool" --report "$out/replayed-indices.json"
```

For a quick offline check of the published archive, use the same frozen
proof sources. With both prebuilt Makoto tools from above, the following
commands need no compiler build, Lean or network. The second command
uses `jq` and `shasum` to exercise refusal controls on disposable inputs.

```sh
bash "$here/borrow_chain.sh" --audit archive --bundle "$bundle"
sh "$here/observer/check.sh" "$bundle"
```

[The offline checker](observer/src/archive.mkt) regenerates the observed Lean
modules, the statement template and the complete list of conclusions.
It checks every source hash against the recorded manifest, recomputes
the inventory matches and checks the archived native verdicts and logs.
It checks consistency only. Replaying Lean or native proof bytes still
requires the corresponding commands above. The default compiler digest
is the archived one. Use `--compiler-sha256` for a different frozen build
of the same reporting format. The historical checker requires the full
open reason on the six failing index selectors. A compiler reporting just
`no bounded linear refutation` produces a different report. Use
`--audit indices` for a fresh measurement. Keep both outcomes separate
when comparing current coverage to a historical packet.

| Report | Lean modules including dependencies | General conclusions | Example conclusions |
| --- | ---: | ---: | ---: |
| `borrow-chain.json` | 60 | 52 | 51 |
| `borrow-sequence.json` | 62 | 18 | 13 |
| `borrow-gate.json` | 69 | 5 | 14 |

`borrow_chain.sh` can read a five-case archive by adding
`--dispatch "$other/s1/nested"` for the two new triples. Omitting
`--kamotsu` skips the native release tests on the three Lean audits.
`--audit indices` measures native coverage and requires the executable.
The audits import overlapping dependencies. Their module counts should
be kept separate.

## Proof boundary

[BorrowTypes](BorrowTypes.lean) checks field positions, sequence element
types and terminal slices using the actual nominal declaration table.
[BorrowLocals](BorrowLocals.lean) checks bounds, ranges, scalar loads and
assignments. Every checked step preserves typing, array lengths of occupied
slots and shared formals. [BorrowBind](BorrowBind.lean) reconstructs each
formal independently by looking up its argument in the original frame.
It proves agreement with the adapter's ordered staging, including consumption
of whole slots. [BorrowRestore](BorrowRestore.lean) derives write-back from
the typed return and the callee's obligations to its own formals. A shared
formal is unchanged. An array returned through a loan has the original
length. Every permutation of the loan list restores the same frame.

The [first projection](BorrowCore.lean) accepts a list of local operations and
at most one ordinary call before the unit return in each function. It
admits chains of arbitrary finite depth under a decreasing rank.
[BorrowChain.pass](BorrowChain.lean) only checks the inputs, including the
projected arguments at the next frame. It never computes a callee return.
The intermediate program in [BorrowProgram](BorrowProgram.lean) restricts its
domain by this test. The `discharged` theorem removes that restriction under
`Covers`. The final domain `Starts` requires typed live parameters, vacant
other slots and the supported positive-length requirements.

The [second projection](BorrowSequenceCore.lean) handles any finite
alternation of local operations and ordinary calls before a unit return.
Its [program precondition](BorrowSequenceWP.lean) uses `Starts` directly.
For each call, the conditions require checked arguments, a decreasing
rank, permission to reborrow and the callee's input requirements.
The remaining instructions must be safe for every state predicted by a
canonical evaluation and restoration. No successful restoration is assumed.
For an arbitrary callee post-state, `wpBlock` derives the typed restoration
and proves that it satisfies this prediction. The continuation then runs
on the restored frame. Coverage is required separately for every callee.

In each projection, `fromBytes` uses uniqueness of the canonical Core
decoding. Given the projection and coverage, it proves `AllGoals`,
`S1.Correct` and the execution result on every legal frame. The interpreter
uses `Regions.Core.run`, `Mixed.prepare` and `Mixed.finish`. It has no
admission tests. Its result agrees with every completed S1 return, including
when the interpreter uses a shorter sufficient budget. An interrupted S1 run
can reach a cut. For the [sequence interpreter](BorrowSequence.lean), any
budget greater than the rank suffices and the restoration order may vary
by function and call site.

## Emitted statements and executable checks

[BorrowSequenceGate](BorrowSequenceGate.lean) implements a Boolean check
of one invocation. It rejects a failed forecast even if no commands remain.
The theorem `accepts_iff` proves that acceptance on **all** legal frames
of **every** user function is equivalent to the logical coverage condition.
In the reverse direction it uses S1 totality to obtain a real callee result,
derives a return with the required type and ownership facts, and checks
the rest of the block on that frame. A failed forecast cannot make the
continuation hold vacuously in a covered program.

The [gate audit](observer/src/main.mkt) checks the two pinned Core and inventory
pairs from Series and Late and the declaration bytes. It recomputes the
rules-2 digests and compares all 16 statements. Only two differ. The
destination literal occurs in the conclusion of `main::relay#s7.bounds.1`
and a premise of `main::relay#s8.bounds.1`. The generator abstracts these
two occurrences to one natural-number parameter `k`. Lean checks by
reduction that the original conjunctions equal the template at 1 and 6.

[BorrowIndexClaims](BorrowIndexClaims.lean) proves the conjunction iff
`k < 6`. Necessity uses all the premises of the first
affected statement on a concrete pair of zero rows, including the two
callee replies and the intervening writes.
[BorrowIndex](BorrowIndex.lean) checks every legal frame of the projected
program for all six in-range positions. It exhibits an interpreter failure
on a legal frame for any larger index.
[BorrowIndexLinks](BorrowIndexLinks.lean) proves that the conjunction,
universal Boolean acceptance, `AllGoals` and the whole execution guarantee
are equivalent for every `k` in this family. For Series and Late this is
linked to the observed canonical Core bytes. The proof covers the
parameterized graph and statement template. The compiler's source parser,
Ukehi generator and native witness checker are outside this theorem.

The [index audit](observer/src/main.mkt) tests 12 actual programs at indices
0 through 7, 10, 255, 65536 and 18446744073709551615. It reconstructs the
exact expected Core bytes, including shifted source spans. It compares
the raw binders, carriers, hypotheses, conclusions, classes, statement
spellings and rules-2 digests at all 192 positions. It checks them against `kamotsu proof-coverage` with Lean and caching disabled. Six
programs replayed all 16 obligations. The other six replayed 15 each,
leaving only `main::relay#s7.bounds.1` open. The two field-slice
preconditions used their specialized evidence profile in all 12 runs.
Replaying the archive produced an identical JSON report. The additional
ten observations are compiler and verifier tests. Only Series and Late
have canonical byte links in the parameterized proof.

## Checked programs

All rows use original Core bytes. The Lean proofs discharge the universal
conditions for every user function of each positive program. The other
programs have a legal entry frame on which the interpreter cannot return.
The links prove the negation of `AllGoals` for the corresponding projection.

| Program | Native result | Lean result |
| --- | --- | --- |
| Baseline | 6 of 6 | All legal frames, including empty helper slices |
| Copy | 10 of 10 | All legal frames with the two helper preconditions |
| Dispatch | 13 of 13 | Four active frames and disjoint mutable and shared array elements |
| Series | 16 of 16 | Two calls to fan with intermediate reads and writes and a final assignment |
| Overlap | Open `main::fan#s3.disjoint.1` | Conflicting element and slice |
| PastEnd | Open `main::fan#s1.bounds.1` | Array index 6 |
| Empty | Open `main::fan#s3.precondition.1` | Empty destination slice |
| Conflict | Open `main::dispatch#s2.disjoint.1` | Shared and mutable reference to the same element |
| Late | Open `main::relay#s7.bounds.1` | Invalid index after the second call |

The [dispatch proof](BorrowDispatch.lean) preserves the first pair exactly.
The [sequence proof](BorrowSequenceDemo.lean) also computes the final
values of the second pair for all four input rows. It checks every allowed
restoration order with a budget of four. Its left row receives the first
pair's right flag at byte 0, 8 at byte 2 and 9 at the flag. Its right row
receives the same source flag at byte 0, 8 at byte 1 and 9 at the flag.
The other bytes retain their inputs. Additional [controls](BorrowControls.lean)
exercise a moved vector and reject moving a borrowed slot, mutating a
shared reference, a type mismatch and a changed slice length.

The native checks use an empty tool path and disabled evidence cache.
Each positive release has zero assumptions, independently verified
receipts and a byte-identical locked rebuild. Each negative release fails
on the stated goal and emits no release.
The statement equivalence for the index family uses the logical contents
of the goals. It does not interpret the native proof bytes.

## Remaining work

The general theorem still requires coverage for every legal frame.
The statement equivalence is specific to the final-index family. Other
examples discharge coverage using their particular decoded bodies.
The supported fragment excludes branches, loops, recursive calls, effects,
ghost parameters, non-unit results, nontrivial postconditions, field
moves and destructors. Source elaboration, the general Core semantics,
Ukehi generation and machine-code execution each need their own refinement
proof. The model treats frames as values and establishes ownership facts
at call boundaries. It does not model the lifetime of an arbitrary heap
allocation or escaping references.
