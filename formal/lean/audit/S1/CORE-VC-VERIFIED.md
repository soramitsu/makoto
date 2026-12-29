# Executable S1 verifier for direct scalar receipts

[Published.total](CoreVCNativePublished.lean) takes one successful Boolean
check over a qualified arithmetic kernel, Core bytes, Ofuda bytes and
named evidence files. It proves existence of a decoded program and
correctness of every decoding. No caller-supplied statements, goal
inventory, expected digests, JSON trees or replay settings are needed.
The checker regenerates the verification conditions and proves every
one by checking its evidence.

A [separate identity check](CORE-VC-IDENTITY.md) takes the Prelude bytes
as one further input and recomputes the tagged hashes inside Lean.
The projection in this document can still be replayed independently.

The proof builds on two smaller interfaces.
[Verify.checked](CoreVCNativeReader.lean) starts from one Boolean result
for a packet. It proves that the Core octets determine a unique projected
program, that the regenerated statements agree with the packet and that
all regenerated obligations hold. The conclusion includes the execution
theorem for every eligible procedure in the selected table. No proof
of projection, inventory acceptance, term correspondence, receipt
certification or goal validity is a premise of this theorem.

[Auto.total](CoreVCNativeOutcomes.lean) also removes the choice of table
mode, ranking function and replay plans from the public inputs. With a
qualified arithmetic kernel, its sole premise is that [Auto.check](CoreVCNativeAuto.lean)
accepted the packet. The result quantifies over every decoded program,
eligible function and admitted argument list. Each call has one terminal
frame and return value, with the return range, postcondition, frame and
preservation guarantees of `Calls.Answer`. A separate existence result
ensures that the program itself decoded.

## Check a release

Use Lean 4.30.0 with its matching `leanchecker`, Python 3.12 and the
[direct receipt archive](CORE-VC-NATIVE.md#rebuild-the-archived-proofs-without-rust).
Set `bundle` to the extracted directory containing `s1/` and `cold/`.
Run from the matching source tree.

```sh
work=$(mktemp -d)
export KAMOTSU="${KAMOTSU:-kamotsu}"
python3.12 -OB "$bundle/check_results.py"
sh formal/lean/audit/S1/corevc_scalar.sh published \
  --bundle "$bundle" --jobs 4 --report "$work/published.json"
sh formal/lean/audit/S1/corevc_scalar.sh published \
  --bundle "$bundle" --check-report "$work/published.json"
```

The [package driver](corevc_scalar.sh) runs the complete
[automatic replay](corevc_scalar.sh) and [byte verifier replay](corevc_scalar.sh).
Each smaller replay can also run separately with the same arguments
and its own `automatic.json` or `verified.json` path.
Use a fresh path with `--report`. The offline `--check-report` checks
the pinned report hash, the upstream proof source hashes, verifier
sources and regenerated per-table proof text against the archive.
This checks identities without launching Lean. To repeat the proofs,
use the first invocation.

The byte verifier first rebuilds the 240 modules for
the four tables and compares the original source identities and reports
with `cold/direct.json`. It never loads object files from the archive.
It then compiles six additional shared proof modules and one generated
proof module per table. Every module is checked by Lean and `leanchecker`.
The generated proofs use the archived arithmetic replay results, with
the new computation proved to return the actual inputs to those results.
A separate [executable test](CoreVCNativeExercise.lean) runs the complete
Boolean check and alterations in the Lean interpreter. Its verdicts
are observations and do not enter the kernel proofs.

The automatic replay adds two shared proofs and four generated modules
to those 250 builds. Each generated `automatic` theorem proves
`Auto.check kernel packet = true` on the actual octets. To limit reduction
cost, the generator suggests literal intermediate declarations and
formulas. Lean checks that the automatic replay yields them and that
the regenerated rows match those used in the arithmetic proofs. The
`total` theorem specializes `Auto.total` to the decoded table.
The audit checks that the expected theorems exist and restricts dependencies
of every theorem declaration in the added proof modules to `propext`,
`Classical.choice` and `Quot.sound`.

The package replay adds three shared modules and one proof per table
for a total of 263 checks by Lean and `leanchecker`. The generated
`release_ok` proves acceptance by `Published.check` from the original
octets. The `release_correct` theorem then specializes `Published.total`
to the actual Core projection. The automatic and package replays use
the same dependency audit as the byte verifier.

## Package inputs and checks

1. [Decode the Ofuda ledger](CoreVCNativeLedger.lean) with the bounded
   printable ASCII reader and separately check its complete byte
   re-encoding. The reader rejects duplicate keys and suffixes. The
   selected schema requires the ordered field names, Ofuda version 1,
   edition 2027, stage S0, the fixed definition prelude identity,
   `makoto-linear/4`, matching kernel and tool build digests, and Ukehi
   rules 2. It requires empty assumption, divergence and intrinsic lists.
2. [Check the proof summary](CoreVCNativePackaging.lean). Each obligation
   must be proved, with empty assumption and dependency lists. Both the total
   and proved counts must match the number of evidence files. Open and
   assumed counts must be zero.
3. [Regenerate the program's goals](CoreVCNativePublished.lean). Match
   the full ordered list of obligation IDs and classes. Build statement
   lines directly from those goals. The earlier byte verifier also
   compares those lines with the archived production observation.
4. Select each evidence file by the lowercase hex key from its Ofuda
   digest. Check distinct keys and the complete set of supplied names.
   [File order](CoreVCNativePackaging.lean) cannot affect the verdict.
   Missing or additional files change the required count. Duplicate
   names fail even with different bytes.
5. Check each certificate against the base and per-goal digest from
   the ledger and the ID from the regenerated goal. The theorem
   `Published.sound` includes the resulting ordered payload identities,
   pairwise distinct bytes, the full goal validity result and execution
   correctness. No hash collision assumption is needed for this result.

The checker consumes a **projection** of the Ofuda. It reads digest
labels and compares them to the named files or certificate fields. In this replay the
outer driver recomputes tagged hashes to authenticate which Core
and evidence belong to this release. A different well-formed Core digest
in the ledger by itself need not fail the Lean projection. In that case
the theorem still concerns exactly the supplied Core and evidence bytes.

## Byte verifier inputs and checks

The packet contains Core octets, a rules number, the ordered lines of
each released statement, a replay base and the ordered pairs of expected
goal digest and certificate bytes. The verifier also takes the checked
arithmetic kernel, a table mode, budgets, declaration IDs and optional
stopping hints. The rank for calls is supplied with the mode. An
inappropriate rank can make regeneration fail. A successful check does
not assume that the given rank or early stop was correct.

1. [Read the octets](CoreVCNativeReader.lean) using the bounded
   `CoreJson` reader for the canonical ASCII subset. Require complete
   consumption. [Pack the same octets](CoreVCNativeBytes.lean) as
   length and little-endian value. The pair is injective even with
   trailing zeroes. Independently check the complete JSON
   re-encoding, then decode the Core schema.
2. [Regenerate the entire table](CoreVCNativeVerifier.lean) for the
   selected mode, including private procedures that are never called.
   Require rules 2, distinct obligation IDs, typed formulas and
   exact statement lines. The caller supplies no raw goals.
3. [Lower each goal](CoreVCNativeLower.lean) from binder positions to
   distinct numeric declaration IDs of the original sorts. This checks
   signed i128 literal bounds, numeric and Boolean equality, explicit
   `decide` and the ordered premise list. Successful lowering constructs
   a typed `Link` derivation. Every derivable term is recovered at its
   given depth with a unique tag and raw expression.
4. [Replay in order](CoreVCNativeJobs.lean) with no truncation of the
   goals, receipts or replay plans. The checker regenerates the direct
   affine branches and reads each canonical `makoto-linear/4` payload.
   The arithmetic proof still needs the executable embedded checker
   to accept each selected matrix. Repeated payloads, a false claim
   or an extra trailing space on a receipt cannot pass.
5. [Apply soundness](CoreVCNativeVerifier.lean) for
   [call-free procedures](CoreVCRelease.lean),
   [ranked calls](CoreVCCallStable.lean),
   [direct recursion](CoreVCRecTable.lean) or
   [sequential loops](CoreVCLoopTable.lean). These are separate modes.
   Each result quantifies over every admitted input to the procedures
   in its domain. An unchanged Core, mode and generation budget also
   prevent certification of a nontrivial permutation of the same payloads,
   even under different proposals.

## How automatic replay selects inputs

A top-level `While` selects the sequential loop mode. Otherwise the
direct-recursion mode handles ordinary calls and descending self calls.
The checker scans direct call targets, including both arms of conditionals.
It relaxes static heights once per function in the table. Self edges
are omitted from this estimate because the generator checks descent
separately. The scan and regeneration use depth 32. An invalid ordering,
a mutual cycle or an unsupported body cannot gain acceptance through
rank estimation. Calls in the loop fragment remain restricted.

Each regenerated goal gets fresh consecutive local IDs by binder position.
A canonical receipt supplies weights. Row and active-weight counts guide
budget selection. A single group with more than one row suggests a
candidate stopping point. The ordinary checker must still establish
the contradiction for each branch. These limits can reject otherwise
valid programs. They do not become hypotheses of the soundness theorem.

For procedure indices from 5 onward, excluding the designated entry,
the result covers every argument list satisfying `Admitted`. The call
semantics uses the [checked and direct interpreters](CoreVCRecOutcomes.lean).
The loop semantics uses the [parsed segment interpreter](CoreVCLoopOutcomes.lean).
Successful runs exist and all successful runs agree on both the final
frame and returned integer. Execution may need larger budgets than those
used to regenerate the goals.

## Concrete checks

| Table | Mode | Core octets | Ofuda octets | Receipts | Receipt octets |
| --- | --- | ---: | ---: | ---: | ---: |
| Minimum | Ranked calls | 6,574 | 4,049 | 4 | 1,101 |
| Distance | Ranked calls | 8,859 | 5,253 | 8 | 2,584 |
| Count | Sequential loop | 5,496 | 4,655 | 6 | 2,108 |
| Climb | Direct recursion | 6,751 | 4,925 | 7 | 2,497 |

The [package interpreter run](CoreVCNativeReleaseExercise.lean) checks
both filename orders and 33 changes per table. These include malformed
or extended ledgers, duplicate keys, changed profile, status, summary,
base, ID, class, digest, dependencies, extra or missing files, and
swapped payloads. The three interpreter runs together reject 256
mutations across the four tables.

The generated `accepts_packet` theorem checks the original Core byte
list and all evidence. Its proof includes equality between the actual
parser result and a candidate JSON tree. The tree is unnecessary when
running the checker. The `correct` theorem applies the general execution
result to that program. The existing [per-program conclusions](CORE-VC-NATIVE.md#direct-receipts-for-calls-loops-and-recursion)
describe the contracts and the specific all-input results.

The byte verifier interpreter run exercises 17 changes per table covering the Core suffix,
rules, statement order, replay base, omission, excess, duplication,
swapping, wrong digest, evidence suffix, plan counts, binder IDs and
exhausted budgets. [Separate Lean controls](CoreVCNativeControls.lean)
cover declaration aliasing, ill-typed claims and hypotheses, unsupported
syntax and both signed literal boundaries.

The [automatic interpreter run](CoreVCNativeAutoExercise.lean) rejects
14 changes per table, including missing Core or statements, a shortened
receipt, wrong rules, base, order, evidence count and changed suffixes.
It takes no replay advice. Both runs use the same reconstructed
[arithmetic kernel](../NativeProof/DirectAffineGoal.lean), whose structure
requires the matrix, addition, product and comparison function bodies.

## Remaining obligations

The proof uses the scalar projection and its interpreters. It does not
cover arbitrary combinations of calls and loops, nested loops, general
recursion, mutable references, destruction, effects, concurrency or other
native selectors. The empty entry point in these four programs does not
invoke the private procedures. These are procedure results.

The outer checker still binds the selected inputs to the source tree
and release, computes tagged hashes, authenticates the checker and
matches the production observer. Artifact metadata, code generation,
source paths, permissions and environmental assumptions are outside
the ledger projection. There is no proof of equivalence of the production
Rust frontend, Ukehi generator or verifier to the modeled algorithms.
The driver does not run a full production package verification or execute
archived machine code. The assurance stage remains S0.
