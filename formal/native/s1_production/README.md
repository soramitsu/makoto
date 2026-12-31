# S1 production observations

From the repository root, use a frozen Kamotsu and the verified Makoto
seed at `target/toolchain/makoto-seed`. The [test](test.sh) builds a
private observer. Omit `--release` to run the observer, transcript
and replay plan checks without building the arithmetic release.

```sh
export KAMOTSU="$PWD/target/release/kamotsu"
bash formal/native/s1_production/test.sh --release
```

To share one observer between replays in the same checkout, run
`bash formal/lean/audit/S1/production.sh compile production "$out/observe" 1`
in a fresh output directory and set `S1_PRODUCTION_OBSERVER` to its
absolute path. Use `0` for the unoptimized build used by the direct
receipt checks. Each replay still observes its own source and checks
its own proof transcripts.

[The Makoto observer](../../lean/audit/S1/observers/production.mkt) reports Core, raw goals
and the emitted definitions. [The Makoto reader](src/observed.mkt) checks
canonical Core bytes, the domain-separated digest, rule version 2, the
expected definitions, unique obligation IDs, and each statement's identity
using the shipped prelude. It restricts the addition fixture to its arithmetic
vocabulary because the renderer inserts those propositions directly into Lean.
The [matrix](../../lean/audit/S1/render/matrix) compares the original order,
classes, binders, carriers and digest changes after a source edit.

[The release checker](src/release.mkt) requires cold witness counts and
replay under `makoto-linear/4`. Refusals must have exactly the requested
open IDs in order and a final release refusal. For successes it binds the
reported and verified artifacts to the actual executable and Ofuda files
and compares every obligation with its observed goal. The independent
[receipt reader](../../lean/audit/NativeProof/receipt_identity) also checks
the original statements, evidence and replay base.

[The process adapter](../../lean/audit/S1/production/operations.sh) hides
Lean and disables the evidence cache for each cold build and verification.
The second package starts with only the same sources, manifest and lock.
The adapter compares the entire published generation and the lock byte for
byte. The Windows pointer check also binds the reported generation to its
directory. The `--unreviewed` releases exercise proof replay without
asserting human approval. The [Lean audit](../../lean/audit/S1/README.md)
checks the generated proofs separately.

The [replay planner](src/replay_plan.mkt) merges the fixed modules and
conclusions with each fixture's checked rows. The [scheduler](src/lean_jobs.mkt)
checks Lean identifier syntax and uniqueness, derives local dependencies
from source imports and rejects cyclic batches. It writes imports and
assumption checks in the original order regardless of the build schedule.
The [audit command](../../lean/audit/S1/check.sh) invokes Lean and leanchecker
for each module in a temporary directory. The `--drops-only` scope tests
the Core validator and replays the resulting matrix and 50 conclusions.

The [CoreVC driver](../../lean/audit/S1/core_vc.sh) uses
[ordered observations](src/core_vc.mkt) for the scalar, width, loop, call
and recursion examples. The [nested loan audit](../../lean/audit/S1/nested_loans.sh)
and [borrow chain audit](../../lean/audit/S1/nested_loan/borrow_chain.sh)
also compare Core and inventory bytes with the independent
[loan observer](../../lean/audit/S1/nested_loan/observer).
The [borrow checker](src/borrow.mkt) collects the transitive Lean sources
and checks archived reports. The offline archive mode checks consistency
only. Use the live audit modes for release verification and Lean replay.
