# Ownership, aggregate and mixed counter replay

Use Kamotsu built from this checkout. From the repository root, run
`bash formal/native/s1_counter_proof/test.sh` to exercise the small
source, report, census and argument-order controls. The script needs
Bash and jq. Pass a driver path as the first argument to reuse a build.

The launchers share [Lean process helpers](../../lean/audit/S1/proof_replay.sh)
and the same Makoto readers.

* [Combined](../../lean/audit/S1/COMBINED.md) checks OpenLoans,
  OpenBoxes, BoxAgreement and Combined in order. It binds generated
  samples to their releases, checks all 26 routed packages and verifies
  the extra 11 packages in the separate census.
* [Aggregate](../../lean/audit/S1/AGGREGATE.md) checks the ordered set
  of all 37 releases and their re-emitted declarations.
* [Counter execution](../../lean/audit/S1/COUNTER-EXECUTION.md) checks
  three mixed releases and the original set of 80 observed receipts.
* [Original goals](../../lean/audit/S1/COUNTER-GOALS.md) checks each
  regenerated declaration against the independent lowering and observer
  output. It emits `CounterOriginal.lean`, including the opposite-claim
  control, and checks the serialized proofs in Lean.
* [Unified dispatch](../../lean/audit/S1/UNIFIED.md) checks each release
  in the aggregate census, all four routes and the exact revised matrix
  sources. Every VM result is associated with its original package path
  before the report writer sorts object names.

`assemble` and `partition` enforce disjoint, reachable proof modules.
The [package service](../s1_package) resolves imports, stages files and
checks the replay transcript. The [counter reader](../s1_counter) reads
the production traces. The [matrix service](../s1_counter_matrix)
reconstructs the arithmetic independently from the emitted statements.
The proof driver compares the results only after both are available.

Archive mode binds the report to the pinned digest, regenerated inputs
and expected coverage without invoking Lean. A fresh run also rechecks
the inputs after Lean returns. Earlier objects supplied with
`--checked` are trusted only after matching their sources. For an
exported source tree, set `S1_HISTORICAL_SOURCE` as described in
[the matrix replay instructions](../../lean/audit/S1/COUNTER-MATRICES.md).
These historical files are digest inputs and are never executed.
