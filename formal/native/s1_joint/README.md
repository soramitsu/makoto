# Combined scalar and nested-loan replay

The [LoanMachine driver](../../lean/audit/S1/LOAN-MACHINE.md#reproduction)
accepts either the original combined release and a pinned replay report,
or a request to regenerate the report with Lean 4.30.0. Use
`--mutations` to exercise all 27 independent file changes.

Run the helper tests from the repository root with a checkout-built
Kamotsu, Bash and jq.

```sh
bash formal/native/s1_joint/test.sh
```

The process adapter [host.sh](host.sh) calls the independent mixed and
ownership audits before combining their trees. A shared name requires
identical text. The reader selects exactly the imports of
`CoreVCMixedCaller`, `BorrowCertLinked` and `AxiomCheck`, then rejects
new modules that shadow parents or lie outside the final import closure.

[The release reader](src/machine.mkt) checks the combined Core and
Ofuda pins and every witness payload and filename. It constructs the
Lean source from the original Core bytes and the production tree
renderer. The [plan](templates/machine.json) lists the new modules,
audit targets, release inputs and expected interpreter outcomes.
The original publication remains pinned. A fresh report includes all
source digests, interpreter output, axiom audit and per-module replay
records. The offline mode reconstructs these inputs and checks the
pinned transcript without invoking Lean.

## Downstream proofs

The [stage host](stages.sh) invokes the independent Makoto readers for
the released inputs and their Lean projections. The [proof host](proof.sh)
performs process and file operations for source regeneration, Lean
checking and execution. The public commands are documented with each
proof, starting with the [counter](../../lean/audit/S1/LOAN-COUNTER.md)
and its [cold replay](../../lean/audit/S1/LOAN-COLD.md).

With `--harness FILE`, `capture` in [proof.sh](proof.sh) repeats the
recorded witness traces for `loan_counter_rebase.sh` and
`loan_lengths.sh`. It accepts only the recorded Rust test program with
SHA-256 1220c484…, pinned in
[observations.json](../../lean/audit/S1/nested_loan/observer/observations.json).
Its source revision is not recorded and it was not found in the repository
or its target directory. New records use
[observe.sh](../../../toolchain/nativeproof/observe/observe.sh).

The [recognizer](../../lean/audit/S1/LOAN-RECOGNIZE.md) joins the
canonical and cold parents only after checking their archived inputs.
For a [resumed run](../../lean/audit/S1/LOAN-REPLAY.md), the host
enumerates files without following directory links. The
[Makoto reader](src/resume.mkt) checks the exact file inventory,
source and object digests and Lean header. It passes regenerated sources
and independent import scans to the
[replay checker](../../lean/audit/S1/loan_cases/src/resumed.mkt).
Historical producer files are hashed as data.

The [receipt stages](../../lean/audit/S1/LOAN-LOOPS-RECEIPT.md) bind
both original Core inputs to their reports. The loop execution preserves
the order of the 30 generated edits. The issuance audit reconstructs
the released statements and witness traces before checking their
combination with the loop proof. Archive commands retain all original
pins. Fresh traces from another compiler cannot replace the signed
inputs to an archived comparison.
