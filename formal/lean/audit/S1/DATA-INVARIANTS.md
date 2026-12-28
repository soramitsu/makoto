# Invariants and resumable execution

## Dynamic outcomes for arbitrary Core control

[DataRelations](DataRelations.lean) uses the
[17 statement forms](RawControl.lean) and the actual control step of
the decoded program. A relation supplies the dynamic state and an
answer to the current operation. It may branch over any type of data.
It can return an explicit failure or supply no answers. A switch counts
as a resumable event for the same control machine. This rule does not
assume the scheduler eventually selects a task again.

For a region of live control and data states, require all three facts.

1. At least one response exists at every state in the region.
2. Every allowed response succeeds. Its control step either continues
   in the region or returns with the required postcondition.
3. The initial state belongs to the region.

These conditions are necessary and sufficient for `Safe`. The proof
of necessity uses the region of reachable states. This is a logical
characterization. Computing a finite invariant for arbitrary
programs is a separate problem.

The proof `forBytes` uses a successful canonical decode and function
entry. Every resumable prefix reaches the same residual program under
both control representations. There is a completed continuation.
All completed continuations obey the postcondition and take at most
the initial control rank plus one transitions, including the prefix.
The bound depends on the configured step limit and the pending control
stack. An empty reply set or a possible failure invalidates the rule
even if another execution can return.

## Executable data

The theorem `concrete` derives the relational rule from the
[local verification conditions](DataInvariant.lean) for the
[deterministic data interpreter](RAW-DATA.md). The conditions check
each effect and its store shape, continued execution inside the
invariant or a closed return. They do not require a successful run
as input. `forInputs` applies to every argument list satisfying a
chosen precondition when initialization and these local conditions
hold. [The example](DataInstance.lean) discharges them for a two-box
function with distinct arbitrary identities and arbitrary Boolean
contents. It proves the logical order of retirement and refutes the
opposite order. This example starts with a hand-built Lean program.

[DataPrefix](DataPrefix.lean) also works without the local conditions.
From a typed initial store with distinct owners it proves conservation
at every live cut. A successful tentative effect before the next
control check preserves all owners, counting the tentative result.
A rejected execution identifies a live cut, site, tick count and
the local failure or exhaustion of evaluator fuel. No rollback of a
physical Rust failure is inferred.

[DataSafe](DataSafe.lean) combines both arguments. A live cut can
resume with the remaining rank plus one unit of evaluator fuel.
Under the rule the only possible rejection is insufficient evaluator
fuel. Program step or depth exhaustion would violate the rule.

The production S1 boundary still includes the relation between Rust
validation, Ukehi obligations and these verification conditions.
Relating calls, loans, intrinsics and concurrent execution to all
the actual Rust responses is open. The [task proof](COOPERATIVE-TASKS.md)
has its own scheduler and shared-answer assumptions.

## Reproduction

Run the [driver](data_prefix.sh) from the repository root with Kamotsu built
from this checkout. The pinned report uses the Lean sources from `75826d8b`.
The current versions of `SchemaSyntax`, `Schema` and `DataInstance` have
different hashes. Use `--sources` to select the matching source tree while
running the current [Makoto checks](data_cases/src/main.mkt). A fresh
replay needs Lean 4.30.0 and `leanchecker` on the tool path.

```sh
work=$(mktemp -d)
x=formal/lean/audit/S1
git archive 75826d8b formal/lean/audit formal/native/windows/CoreBytes.lean | tar -x -C "$work"
sh "$x/data_prefix.sh" --sources "$work/$x" --work "$work/proof" --jobs 2
sh "$x/data_prefix.sh" --sources "$work/$x" --archive "$work/proof"
```

The fresh run checks 25 modules and audits 105 theorem declarations
in the five new modules. It requires proof failures for a double drop,
a reversed retirement list and a rule accepting a failed response.
The archive check validates the source hashes, audit program and
recorded results without invoking Lean. Supply `--archive` with an existing
report directory to check the same pin. Passing `--checked DIR` on a fresh
run trusts the 20 existing parent objects after comparing their sources.
