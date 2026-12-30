# Branch operand archives

Run `sh formal/native/reconciliation/branch_archive/test.sh` with
[`MAKOTO_DRIVER` set](../branch_terms/README.md), or pass a compiled checker as the
first argument. The portable test checks the replay profiles, module
graph, cache staging order, ten edits to evidence and 38 refusals.

[branch_operands.sh](../branch_operands.sh) binds the [native archive
reader](src/main.mkt) and the [theorem reader](../operand_checks/README.md).
See the [replay commands](../branch-operands.md#reproduce). Set
`BRANCH_ARCHIVE`, `BRANCH_TERMS`, `SAIL_SNAPSHOT`, `OPERAND_CHECKS` and
`BODY_EXECUTION` to reuse local checked executables. Kamotsu builds the
last one and the self-hosted driver builds the others. The launcher needs
jq, Z3 and the chosen Python environment. It expects complete option names
and rejects duplicate options.

The archive reader assembles two generated Lean modules and three local
proofs, verifies pinned bytes and local sources, and checks the complete
module set against the actual import closure. Only the previous
`MemoryCallsControls` module may be unreachable. `--halt` adds one module,
`--prefixes` adds another and `--arbitrary` adds two more. Each profile
includes its predecessors. The theorem reader checks each enabled group
before publication. Fresh and edited inputs use [the independent Z3
observer](../body_execution/README.md) for both source languages. The
[operand reader](../branch_terms/README.md) checks its raw observations.

The [prior replay observer](../branch_helpers.py) also serves regenerated
projection proofs. A warm replay compares source bytes and checks for a
nonempty regular object for each of the 827 prior modules. It links only
those names into a private Lean search path. This assumes an already
trusted cache. Source equality does not establish object provenance.

## Qualification limits

The comparison exercised the five Sail instruction bodies and their
counterparts in a reconstructed C model on a synthetic 116-site schedule.
All five C definitions also matched the pinned snapshot byte for byte.
Both observers produced the same 32,422 source bytes
and input metadata across 111 requests, 196 paths per side and 20 GCS
queries. They agreed on 12 symbolic expressions, eight GCS examples, ten
archive changes and all 27 active GCS rejections. Twelve invalid command
lines failed in both launchers.

Private test pins, a synthetic prior graph and fixture reports exercised
the five-module, halt, prefixes, arbitrary and fresh outputs. The full
archive and prior replay were unavailable. Production pins rejected the
synthetic data. Lean 4.30.0 and leanchecker separately checked eleven
ordered test modules, matched every log and rejected a false theorem.
A staging test checked the additional 47 names in the regenerated
proof schedule. Full checks of the historical closures require the
original correspondence and model.
