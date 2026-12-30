# Memory proof archives

Run `sh formal/native/reconciliation/memory_archive/test.sh` with the
Kamotsu from this checkout, or pass a compiled checker as the first
argument. The portable checks cover source ordering, exact receipt
bytes, profile and cache controls, the twelve edits and 31 refusals.
They use synthetic modules and the [report fixtures](../memory_reports/README.md).

Use [memory_calls.sh](../memory_calls.sh) with the [reproduction
commands](../memory-calls.md#reproduce) for archived or regenerated
evidence. The launcher uses jq and the selected Python environment.
Set `MEMORY_ARCHIVE` to reuse a local build of this checker. The CLI
requires full option names and rejects repeated options.

[The native reader](src/main.mkt) combines ten local Lean files with
four generated modules. It authenticates the raw archive bytes,
compares local proofs, rejects shadowing and checks for the direct
`ConditionCoverage` import before comparing the complete graph against
the independently reached modules. An older observer exposed a generic
dispatch error for that missing import. The explicit check restores
the diagnostic required by the existing control. Makoto also prepares
all twelve edits for the [report reader](../memory_reports/README.md),
checks the pinned report bytes and emits the original sorted JSON
receipts and indented console output.

[The symbolic observer](../memory_sources.py) supplies definitions,
projected terms and path counts using Z3. The [branch observer](../branch_helpers.py)
binds the prior trajectory readers, closure checks, Lean workers and
rejection observations. A cold replay checks 823 modules. A warm replay
rebuilds the 14 memory modules after verifying the prior reports.
`std::lean_cache::inspect` requires each prior source to match and each
object to be a regular, nonempty file. A match cannot establish which
source or toolchain produced an object. Only use a trusted local cache.

## Qualification limits

A synthetic 809-module prior graph, the generated 258,830-byte test
bundle and 48 report fixtures exercised source-only, cold, warm and
archived-control paths. The comparison used private fixture pins and
stand-ins for the unavailable prior reports and full Lean run. All
files and console summaries matched the previous driver. The control
comparison restored the missing-import diagnostic described above.
The production pins rejected both synthetic archives. A separate
Lean 4.30.0 run checked 14 ordered test modules through leanchecker,
matched each log and rejected a false theorem. Rechecking the full
retail proof requires the archived correspondence and original model.
