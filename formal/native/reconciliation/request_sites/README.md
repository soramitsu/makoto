# Early helper requests

`request_sites select` pairs the helper events of each decoder with the
corresponding source and C calls. It checks both line numbers, the helper
name and the local ordinal, including non-helper events in the numbering.
There must be exactly 88 distinct requests and 196 arguments. An extra
zero-argument request fails here even before Lean checks the list length.

The [predicate reader](../predicate_terms/README.md) checks each pair of
expressions at the corresponding source and C locations. The
[packet runner](../operand_proofs.sh) obtains shared expression
definitions from [write_traces](../write_traces). The `render` command
resolves every argument to one of those definitions and emits the counts
and `RequestRows.lean`. The import list, false claims and expected packet
digest live in [the stage table](../operand_audit/stages.json).

From the repository root run
`sh formal/native/reconciliation/request_sites/test.sh` with a checkout
build of Kamotsu on PATH. The synthetic corpus covers 3,909 decoders,
including 86 with requests. It checks the serialized requests, full Lean
source and 28 changes to locations, calls, arguments and term bindings.
For the pinned inputs use the [inner replay](../inner-paths.md) through
`check_inner requests`. That command invokes
`operand_proofs.sh --run-requests` and checks the generated module with
Lean and the independent replay checker.
