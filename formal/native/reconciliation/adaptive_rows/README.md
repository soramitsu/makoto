# Adaptive fast rows

[Run the two-stage check](test.sh) with a Kamotsu built from this
checkout, gzip and jq. From the repository root run
`sh formal/native/reconciliation/adaptive_rows/test.sh`. To exercise
two already built binaries, append their paths, first `adaptive_rows`
and then `path_formulas`.

The [interpreter](src/main.mkt) starts at `record_room`, follows
`record_mixed` and the three pure helpers, and checks both arms of each
conditional. Each branch carries its reachability condition. Every
checked addition, subtraction and return must be safe on the paths
where it executes. Return values and the updated ledger merge in
reverse exit order. Independent syntax counts must match the distinct
executed sites of every function.

The [symbolic model](../batch_machine/src/batch_model.mkt) supplies 12 ledger words, the
eight row fields, the remaining count and the mixed-row flag. It exports
the expected status and next ledger using 65- and 129-bit arithmetic.
Both expressions share one input namespace. Under the five one-addition
headroom conditions the compiled row must return that status, update all
12 words on success, and preserve them on refusal. The enclosing loops
still have to establish the headroom and supply the correct row.

The command `adaptive_rows project PROFILE FUNCTIONS MODEL` takes the
Core function array and the model expression graph as JSON. Use
`controls` in place of `project` to also generate paired concrete
propositions for the original and changed implementations. Each pair
uses the same assignment. Only the changed program may yield a violation.
The interpreter allows 64 nested calls and blocks, 1,024 locals per
function, 16 MiB of Core JSON and 1 MiB for the model graph.

The compressed fixture contains the five compiled bodies for each of
six builds, their parameter modes and local counts, plus the independent
reference graph. Unused declarations, source spans and local metadata are
omitted. The archived and current compiler number the two predicate returns
and one adaptive priority return differently. The test exercises both
numberings. It compares [DIMACS](../path_formulas/README.md) digests with
the independent Python results, checks 33 concrete edits and rejects
16 malformed inputs. For the release and LRAT gates, use the
[archive commands](../README.md#adaptive-and-valid-first).
