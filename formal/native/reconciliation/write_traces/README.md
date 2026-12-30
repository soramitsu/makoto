# Guarded writes and decoder selectors

Use `kamotsu` and `makotoc` built from this checkout. The packet readers
authenticate the original Arm source, generated C and parent proofs.
They send compact, ASCII-escaped JSON arrays to this package. A successful
run writes the complete result on stdout. A failed run writes a diagnostic
to stderr and publishes no partial table.

`project` checks common entry gates and the complementary guards needed
for single, double and triple initialization. It also lists the required
value replies. `contracts` lists replies without stripping a gate. The
host sorts decoded names and checks call-site prerequisites against the
independently parsed paths.

The [consumer reader](src/consumers.mkt) uses two passes. `consumers`
follows references in each scalar operand back to the source assignments.
A cycle or an unresolved name on a visited path stops the check.
`prefixes` finds the first consuming C instruction and matches its visible
writes against every source read. Four `scale` copies used in comparisons
must be checked before the fifth supplies the value. A `wback` read
by `tagchecked` must precede the second assignment.

`inventory` [numbers traces](src/bindings.mkt) in first-use order and
returns separate direct and local bindings, elisions and enum initializers.
`feature`, `runtime`, `constraints` and `defaults` check the FP16 premise,
zero initialization, source and C enum order, and generated default values.
`edits` prepares six altered decoder bodies for independent replay.

`writes`, `terms` and `paths` share a postorder expression table. Each
result starts with one JSON line containing expressions in identifier
order, then the Lean declarations. `symbolic` inlines the expressions
with the field binders supplied by the arithmetic audit. `selectors`
returns program indices and the Lean module in sealed order. Its keys
include both trees, the mode and the size trace. A decoder's global
offset belongs to its inventory entry.

`ranges` reads the traces, argument bindings and shared expression
table from `writes`. It enumerates initial and later alternatives,
finds arithmetic even inside widths and guards, and emits one range
lemma per selected expression. Its first output line contains the
statistics, product tables and signed shift locations. The driver
reads the C lines at those locations. `range-source` checks the
three calls and the pinned runtime implementation. See the
[integer range audit](../execution-write-arithmetic.md) for the
archive commands and assumptions.

From the repository root, use jq with exact integer literals and SHA-256
support from `shasum`. The second command also requires Lean 4.30.0 and
`leanchecker` on PATH.

```sh
r=formal/native/reconciliation
sh "$r/write_traces/test.sh"
WRITE_CHECK_LEAN=1 sh "$r/write_traces/test.sh"
```

The fixture includes 3,386 guarded histories, 274 traces, 3,909 paths,
7,348 early events, 75 checks, 1,769 selector entries and 9,095 calls.
The SHA-256 values were computed from the original independent generators,
including their expression ordering and all emitted Lean bytes. The
symbolic strings use UTF-8 JSON. The test checks 13 trace refusals,
17 arithmetic mutations and 16 consumer, binding and input edits. It can
replay 118 declarations in ten modules. It uses generated inputs. To
authenticate a particular release use the archived inputs and commands
in [execution writes](../execution-writes.md),
[terminal selectors](../inner-lengths.md) and [early paths](../inner-paths.md).
