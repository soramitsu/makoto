# Linked object layout

Run the fixture with a current Kamotsu, jq and gzip. The last two
commands need the tools and the engine of [isa_checks](../isa_checks/README.md).

```sh
d=formal/native/reconciliation
sh "$d/object_layout/test.sh"
sh "$d/isa_checks/controls.sh" architecture "$Z3" "$work/tools"
sh "$d/isa_checks/controls.sh" relocated "$Z3" "$work/tools" "$work/engine"
```

The [runtime observer](../runtime_analysis/README.md) independently decodes
each instruction. The reader takes the runtime constants, the [safety
report](../isa_checks/README.md), a freshly computed image digest and a
list of memory operands. Each operand records its body, instruction
index, write flag and byte width. The [inventory comparison](src/inventory.mkt)
retains repeated operands, including both halves of a paired transfer.
The [footprint reader](src/objects.mkt) checks all 16 calls and folds
208 batch sites and 146 caller transfers into per-object byte ranges.

`queries INPUT` emits declarations, premises and ordered SMT-LIB checks.
Z3 checks the placement witness and each counterexample with a separate
push and pop. `report INPUT ANSWERS` reconstructs the same inventory and
requires an affirmative placement followed by unsatisfiable counterexamples.
The fixed image has 23 required separations. The sliding image has 33
and an additional counter and resolver check. Read-only objects may alias.
The contract assumes resident memory, the specified alignments and
exclusive access to private writable objects.

The offline fixture compares exact scripts and reports. Its compressed
input uses the adapter and closure observations from the safety fixture
and 208 modeled batch sites with separately decoded transfer widths and
directions. It yields 323 memory instructions, 147 loads and 207 stores.
The pinned image has a different inventory of 264 memory instructions,
170 loads and 184 stores. Replaying that inventory requires the original
image and the architecture stage of [the full replay](../README.md).
The two standalone control suites above exercise the solver and
instruction models without that image.
