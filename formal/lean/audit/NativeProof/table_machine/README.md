# Paired evaluation of the direct C harness

From `formal/lean/audit/NativeProof`, use a Kamotsu built from this
checkout and the [exported history](../payload_trace/README.md).
The pinned object layout describes the Darwin fixture.

```sh
bash local_c_preservation.sh --history "$history"
bash local_c_preservation.sh --history "$history" --sanitize --reverse --reuse
bash table_machine/test.sh "$history"
```

The [driver](../local_c_preservation.sh) checks the plain and observed
translation units with Clang, then runs both compiled binaries. It
retains each process's own output bytes. The [layout reader](../object_layout/README.md)
checks the ABI in those units and selects the original declarations
reached by the [syntax pass](../table_syntax/README.md). The
[program reader](src/program.mkt) keeps the child order, declaration IDs,
type information, field offsets and source expressions of those trees.
Function names share an intern table so equivalent events have the same
labels across units.

The [interpreter](src/main.mkt) executes both trees independently.
It evaluates arguments left to right by default. `--reverse` changes
only their evaluation order. `--reuse` returns freed heap addresses
to the simulated allocator, keeping each lifetime's generation distinct
from its numeric address. `--sanitize` builds both live binaries with
ASan and UBSan. All four combinations in the test compare full reports
with digests measured using the previous independent interpreter.

Public events retain their ordered operands, results, object bytes and
pointer identities. Additional observer reads are counted by function.
The interpreter requires byte-for-byte agreement of the public event
logs and checks live public objects, initialization masks, pointer slots
and original output. It also emits the five logical streams and the
ordered stream operations. The [stream reader](../simulated_streams/README.md)
checks the primitive sequence, line schedule, byte destinations and
independently regenerated indexes for each process. Addresses never
cross from the live program into the model.

The pinned run checks 1,043,050 public events, 71,091 extra program
reads (183,959 bytes), 137 displaced loads and 13,045 library calls.
Reuse exercises 32 recycled addresses. Each run requires 26 refusals,
including stale pointer slots after a copy, an incomplete overwrite,
a duplicate load and a changed increment that leave file bytes intact,
and a write through the actual lookup operand.

This is a bounded execution check of a fixed C subset. A single object
must be smaller than 65,536 bytes. Evaluation admits 256 nested nodes,
64 arguments per call and fewer than one million completed loop
iterations before the termination check. Unsupported syntax, exhausted
limits and unmodeled library calls fail the run. The checker models
successful allocations and I/O. The [source proof](../direct_controls/README.md)
checks its own Lean inputs directly from C source.
