# Sail allocator and guard checks

Use Kamotsu from this checkout. The portable test needs neither a model
build nor a retained archive.

```sh
d="$PWD/formal/native/reconciliation"
sh "$d/heap_guards/test.sh"
```

The [Makoto checker](src/main.mkt) reads little-endian allocation tables.
Each row needs a unique, live serial above the static roots, a nonempty
nonwrapping range and a valid GMP flag. To pin the inventory independently
of allocator addresses it sorts by numeric serial and hashes serial,
length and GMP flag. The replay still checks the actual addresses.

For the 96-step run the checker numbers guard rows by all nine words.
It retains callbacks, cut boundaries and both ends of every guard's
occurrences. For a repeated run it splits at the lower midpoint, intersects
the child intervals and assigns a stable number to each distinct node in
postorder. The [observer](../sail_heap_prefix.py) independently expands
the resulting dictionary and compares all events before generating Lean.

The shell test checks an exact wire example, malformed tables, swapped
children, mutation choices and diagnostics using synthetic data. To run
the 21 isolated-step controls and 12 entry controls against recordings,
use the [isolated step](../grouped-arm64.md#allocation-lifetimes-within-one-instruction)
and [entry](../heap-prefix.md#reproduction) commands. Makoto chooses
the edits using the recorded events and checks the observer's replay
diagnostics. The optional Lean runs still edit witnesses directly in
[HeapTransientControls](../HeapTransientControls.lean) and
[HeapPrefixControls](../HeapPrefixControls.lean).
