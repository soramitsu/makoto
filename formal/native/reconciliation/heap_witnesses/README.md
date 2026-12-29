# Snapshot ordering and lifetime witnesses

Use Kamotsu from this checkout. The first command checks the exact
portable examples, packed evidence, report and emitted Lean text. The
second sends the generated examples through the actual snapshot decoder.

```sh
d="$PWD/formal/native/reconciliation"
sh "$d/heap_witnesses/test.sh"
sh "$d/heap_certificate.sh" --controls
```

Each snapshot has at most 32,768 rows of nine little-endian words.
The [Makoto packer](src/packed.mkt) preserves the entire row. It appends
the address rank, the index at that rank in address order, the serial
rank, the index in serial order and the preceding row for the same serial.
These five fields occupy 16 bits each. A new allocation gets zero as a
placeholder. The generated evidence is untrusted. The
[layout](../HeapLayout.lean) and [epoch](../HeapEpoch.lean) checks
independently check the ordering, identities and transitions.

The [timeline generator](src/stamps.mkt) preserves each row, checks
persistent allocations and lifetime overlaps, then writes balanced Lean
lookup expressions with at most 64 records per leaf. The
[proof input reader](src/inputs.mkt) selects the source modules and
the exact declarations to check. In first-step mode it uses
`std::file_snapshot::prefix` to read 280 boot bytes and 37 instruction
bytes. Epoch mode additionally compares the isolated monitor report and
the recorded allocator callbacks. The [host](qualify.sh) runs Lean and
leanchecker in a fresh directory, then sends each log to `batch_adapter`
for the same dependency checks used by the grouped proofs.

The portable fixtures include a three-snapshot timeline, a resize
at the same address and an isolated first instruction. The independent
reader must reject 49 edits to the clock, wire format, roots, storage
ranges, lifetimes, boot and packet inputs. Set `MAKOTO_TEST_HEAP_LEAN`
and `MAKOTO_TEST_LEAN_BIN` to run the twelve direct kernel examples as
well. Set `MAKOTO_TEST_EPOCH_RUN` to check the retained isolated epoch
and its 93 theorem reports using the [storage audit](../grouped-arm64.md).
