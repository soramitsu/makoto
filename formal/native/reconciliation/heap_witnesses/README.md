# Snapshot ordering and lifetime witnesses

Use Kamotsu from this checkout. The first command checks the exact
portable examples, packed evidence, report and emitted Lean text. The
second sends the generated examples through the actual snapshot decoder.

```sh
d="$PWD/formal/native/reconciliation"
sh "$d/heap_witnesses/test.sh"
python3 -OB "$d/heap_certificate.py" --controls
```

Each snapshot has at most 32,768 rows of nine little-endian words.
The [Makoto packer](src/main.mkt) preserves the entire row. It appends
the address rank, the index at that rank in address order, the serial
rank, the index in serial order and the preceding row for the same serial.
These five fields occupy 16 bits each. A new allocation gets zero as a
placeholder. The generated evidence is untrusted. The
[layout](../HeapLayout.lean) and [epoch](../HeapEpoch.lean) checks
independently check the ordering, identities and transitions.

The portable fixtures include a three-snapshot timeline, a resize
at the same address and an isolated first instruction. The independent
reader must reject 49 edits to the clock, wire format, roots, storage
ranges, lifetimes, boot and packet inputs. Set `MAKOTO_TEST_HEAP_LEAN`
and `MAKOTO_TEST_LEAN_BIN` to run the twelve direct kernel examples as
well. Set `MAKOTO_TEST_EPOCH_RUN` to check the retained isolated epoch
and its 93 theorem reports using the [storage audit](../grouped-arm64.md).
