# Bounded image readers

The host reads a private copy of the retained image as data. The Makoto
[image reader](../../image/src/main.mkt) selects unique text symbols by
name or suffix and rejects overlapping fixups. The [layout reader](src/layout.mkt)
checks file offsets, immutable constants, import addresses, lazy pointers
and dyld records against the same bytes.

The [push reader](src/push_paths.mkt) walks all five assessment outcomes,
with room and at each first full column. The [refill reader](src/refill.mkt)
reconstructs the word encodings and the receipt-relative writes. The
[bridge reader](src/bridge.mkt) verifies all 290 bounded caller words,
13 direct calls, 19 branches, the return and the trap. It checks the
adapter call target before normalizing the displacement and comparing
the pinned adapter and kernel digests. The
[release reader](src/lifetime.mkt) checks the destructor and the incoming
calls. Its output goes to the independent literal and execution checkers
in [acquire_words](../acquire_words/src/literals.mkt) and
[lifetime_words](../lifetime_words/src/machine.mkt).

Run these standalone checks with a Kamotsu built from this checkout.

```sh
audit=formal/native/reconciliation
sh "$audit/boundary_bindings/test.sh"
sh "$audit/reservation_words/test.sh"
sh "$audit/refill_words/test.sh"
sh "$audit/lifetime_words/test.sh"
sh "$audit/acquire_words/test.sh"
```

The [sparse map](fixtures/linked.hex) and [section index](fixtures/index.json)
represent the pinned instruction ranges and a modeled lazy-binding layout.
They exercise the stage readers without executing an archived binary.
For the bridge they cover the caller and its 61 directed edits. The
public `bridge_image.sh` command also requires both linked callees.
The fixture does not include a valid Mach-O header. Use the
[reproduction commands](../README.md#bounded-column-stores) with the
retained or freshly relinked project to check the image reader and
file identity as well.
