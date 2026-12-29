# Linked CRC64 machine proofs

The [schedule pass](src/schedule.mkt) partitions the little-endian ARM64
function into the two wide loops, their shorter merges and absorption
steps, and the final reductions. It checks every incoming edge against the
allowed cutpoints. The [proof generator](src/theory.mkt) binds the actual
instruction words to Lean transition theorems and records each theorem in
the axiom audit. The [receipt generator](src/main.mkt) checks that the
ranges and the independent entry and tail trace cover the entire function.

Run from the repository root with the standard library from this checkout.

```sh
sh formal/native/crc64_machine/test.sh
CRC64_MACHINE_CHECK_LEAN=1 sh formal/native/crc64_machine/test.sh
python3 -B formal/native/crc64_edges.py --image "$library" --mutations --proof-dir "$work/copy"
python3 -B formal/native/crc64_edges.py --image "$benchmark" --symbol _mk_crc64_update \
    --mutations --proof-dir "$work/update"
```

The first command compares the layout, receipt and both Lean programs for
each fixture. It also rejects 22 changes to span coverage, machine code,
ABI and metadata. The second command requires the built Lean dependencies
in `formal/lean`. It runs Lean and `leanchecker` and checks that changing a
coefficient invalidates the corresponding execution theorem.

The linked-image commands run the [independent symbolic CPU](../crc64_edges.py)
on that image. This observer checks the scalar instructions and live
registers across the vector cutpoints. It supplies the actual entry and
tail word offsets and runs the scalar negative controls. The host compiles
the generated statements, checks their dependencies and replays the object
before publishing a receipt. The fixture alone exercises the generator
with previously recorded observations.

| Image | Function | Words | Scalar words | Controls |
| --- | --- | ---: | ---: | ---: |
| [Library](../release/link_marks/crc.hex) | `_mk_crc64_xz_copy` | 984 | 329 | 47 |
| [String benchmark](string.hex) | `_mk_crc64_update` | 974 | 319 | 47 |

The linked image digests and entry and tail offsets are in
[copy-edges.json](copy-edges.json) and [string-edges.json](string-edges.json).
Both images have 38 kernel-checked changes and nine edge controls. The
proof assumes stable nonwrapping input, a disjoint writable destination
when copying, a valid disjoint stack and little-endian ARM64 with PMULL.

## Generator interface

The native checker accepts a function of at most 16,384 instruction words.

* `layout CODE` returns JSON arrays of wide strides, reductions and small
  groups. The host slices the original words at those half-open indices.
* `prove CODE OBSERVATIONS` and `controls CODE OBSERVATIONS` regenerate the
  layout and emit a one-line JSON receipt followed by `Crc64Image.lean`.
  Ordinary proofs require zero observed controls. Mutation replay requires
  eight or nine depending on the presence of the dynamic second load.
