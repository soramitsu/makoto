# Read-only CRC64 calls

The [native projection](src/entry.mkt) checks 32 scalar path traces
from the [independent CPU](../../crc64_machine/src/edges.mkt). Short inputs must restore
the four saved registers. Long inputs must reach the vector initializer.
Each output bit has a packed row with a constant bit, 64 potential seed
bits and 128 possible input bits. The checker excludes a free seed and
all bits beyond the consumed prefix. It uses `std::bit_fields::column128`
to transpose those rows into the Lean evaluator's reverse byte order.

The [schedule and suffix checker](src/main.mkt) reads the linked machine
words and byte table, emits the Lean modules in compilation order and
binds the image, helper and prerequisite receipts at each stage.
The [assembly checker](src/assembly.mkt) binds eight archived receipts
to the signed Core and image. It decodes the signed displacement of the
caller's ARM64 BL, checks its target against the linked helper, inserts
the observed call into the final theorem and checks the imported source
and object hashes. The [replay driver](replay.sh) compiles
the generated sources, resolves each closure through the independent
module reader and runs `leanchecker` before publishing the receipts.
The suffix and machine receipts hash the 2,048 table bytes decoded
from the linked image. Their address remains part of the projection.
The [linked driver](linked.sh) reads the caller projection, helper and
table from one image snapshot. It reruns the scalar interpreter on each
edited prologue. If the interpreter accepts a changed execution, the
Makoto checker requires a change in the paths or generated modules.

Run the local fixture with a Kamotsu built from this checkout. It pairs
observed PCs and coefficient registers with synthetic rows that exercise
both register widths. It checks eight edits to the linked helper and
rejects 42 changes to inputs, receipts and import identities. Four more
checks cover unchanged prologues and malformed linked traces and tables. The optional
archive test requires the original signed ARM64 image named in
[the test](test.sh).

```sh
release=formal/native/release
sh "$release/crc_schedule/entry.sh"
sh "$release/crc_schedule/linked.sh" "$IMAGE" entry > "$work/entry.json"
sh "$release/crc_schedule/test.sh" "$SIGNED_IMAGE"
```

For the full linked replay, use the [prepared frame commands](../../README.md)
with a matching frame import receipt and environment. The entry and final
commands are

```sh
sh "$release/crc_read_entry.sh" "$image" "$frame_imports" "$schedule" "$lane" "$work/entry"
sh "$release/prepared_crc_machine.sh" "$inputs" "$prepared_frame" "$assignment" "$caller" \
  "$entry" "$lane" "$wide" "$suffix" "$frame_imports" "$work/result"
```

For a reference library without a UUID, append `--loadable-image "$loadable"`
to the final command to replay on a UUID-enabled packaging of the same code.
The [loader comparison](../loadable_image.sh) authenticates the bytes and
relocations before the native checker binds both image identities. The
local fixture exercises the receipt link with synthetic identities.
