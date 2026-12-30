# Linked prefix writers

Run the fixtures with a Kamotsu built from this checkout and the
repository Lean toolchain on PATH.

    WRITER_CHECK_LEAN=1 sh formal/native/release/prefix_writers/test.sh

The seven bodies in `entries.json` come from the linked 2,810-obligation
Norito source built with Makoto revision 3c40b9a8. The checker interprets
the actual words for each layout, compact width, capacity region and
encoder flag combination. An incoming tag has unspecified high bits
until a W instruction narrows it. The concrete witness chooses a path.
Lean checks every recorded comparison over the full interval.

* `writers` requires all seven declarations once and returns their
  instruction counts and 78 distinct path lemmas. `leaf` checks an
  individual entry. The [container driver](../container_entries/README.md) binds
  the Core and ABI before replaying the width partition and path lemmas.
* `control` follows the two-byte Compact path used by the release
  mutation checks. Both the lost continuation bit and changed final
  cursor must be rejected.
* `span` and `text` independently observe store addresses and widths
  inside the admitted paths for the [saved-slot proof](../slot_paths/README.md).
  The fixed Text path has four immediate stores checked separately.

The fixture compares all 421 one-bit edits of the seven writer bodies
with the original interpreter. It rejected 369 and left the lift unchanged
for 52. The 265 edits of the embedded regions produced 65 rejections,
198 unchanged traces and two changed Text projections. The latter two
must still produce the exact changed observations.
