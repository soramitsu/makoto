# Linked header receipts

[The process adapter](../link_slot_memory_header.sh) freezes the linked
image and Core. [The frame observer](../../frame_trace/src/main.mkt)
executes the selected instructions, including spills, indirect writes,
byte reads and nested calls. [The term projection](../term_projection)
constructs the Lean obligations from those observations. The bounded
reader also checks a concrete change from an inclusive maximum to a
strict comparison at the actual branch PC.

The adapter runs Lean, leanchecker and independent LRAT replay before
asking this package to bind the proof bytes to the receipt. The two
progress modes first check that the linked rank report names the image
and the exact `Transitive.lean` source. Stored proof files can supply
LRAT candidates through `MAKOTO_CORE_WITNESS_INDEX`. The SAT adapter
requires an exact match on the regenerated DIMACS bytes.

Run `formal/native/release/header_receipts/test.sh` from the repository
root to exercise the receipt reader. The [five reproduction commands](../term_projection/README.md#frame-and-header-footprints)
require the real release files. The local receipt tests alone do not
establish a native proof or a signed release.
