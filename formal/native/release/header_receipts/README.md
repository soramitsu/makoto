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

## Public header contracts

To check the streaming header against its signed source, use the same
six files as the archived verifier run. Start with the `inputs` directory
under a generated frame proof. The source replay file contains the
independent verifier's JSONL output.

```sh
(cd formal/lean && lake build Makoto.Prelude Makoto.Crc64Fold Makoto.Proof.Termination Makoto.Proof.Seq Makoto.Proof.Word)
sh formal/native/release/header_contract.sh \
    "$inputs/image" "$inputs/core" "$inputs/artifact" "$inputs/ofuda" \
    "$inputs/definitions" "$inputs/source-replay.jsonl" "$work/header"
```

The [receipt reader](src/contract.mkt) checks the artifact and Core bytes,
the proof summary, every evidence reference, the signed definitions and
both sets of public postconditions. The [signed renderer](../signed)
recovers the two option matches. The [linked projection](../term_projection/linked.sh)
executes the bounded reader and emits the observed expression and path
count. The driver checks the inputs again after Lean, leanchecker and the
two independent LRAT replays finish. The resulting `header-source.json`
names the proof directory. A private frame build uses `--stage` to put
those same modules and their receipt directly in its staging directory.

Use a matching Makoto toolchain, Lean 4.30, CaDiCaL and jq. The
[control bounds driver](../control_bounds.sh) uses the linked image
reader and [progress audit](../progress_audit/README.md) to supply
the required execution bounds.
