# Return paths through byte scans

The [Makoto renderer](src/main.mkt) checks the branches and both calls
of a parser with one scanned byte loop. It reads the loop head and exit
displacement from the linked instruction bytes, checks the remaining
successors and orders the proof steps with `std::graph::batches`. The
first mention of each instruction determines its place within the first
ready batch. Later batches follow the order in which their prerequisites
finish. Missing edges and cycles leave the proof open.

The [instruction observer](../progress_audit/) supplies the independently
observed successors. The literal and frame drivers bind the corresponding
argument propositions. Lean checks each generated step
against the linked words. The [byte scan model](../scan_bytes.lean.inc)
accounts for the loop. The argument module is checked with `leanchecker`
and the SAT witness is replayed independently.

Use a fresh work directory, a Kamotsu built from this checkout and the
Lean version pinned in `formal/lean`. `IMAGE` and `CORE` must come from
the same linked library. The standalone test checks rendering and
rejection with synthetic observations.

```sh
release=formal/native/release
sh "$release/parse_paths/test.sh"
sh "$release/control_bounds.sh" --image "$IMAGE" --core "$CORE" --out "$work/bounds"
```

## Literal parser

```sh
sh "$release/utf8_progress.sh" --mode complete \
    --image "$IMAGE" --core "$CORE" --out "$work/utf8"
sh "$release/crc16_progress.sh" \
    --image "$IMAGE" --core "$CORE" --out "$work/prefix"
sh "$release/literal_format_progress.sh" --parse \
    "$IMAGE" "$CORE" "$work/parse" "$work/utf8" "$work/prefix" "$work/bounds"
```

The [parser observer](../literal_format_progress.sh) checks both callee
receipts. On library `2b1150f4de4057b829f617219b8e24a08ff7dfcab16d70d21ad49e19c3a84e89`,
16 paths reached all 101 instructions. The six-instruction comparison
loop contributes one of the 96 generated proof steps. The run also
checks seven negative controls. To replay the previous argument witness,
use a fresh output directory and add `--replay "$work/parse/arguments"`.

## Frame reader

```sh
sh "$release/crc64_progress.sh" \
    --image "$IMAGE" --core "$CORE" --out "$work/crc64"
sh "$release/frame_seal_progress.sh" --entry open_frame \
    "$IMAGE" "$CORE" "$work/open" "$work/bounds" "$work/crc64"
```

The [frame observer](../frame_progress/README.md) checks the header and
checksum call sites and the input slices passed to both callees. On
the same image, 83 instructions give 80 proof steps. The four-instruction
padding loop accounts for four steps per byte and exposes separate
all-zero and nonzero exits. To reuse the argument witness in a fresh
output directory, add `--replay-arguments "$work/open/arguments"`.
