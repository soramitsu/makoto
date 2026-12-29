# CRC64 loop termination

The [Makoto checker](src/main.mkt) finds the count-down and count-up
loops in the linked helper. It assigns a decreasing credit to the other
instructions and rejects any residual cycle. The [symbolic CPU](../../crc64_machine/src/edges.mkt)
checks that the chosen branch is reached with unequal operands. Changing
it to a self-directed B.NE preserves the flags, so the generated proof
also exhibits an execution that never returns.

Run the local checks with a Kamotsu built from this checkout. The
[linked driver](../crc64_progress.sh) runs the independent machine
proof and CPU trace, then compiles each generated module with Lean and
checks the object with `leanchecker`.

```sh
release=formal/native/release
sh "$release/crc_rank/test.sh"
sh "$release/crc64_progress.sh" --image "$IMAGE" --core "$CORE" --out "$work/crc64"
sh "$release/crc64_progress.sh" --image "$IMAGE" --core "$CORE" --out "$work/recheck" \
    --replay "$work/crc64/progress.json"
sh "$release/crc64_progress.sh" --image "$BENCHMARK" --timed --out "$work/update"
sh "$release/crc16_progress.sh" --image "$IMAGE" --core "$CORE" --out "$work/crc16"
```

Use an image and Core from the same linked release. The timed executable
has a seeded update ABI without the public slice wrapper. The standalone
test also accepts the pinned signed image as its sole argument for the
archived instruction and rank comparisons.

## Evidence

`scan` returns the ranked loop rows. The `linked` and `linked-legacy`
modes take the CPU trace, verified machine receipt and Core selection
separately. The checker extracts the wrapper words, packs the original
little-endian bytes and refuses overlapping observation fields. Both wrapper and Core are empty in
timed mode. The checker binds the machine receipt to the image digest,
checks the ABI, helper address and extent, and finds the observed words
in the image. It emits the wrapper statement, all rank proofs and the
report with their source digests. The `archive` mode rereads the
files Lean compiled and, on replay, the archived copies. It checks every
rank block against the freshly generated manifest. The test compares all
four combinations of ABI and proof format against the original
`progress` and `historical` inputs and checks 16 trace and archive edits.
The older `legacy` and `chunks` generator interfaces remain available.

| Image | Helper words | Loops | Rank blocks | Mutated branch |
| --- | ---: | ---: | ---: | ---: |
| [Library](../link_marks/crc.hex) | 984 | 9 | 31 | 42128 |
| [String benchmark](../../crc64_machine/string.hex) | 974 | 9 | 31 | 4295287588 |

Both witnesses use an input length of ten and execute 18 steps before
the self-edge. The [library](library.json) and [benchmark](benchmark.json)
fixtures use the captured instructions and symbolic comparisons. For the
standalone digest checks the test concatenates the [wrapper](wrapper.hex)
and helper as the image and uses an empty JSON object for the library
Core. It checks four complete source sets, four reports and 22 changed
inputs without requiring an archive. The linked-image commands above
exercise the actual ABI, Core and proof replay.
