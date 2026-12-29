# Seeded CRC range

Run `sh formal/native/release/streaming_crc/test.sh` with a Kamotsu built
from this checkout. The script also accepts the path to a released
`streaming_crc` executable. Its small synthetic image checks file and
virtual offsets, all five digests, the source bridge record and 24 refusals.

The [linked driver](../streaming_range_contract.sh) uses the Makoto
image reader and frame checker to bind `frame::extend_crc_range` to its
ABI entry. The [range selector](src/linked.mkt) checks the text segment,
file offsets, entry extent and canonical spelling of the routine.
Makoto checks the 34 instruction words against the image, decodes the
page-relative address and reads 16 little-endian words from the immutable
text segment. It emits the Lean theorem and the receipt together. Lean
checks the loop, table and instruction counts, including the changed
bound, frozen counter and altered table entry.

From the repository root, use fresh output directories and the same
linked library and Core file throughout.

```sh
(cd formal/lean && lake build Makoto.Prelude Makoto.Crc64Fold Makoto.Proof.Termination Makoto.Proof.Seq Makoto.Proof.Word)
sh formal/native/release/streaming_range_contract.sh --range-only \
    --image "$image" --core "$core" --out "$work/range"
sh formal/native/release/streaming_range_contract.sh \
    --image "$image" --core "$core" --defs "$definitions" \
    --native "$work/range" --out "$work/range-source"
```

The second command takes the generated definitions for signed Norito
revision `cf2f34d6`. It checks the pinned definitions and routine digests,
regenerates the native proof inputs and replays the connection to
`sf_continued`. The [frame checker](../frame_checks/README.md) selects
the Core routine and checks the complete receipt and Lean bytes before
and after replay. Each Lean module goes through `leanchecker`.
