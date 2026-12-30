# Retail Sail segment replay

Run `sh formal/native/reconciliation/segment_replay/test.sh` with Kamotsu
from this checkout. This offline test needs jq, gzip and a SHA-256 utility.

The [host](../vector_segmented.py) runs the model or reads an archive.
The [reader](src/main.mkt) constructs each request from the initial
98-word register bank, stop PC, install ranges and bytes. It emits the
same ranges for observation. Each response has to match the reconstructed
PC sequence, its digest, the proposed registers, a stack page and all
96 result bytes. The [footprint checker](../memory_footprint/src/main.mkt)
compares the adapter's byte counts and masks with Unicorn independently.

`join` consumes those validated responses in schedule order and the
concatenated, observed PC bytes. It checks the 32 transitions, the full
trace length and digest, the million-row partition, read-only columns
and final publication. It sums counts over 293 objects, including 128
column views, with checked arithmetic. A summary alone cannot establish
an execution. The uninterrupted mode also runs the [boot and control
checks](../sail_packets/README.md).

`sources` merges the regenerated checkpoint module with five local
modules in [proof order](modules.json). `report` checks the checkpoint
module digest and serializes the proof records, verified observations,
summary file and terminal summary, in that order. A zero byte separates
the JSON documents. File digests include indentation and the trailing
newline. The host opens each output exclusively.

The compressed inputs in `fixtures/` are synthetic. They use the real
batch sizes, prefix ledger and register widths with a small 531-step
trace. The packet, joined result and publication digests were captured
from the previous implementation. The live and archive commands are in
[the grouped ARM64 audit](../grouped-arm64.md).
