# Segmented Sail memory checks

Run `sh formal/native/reconciliation/memory_footprint/test.sh` with a
Kamotsu built from this checkout, or pass an existing checker as its first
argument. The fixtures use synthetic data. If Clang is available, the
test also compiles [trace.c](trace.c) against the actual
[recorder](../vector_trace.h) and tests all eight accesses in fresh
directories.

The [Unicorn observer](../segment_trial/README.md) collects an independent
set of byte masks and per-object read and write counts. The
[segment driver](../vector_segmented.sh) supplies the proposed states,
linked image, PC stream and C runtime observations to Makoto.

* `response` decodes the little-endian Sail packet. It checks the marker,
  step limit, NZCV and every byte after the two mutable spans.
* `contract` predicts the permitted stack and input ranges from the ABI,
  the group width and the receipt kinds. Every complete group reads both
  assessment columns even on maintenance rows. Scalar maintenance rows
  skip both fields.
* `transfers` reads little-endian PC offsets. It counts loads, stores,
  fetches and translation-table traffic for the configured Sail model.
* `compare` checks the full runtime report including unused slots, each
  extent, byte count, mask and digest.

For `contract` and `compare`, the first file contains the segment index and
object count, followed by three little-endian 64-bit fields per object
(reads, writes, mask length) and the concatenated masks. Mask bits 0 and
1 indicate reads and writes. The report checks membership and totals.
It makes no claim about memory ordering or hardware cache events.

The [reproduction commands](../grouped-arm64.md) use
`vector_segmented.sh --controls` in the ARM64 qualification environment
for file-role, hook and checkpoint checks. Add `--archive` and `--evidence`
to alter 22 response, trace and log bytes, three prefix bytes and three
checkpoint projections individually. Those controls read a retained run.
They never execute an archived file or modify it.
