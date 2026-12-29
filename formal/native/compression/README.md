# Linked compression checks

Run `sh formal/native/compression/check.sh IMAGE CORE OUT` from a checkout
with Kamotsu and the pinned Lean toolchain. The host copies the two inputs
once, runs the [image reader](../image) on that snapshot and passes its
index and entry ranges to Makoto. Only a successful Lean and leanchecker
replay publishes `Compression.lean`, `Compression.olean` and the JSON report.
For repeated checks, `MAKOTO_IMAGE_READER` and `MAKOTO_COMPRESSION` select
trusted prebuilt tools.

[Core](src/source.mkt) and [ARM64](src/machine.mkt) build independent
symbolic word graphs. Both expose the message loads, schedule words,
round state and returned state. The [equation generator](src/equations.mkt)
compares ordered roots, interns exact structural keys and generalizes
shared operands. A deterministic evaluation can reject a disagreement
early. Each distinct residual shape requires a universal bit-vector proof
and an axiom check. The compiler-specific interpreters, choice of
checkpoints and variable substitutions remain trusted. The claim assumes
valid disjoint state and input loans. It covers the two linked compressor
bodies only.

The portable `sh formal/native/compression/test.sh [CHECKER]` uses data
extracted from these historical inputs.

| Input | SHA-256 |
| --- | --- |
| Image | `2b1150f4de4057b829f617219b8e24a08ff7dfcab16d70d21ad49e19c3a84e89` |
| Core | `0634f9612946ea10e07ad570ba506a08a607c50bd3a64cea68db1776d5713e59` |
| Reference Lean source | `97a07620304424f86eb139eeaf14e781605e1067f8c771155354f7b42dfacfa6` |

The fixture retains Core functions 7, 12, 23 and 24 at their original
indices. Its zero-filled 65,536-byte segment holds the segment name, the
two instruction ranges, 64 four-byte constants at offset 47,080 and
80 eight-byte constants at 47,624. The supplied projections are test
inputs. Use the full command for the actual Mach-O layout and proof replay.
