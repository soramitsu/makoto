# Native Norito performance

From the Makoto repository, run

```sh
python3 examples/norito/benchmark/compare.py --iroha ../iroha
python3 examples/norito/benchmark/compare.py --iroha ../iroha --read
python3 examples/norito/benchmark/compare.py --iroha ../iroha --portable
python3 examples/norito/benchmark/typed.py --iroha ../iroha
python3 examples/norito/benchmark/literal.py --iroha ../iroha --source-crc
python3 examples/norito/benchmark/typed.py --source-utf8 --iroha ../iroha
python3 examples/norito/benchmark/typed.py --batch --iroha ../iroha --samples 9 --mib 4
python3 examples/norito/benchmark/strict_scalar.py --iroha ../iroha --samples 11 --mib 32
python3 examples/norito/benchmark/parallel.py --native-cpu --elements 65535 --samples 121
python3 examples/norito/benchmark/parallel.py --native-cpu --pair --elements 65535 --samples 121
python3 examples/norito/benchmark/parallel.py --native-cpu --pair --elements 15000 --samples 241
```

The typed benchmark needs Norito and SHA-2 sources with the example pairs the
compiler policy requires. If the catalogue revisions in your checkout lack
these examples, pass `typed.py --norito PATH` with a Norito checkout beside
its matching `sha2` and `simdutf8` packages. The [String](typed.md) and
[Receipt](typed_batch.md) reports give the qualified revisions.

The benchmark measures writing an uncompressed dense Norito frame for a prepared
`[u8; 64]` or `[u8; 4096]` payload to a reusable output buffer. It calls Makoto's
`frame::write_frame` and Rust's `norito::core::FixedFrameLayout::write`. Each
writer emits the header, CRC64-XZ checksum and payload. Both writers normally
select their hardware CRC kernel on this target. Makoto recognizes the
recurrence and combines the copy and checksum in ordinary code. The `--portable` comparison
selects Makoto's portable kernel in the benchmark object and builds the actual
Rust crate with the other node-codec features intact and `simd-accel` off.
Both frame writers run on one thread at these sizes. The runner separately
times the portable CRC functions across identical changing payloads.

The runner compiles checked Makoto C with the system C compiler at `-O3 -fwrapv -fno-strict-aliasing -fno-builtin -D_FORTIFY_SOURCE=0`,
builds the real Norito crate in the Iroha release profile, and compiles a common
Rust host with `-C opt-level=3`. The host compares complete frame bytes, validates
the frame with Rust, then warms up both writers. Its steady-state samples
alternate writer order. Every iteration changes the first eight payload bytes
and passes the complete output through an optimization barrier. Both writers
must produce the same checksum accumulator. Buffer allocation, schema hashing,
initialization, process startup and warm-up take place outside the timed region.

The output reports the median nanoseconds per frame and per payload byte for
each size, the Makoto/Rust time ratio and the checksum accumulator. It measures
both elapsed time and the calling thread's CPU time (`CLOCK_THREAD_CPUTIME_ID`).
For each clock, `Makoto-wins` counts pairs in which Makoto took strictly less
time. `paired-saved-ns` is the median of Rust time minus Makoto time within
each pair. A positive value favors Makoto. Pairing matters when the scheduler
moves the benchmark between cores or preempts one implementation.
Both implementations use the same user-initiated scheduling class on macOS. Defaults
are seven samples of eight payload MiB per writer. Use `--samples` and `--mib`
to vary the run length or `--target-slot` to reuse a named Iroha Cargo lane.

## Native loop optimizations on Apple M4 Max

On 2026-12-02, fifteen alternating samples of 32 MiB per writer used Apple
Clang 21.0.0 and rustc 1.99.1. The local Iroha checkout advanced from
`a2ba6e9e8ca7` to `f6bb7ecf8fcf` during measurement. The fixed-frame
implementation and CRC were identical at both commits. Cargo reports the CRC
feature selection for the linked crate. The checked Makoto writer benchmark
had Core digest `eabfffea1a5f26c4c50d6216af28d39c9f99c2ec6e20920abf259d109e80ad84`.

| CRC selection | Payload | Makoto CPU ns/frame | Rust CPU ns/frame | Rust / Makoto CPU | Makoto elapsed ns/frame | Rust elapsed ns/frame |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Automatic | 64 B | 15.41 | 47.62 | 3.09× | 35.11 | 333.68 |
| Automatic | 4,096 B | 156.70 | 279.53 | 1.78× | 162.80 | 304.50 |
| Portable | 64 B | 36.19 | 65.72 | 1.82× | 316.70 | 572.62 |
| Portable | 4,096 B | 1,221.87 | 2,430.24 | 1.99× | 11,251.15 | 13,713.87 |

Other builds shared this machine. An earlier 4 KiB hardware run took 144.65 ns
of thread CPU for Makoto and 250.85 ns for Rust. In that run Rust finished
sooner, at 388.70 ns elapsed versus 1,766.96 ns for Makoto.
The portable comparison disables polynomial multiply in both checksums and
includes the frame header and copy in both timings.

A longer hardware run used `--samples 13 --mib 256` to bring each 4 KiB
sample up to 65,536 frames. At 64 B the CPU medians were 15.89 ns for
Makoto and 47.77 ns for Rust, with elapsed medians of 301.85 and 793.29 ns.
At 4 KiB they were 142.30 and 267.78 ns of CPU and 1,868.69 and 3,616.67 ns
elapsed. The two runs agree on CPU savings. Scheduling dominated the
shorter 4 KiB samples, so their wall-time ordering was unstable.

## Checksummed text literals

The public formatting and parsing benchmark compares CRC-16 acceleration, the
checked Makoto source loop and Rust Norito over ASCII and mixed UTF-8 text.
[Results and inputs](literal.md)

## Typed strings

The [typed benchmark](typed.md) encodes and decodes complete compact UTF-8
strings, including their length prefixes. It measures ASCII and multilingual
text and compares owned, prevalidated inputs in both languages as well as
raw byte inputs that need validation before encoding. Add `--source-utf8` to either typed benchmark to
measure the original Makoto validation loops with hardware CRC still enabled.

The [receipt benchmark](typed_batch.md) times compact records with two fields,
a changing counter and an immutable text. It compares the same Makoto source
across three compiler builds, measures Rust with both raw and prevalidated
text, and checks the bytes of every record before timing.

## Scalar checksum

On the same arm64 host, `strict_scalar.py` builds the emitted portable checksum
and Rust's reference checksum with both LLVM vectorizers disabled. It audits
the two objects' disassembly before timing. Neither kernel used polynomial
multiply or vector arithmetic. This isolates the checksum from frame copying.

| Payload | Makoto CPU ns/CRC | Rust CPU ns/CRC | Rust / Makoto CPU |
| --- | ---: | ---: | ---: |
| 64 B | 26.99 | 30.96 | 1.15× |
| 4,096 B | 1,147.78 | 2,299.31 | 2.00× |

Each checksum ran eleven alternating 32 MiB samples. Elapsed medians were
442.24 and 425.45 ns at 64 B, and 28,088.16 and 31,775.93 ns at 4 KiB
for Makoto and Rust respectively.

## Single-core and automatic parallel execution

[The map source](map.mkt) applies four mixing rounds per unsigned 64-bit word.
It uses an ordinary loop. With `--pair`, the driver replaces the scalar seed
with a second slice and updates the length contract. This measures compiler
scheduling independently of the codec. Both versions check every output byte
against optimized single-threaded Rust and the same Makoto kernel called
directly on one thread. The driver rotates all six call orders and uses the
same user-initiated QoS for each implementation.

Add `--prove-result` to check the result of the timed loop itself. The contract
proves that every output word equals four wrapping 64-bit mixing rounds applied
to the input word XOR the seed, or XOR its corresponding key with `--pair`.
The benchmark adds a matching prefix invariant to the original map source.
The compiler replayed 34 obligations for the scalar seed and 39 for the
separate key array. Replacing the final shift of 31 with 30 broke the prefix
invariant in both variants. In each passing case, the resulting release C
was byte-identical to the original benchmark C, including its parallel
dispatch call. The timing harness also compares every output byte with the
serial kernel and Rust. [Mixing specification](map.spec.mkt)

Both variants select the embedded `makoto-linear/3` checker. With
`--prove-result`, it also checks that writing one array element preserves the
pointwise invariant. Use `--makotoc PATH` to select an installed compiler.
Run both variants from the repository root on ARM64 macOS.

```sh
python3 examples/norito/benchmark/parallel.py --prove-result --elements 65535 --samples 3
python3 examples/norito/benchmark/parallel.py --prove-result --pair --elements 65535 --samples 3
```

The [parallel-map example](../../parallel-map/src/map.spec.mkt) shows how a
pointwise contract governs the same scheduling decision. Run
`kamotsu --package examples/parallel-map check` from the repository root to
replay its 63 obligations. Its entry point checks all 65,535 output words and
proves that it returns success. Removing one addition from the loop body
breaks its invariant and prevents compilation.

On the M4 Max, `--native-cpu` enables host tuning in both Clang and rustc.
The table gives median elapsed microseconds, with the automatic Makoto
interquartile range in brackets. The last column compares the two public
calls. The 15,000-word cases used 241 samples and stayed on one core. The
65,535-word cases used 121 samples and qualified for worker dispatch.

| Inputs | Words | Checked Makoto, automatic | Same kernel, serial | Optimized Rust, serial | Rust time / automatic time |
| --- | ---: | ---: | ---: | ---: | ---: |
| Slice and seed | 15,000 | 64 [48, 65] | 64 | 104 | 1.61× |
| Two slices | 15,000 | 50 [50, 65] | 50 | 60 | 1.19× |
| Slice and seed | 65,535 | 174 [144, 276] | 285 | 491 | 2.82× |
| Two slices | 65,535 | 191 [146, 263] | 292 | 486 | 2.54× |

The compiler interleaves eight independent chains on each Arm core, including
when the entire call runs on one thread. For two slices at 65,535 words,
dispatch saved another 101 µs of elapsed time relative to the serial kernel.
It increased median process CPU time from 292 to 408 µs. Rust used 485 µs.
The median ratio of process CPU to elapsed time was 2.18 during timed automatic
calls. A separate untimed probe saw one worker for this case and four for
the scalar seed. Dispatch chooses workers anew on each call.

Core placement and load varied on this shared machine. With default compiler
targets the two-slice medians at 65,535 words were 200, 291 and 493 µs
respectively. With `--pair --mib 1 --samples 61`, the driver splits 131,072
words into two full calls and a two-word tail. Default-target automatic
elapsed time was 603 µs with a wide 460–3,238 µs interquartile range.
Serial Makoto took 644 µs and Rust took 994 µs. These comparisons use an
ordinary serial Rust loop. They do not measure a parallel Rust implementation.

A rerun through the proof-checking compiler used `--native-cpu --elements 65535
--samples 121` on the M4 Max. With one input slice and a scalar seed it measured
162 µs automatic [129, 247] and 239 µs serial [206, 283]. The untimed probe observed
four workers. A second run with `--pair --elements 15000 --samples 121` and host
tuning used one worker and measured 50 µs in both modes. Both runs compared every
output byte on every sample.

The compiler in `0.1.0-proof-compiler.3` replayed the exact four-round result
contract with an empty evidence cache and with Lean, Lake and Elan outside
the tool search path. Both 65,535-word runs emitted concrete parallel dispatch
and matched serial Makoto and Rust on every output byte.

The Makoto compiler SHA-256 for the original table was
`6438537424a9ef78b9dac449a63a078a4632f57ae2733956f808181144d61e62`.

## Dense frame validation

Run `python3 examples/norito/benchmark/compare.py --read --samples 11 --mib 32`.
Add `--portable` to select the portable CRC implementation in both readers.

The benchmark prepares 16 frames per payload size using the Rust writer before
starting the timers. Makoto checks the fixed payload length and dense layout
around `frame::open_frame`. Rust calls `FixedFrameLayout::payload`. Both readers
validate the complete header and checksum and borrow the same payload bytes.
The host checks the returned address and every payload byte, and verifies that
both readers reject truncated, extended and corrupted frames. Timed iterations
rotate through the prepared frames, pass the input and result through optimization
barriers, and accumulate a payload byte selected by the iteration index.

On the shared M4 Max, Apple Clang 21.0.0 and rustc 1.99.1 ran both readers on
one thread at user-initiated QoS. Each median uses eleven alternating samples of
32 MiB per reader. Other builds competed for CPU during the timed runs.

| CRC selection | Payload bytes | Makoto CPU ns/frame | Rust CPU ns/frame | Makoto elapsed ns/frame | Rust elapsed ns/frame |
| --- | ---: | ---: | ---: | ---: | ---: |
| Automatic | 64 | 21.87 | 27.82 | 455.59 | 552.81 |
| Automatic | 4,096 | 120.00 | 132.75 | 119.96 | 132.71 |
| Portable | 64 | 49.85 | 58.03 | 1,683.99 | 1,737.88 |
| Portable | 4,096 | 1,230.94 | 2,366.54 | 35,915.24 | 61,072.26 |

## Before the native loop optimizations

Apple M4 Max, Apple Clang 21.0.0, rustc 1.99.1. The Makoto checked Core digest
was `94a42b80aa49de1139ac7261de1c7f424162e894fb647794d8810d69fee9298a`.
Each figure is a median of seven alternating samples of eight payload MiB per
writer. Both implementations produced identical frames and checksum accumulators.

| Payload bytes | Frames per sample | Makoto CPU ns/frame | Rust CPU ns/frame | Makoto/Rust CPU | Makoto elapsed ns/frame | Rust elapsed ns/frame |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 64 | 131,072 | 430.33 | 50.13 | 8.58× | 4,095.50 | 418.15 |
| 4,096 | 2,048 | 30,645.20 | 256.39 | 119.53× | 294,036.97 | 2,482.54 |

The machine was shared with other builds. Elapsed medians varied considerably
between runs. Thread CPU time per payload byte was 6.72 ns and 7.48 ns for
Makoto, and 0.78 ns and 0.063 ns for Rust, respectively.
