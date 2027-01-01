# Repeated Norito Receipt encoding

## Self-hosted comparison

Run with the [seed and Clang](typed.md#self-hosted-measurements).
The default test uses the pinned Norito library.

```sh
bench=examples/norito/benchmark/typed.py
python3 -IB "$bench" --batch --source-check
python3 -IB "$bench" --batch --controls-only
python3 -IB "$bench" --batch --source-utf8 --samples 2 --mib 1
```

The [driver](batch_workload.mkt) compares the [Receipt client](typed_batch.mkt)
with an [independent compact encoder and decoder](typed_reference.mkt).
The schema is the domain-separated digest of `makoto.benchmark.Receipt`.
The counter and String have separate length prefixes. The 64-byte texts
produce 115-byte frames and the 4,096-byte texts produce 4,149-byte frames.

The driver prepares eight multilingual texts for each size and uses
batches of one and 32. For each input it replays every batch prefix from
both zero and `u64::MAX - 1`. Both public writers must match all frame bytes
and checksum sums. The independent reader decodes the counter and copies
the text into owned storage. Checks also cover the nested prefix boundaries,
empty batches, short buffers and malformed UTF-8. Invalid input must leave
the destination unchanged.

For each batch size the [timer](timing.mkt) compares raw inputs on both
sides, raw client input against a prevalidated reference, and prevalidated
inputs on both sides. One operation writes the complete batch. Each pair
must agree on the sum of the low checksum bytes. The one-MiB controls pin
the expected sums at 2,088,960 and 32,640.

The [String setup](typed.md#self-hosted-measurements) explains the temporary
kernel bindings and the slower `--check` sanitizer build. The separate
`--source-check` runs tests of the original package and the client with its
[postconditions](typed_batch.spec.mkt). For signed release checks use the
[package compiler path](typed.md#package-compiler-and-signed-sources)
with `--batch --makotoc PATH --release`.

## Historical signed-source comparison

The generated Receipt package includes the benchmark contracts and uses
Makoto’s native `makoto-linear/3` proof profile. With signed Norito
`00df9543`, SHA-2 `cd075577` and SIMD UTF-8 `09845600`, the staged ARM64
macOS compiler replayed all 2,845 obligations for both Core and release C
emission. With Lean, Lake and Elan outside the tool search path, the
benchmark compared complete frames and checksum sums with Rust Norito.

The [String setup](typed.md) documents how to select these signed source
revisions with `--norito`.

Changing the prepared Receipt postcondition to require a checksum sum of one
for an empty batch left `main::receipt_batch_prepared#s25.postcondition.1`,
`main::@example5#d.example.2` and `main::@example6#d.example.2` open.
`emit-c --release` returned 1 with no C output.

The benchmark compares a batch of compact Norito records whose counter changes on every write. Each record contains a `u64` counter and a UTF-8 text field. The text stays immutable for one batch. Inputs rotate among eight multilingual strings of the same length. Both implementations use their public typed encoder, a reusable frame destination, the same nominal schema and the same archived alignment.

The raw-input Makoto entry takes ordinary bytes. It calls `simdutf8::valid_utf8` before the loop, then uses `encoder::begin_field`, `write_word`, `write_string`, `finish_field` and `seal` for each record. The source makes no unchecked claim about UTF-8. The compiler can retain the initial validator result for that immutable input across the calls. For prevalidated input, the driver prepares eight Makoto `text::Text` values with `text::assign` before timing. It passes them into a second entry that uses `encoder::write_text`. Both entries use the same counter, field and sealing code. The C adapter allocates and frees the opaque Makoto values and passes the buffers into the Makoto functions.

The Rust driver uses `norito::core::to_bytes_in` on a derived record with a borrowed `&str`, projected onto the schema of its owning Rust record. In the raw-input comparison it calls `std::str::from_utf8` once per batch. The prevalidated comparison supplies an existing string on both sides. A third comparison gives only Rust a prevalidated string to measure the cost of validating raw Makoto input. Both sides retain the input and reuse destination capacity. Each consumes a byte of the frame checksum on every iteration, and its value depends on that iteration's counter and text. Rust and Makoto must return matching checksum sums for every timed sample.

Before timing, the driver checks every frame in each batch by executing every prefix and comparing the entire last frame byte for byte. Rust's public owned decoder verifies the counter and text from Makoto's wire output. The checks cover counter wrap, zero iterations, exact-fit and short output slices, empty text, length-prefix changes near 128 and 16,384 bytes, and invalid UTF-8 at preparation. Compact frames occupy 115 bytes for a 64-byte string and 4,149 bytes for a 4,096-byte string.

The same executable runs both implementations on one user-initiated thread. Samples alternate execution order. The driver reports median elapsed and thread CPU nanoseconds per batch. Divide by the batch count to obtain time per frame. The `--makotoc` argument selects an existing compiler executable when comparing optimizer revisions against identical source. The caller's per-thread schema cache is warm in the Rust timings, and the cached nominal root hash is supplied to Makoto.

## Prevalidated Receipt measurements on Apple M4 Max

On December 3, 2026 the two public encoders wrote complete compact frames from prevalidated multilingual text. Each case used 31 alternating pairs of 8 MiB. Input preparation and allocation took place before timing. A Makoto `Text` occupied 65,544 bytes per retained value on this host. Each measurement includes the counter update, both field prefixes, payload copy and frame checksum. Times are median nanoseconds per receipt.

| Text bytes | Receipts per batch | Makoto thread CPU | Rust thread CPU | Speedup | Makoto elapsed | Rust elapsed |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 64 | 1 | 64.87 | 121.57 | 1.87× | 336.63 | 638.52 |
| 64 | 32 | 53.60 | 115.47 | 2.15× | 202.42 | 449.31 |
| 4,096 | 1 | 210.31 | 499.94 | 2.38× | 242.59 | 501.24 |
| 4,096 | 32 | 143.25 | 357.56 | 2.50× | 143.09 | 357.69 |

Makoto used less CPU time in 124 of 124 pairs and less elapsed time in 106. In the separate single-receipt control where only Rust received prevalidated 4 KiB text, Makoto validated and encoded the raw input in 797.22 ns of CPU time and Rust encoded it in 361.33 ns. With raw input on both sides the same case took 802.80 and 3,410.77 ns respectively.

For 4 KiB receipts, the compact field length grows after the text is written. The compiler recognizes the backward byte move that opens room for the longer prefix. It moves the prefix, retains the immutable text as the source of the pending copy, and places the text at its final offset while computing CRC64-XZ. The runtime checks the ranges before applying this transformation. The [compiler notes](../../../toolchain/cgen/README.md#loops) describe the eligibility rules and the [Lean proof](../../../formal/lean/Makoto/NativeLoops.lean) covers equality of the resulting memory.

The run used Apple Clang 21.0.0 and rustc 1.99.1. Iroha was at `de9ae2fce1a75f4b8c59f15b752c1afa5eb6b80e` with local Norito changes. The crate source digest stayed stable across the build. The driver copied the Rust library before hashing and linking.

| Measured input | SHA-256 |
| --- | --- |
| Rust Norito crate source files | `c31d97c4472ee7a42f9563b2f60d737c385d9796be53112bd9e28fcc48ab796c` |
| Rust Norito rlib | `4e39cd7fe387e35c92282d5793e1f6ec6e7e51e8f2d37c3ea7be5c51093d5ca8` |
| Makoto compiler | `5f08b73d674c3aae882003f06eb3b6ebac3f5074675e68ba5809ee9ac144bb47` |
| Receipt benchmark Core | `4ef813a3a42c727fab7ea7df8e9296a25aa4e7643fd4210a35c3b2f768657a05` |

## Earlier Apple M4 Max measurements with Makoto raw input

Times are median nanoseconds per frame over nine alternating samples of 4 MiB per implementation. The two CPU columns measure the calling thread. Other builds heavily preempted this machine, so elapsed medians include substantial scheduling delays. The driver used Apple Clang 21.0.0 and rustc 1.99.1.

The first four timing columns compare the automatic Makoto build with Rust. The last column gives Makoto thread CPU time from a second run of the same generated C with only UTF-8 specialization disabled. The archived run used the same linked Rust library for both variants. Each variant checks the complete wire bytes before timing and compares checksum accumulators during timing.

| Text bytes | Frames | Rust input | Makoto elapsed | Rust elapsed | Makoto CPU | Rust CPU | Makoto source CPU |
| ---: | --- | --- | ---: | ---: | ---: | ---: | ---: |
| 64 | 1 | Raw bytes | 1,756.96 | 11,948.32 | 89.05 | 219.14 | 125.87 |
| 64 | 1 | Prevalidated | 3,187.59 | 7,563.44 | 89.73 | 152.12 | 127.51 |
| 64 | 32 | Raw bytes | 898.36 | 7,890.09 | 67.52 | 143.84 | 67.18 |
| 64 | 32 | Prevalidated | 467.23 | 9,220.71 | 67.39 | 143.01 | 67.37 |
| 4,096 | 1 | Raw bytes | 1,300.82 | 260,513.02 | 1,023.48 | 4,416.42 | 4,437.95 |
| 4,096 | 1 | Prevalidated | 6,121.46 | 1,243.04 | 1,004.27 | 519.90 | 3,813.96 |
| 4,096 | 32 | Raw bytes | 481.40 | 1,084.35 | 415.45 | 628.46 | 539.47 |
| 4,096 | 32 | Prevalidated | 413.66 | 1,223.51 | 414.10 | 513.47 | 545.17 |

For 32 receipts with 4 KiB of shared multilingual text, Makoto used 415 ns of CPU per receipt against 628 ns in Rust from raw bytes. The elapsed medians were 481 ns and 1,084 ns. Instrumentation outside the timer counted one vector validation and 32 checksums for a batch. Supplying a prevalidated Rust string brought the single-receipt Rust cost to 520 ns against 1,004 ns in Makoto, which validates its input.

An earlier nine-sample run measured 357 ns and 609 ns of CPU for the raw 32-receipt case. Those elapsed medians were 405 ns and 645 ns.

The measured compiler SHA-256 was `e8fb6fa7d352238b3552eb4479b7e734d700afdc9d012bd856fcaef238b9244a`. The benchmark Core SHA-256 was `37a8a763936c9da3ecedf36833c48bf57c9aeeaef28a873b921231cb48705682`.

### Earlier measurements before SIMD validation

These earlier measurements used 12 alternating samples of 8 MiB per implementation. Here “Final” identifies the compiler after both validation reuse and backward-copy lowering, before the SIMD validator and the move to library imports. A diagnostic build counted calls outside the timers. A 32-frame batch evaluated the UTF-8 validator 33 times before reuse and once after it. All three diagnostic builds computed 32 full-frame checksums and produced the same checksum sum. The final compiler emitted a guarded bulk backward copy for the compact String field’s length backpatch.

| Text bytes | Frames per batch | Before elapsed | Predicate reuse elapsed | Final elapsed | Before CPU | Predicate reuse CPU | Final CPU |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 64 | 1 | 4,702.74 | 1,898.52 | 3,775.21 | 177.97 | 112.91 | 124.53 |
| 64 | 32 | 4,069.22 | 1,437.64 | 1,645.27 | 115.86 | 64.56 | 65.97 |
| 4,096 | 1 | 382,239.26 | 139,727.86 | 73,248.45 | 11,031.28 | 7,138.31 | 3,654.94 |
| 4,096 | 32 | 370,036.42 | 87,179.39 | 13,362.69 | 7,791.46 | 4,365.47 | 444.70 |

The frozen compiler executables were built from the same working tree at three stages. The canonical Core package digest was `b70126aaf4eb344f582bf981a2b0a4f55c0b241a3f2006e890039c13fbc630fe`. Compiler SHA-256 values are listed below to identify the exact local measurements.

- Before used `052127adc6551e7dd2dec0e9131f7a56d9a5df33bf25c0ef47421d5f2053f01e`.
- Predicate reuse used `36ddf729d704f97b810cd28023418c478424f50437965166ec2419e97cd0ca82`.
- Final used `3d4f9260210e8307e3ee3761b470e2817053f3d807b54ea7120f2a1d7f3f6c70`.
