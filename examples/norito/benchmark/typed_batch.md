# Repeated Norito Receipt encoding

The benchmark compares a batch of compact Norito records whose counter changes on every write. Each record contains a `u64` counter and a UTF-8 text field. The text stays immutable for one batch. Inputs rotate among eight multilingual strings of the same length. Both implementations use their public typed encoder, a reusable frame destination, the same nominal schema and the same archived alignment.

```sh
python3 examples/norito/benchmark/typed.py --batch --source-utf8 --iroha ../iroha --target-slot norito-conformance --samples 9 --mib 4
```

The Makoto entry takes ordinary bytes. It calls `simdutf8::valid_utf8` before the loop, then uses `encoder::begin_field`, `write_word`, `write_string`, `finish_field` and `seal` for each record. The source makes no unchecked claim about UTF-8. The compiler can retain the initial validator result for that immutable input across the calls. The C adapter only passes buffers and numeric arguments into the complete Makoto function.

The Rust driver uses `norito::core::to_bytes_in` on a derived record with a borrowed `&str`, projected onto the schema of its owning Rust record. In the raw-input comparison it calls `std::str::from_utf8` once per batch. A second control supplies an already-validated Rust string. Both sides retain the input and reuse destination capacity. Each consumes a byte of the frame checksum on every iteration, and its value depends on that iteration's counter and text. Rust and Makoto must return matching checksum sums for every timed sample.

Before timing, the driver checks every frame in each batch by executing every prefix and comparing the entire last frame byte for byte. Rust's public owned decoder verifies the counter and text from Makoto's wire output. The checks cover counter wrap, zero iterations and malformed UTF-8 rejection before any output changes. Compact frames occupy 115 bytes for a 64-byte string and 4,149 bytes for a 4,096-byte string.

The same executable runs both implementations on one user-initiated thread. Samples alternate execution order. The driver reports median elapsed and thread CPU nanoseconds per batch. Divide by the batch count to obtain time per frame. The `--makotoc` argument selects an existing compiler executable when comparing optimizer revisions against identical source. The caller's per-thread schema cache is warm in the Rust timings, and the cached nominal root hash is supplied to Makoto.

## Apple M4 Max measurements

Times are median nanoseconds per frame over nine alternating samples of 4 MiB per implementation. The two CPU columns measure the calling thread. Other builds heavily preempted this machine, so elapsed medians include substantial scheduling delays. The driver used Apple Clang 21.0.0 and rustc 1.99.1.

The first four timing columns compare the automatic Makoto build with Rust. The last column gives Makoto thread CPU time from a second run of the same generated C with only UTF-8 specialization disabled. Use `--source-utf8` to run both variants against the same linked Rust library. Each variant checks the complete wire bytes before timing and compares checksum accumulators during timing.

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
