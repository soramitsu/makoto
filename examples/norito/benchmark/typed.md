# Typed Norito String frames

Run from the Makoto repository with an adjacent Iroha checkout.

```sh
cargo build --release --locked -p makotoc
python3 examples/norito/benchmark/typed.py --iroha ../iroha --target-slot norito-conformance --makotoc target/release/makotoc --samples 31 --mib 8
python3 examples/norito/benchmark/typed.py --iroha ../iroha --target-slot norito-conformance --makotoc target/release/makotoc --samples 15 --mib 4 --prevalidated-sweep
python3 examples/norito/benchmark/typed.py --iroha ../iroha --target-slot norito-conformance --makotoc target/release/makotoc --samples 9 --mib 4 --source-utf8
python3 examples/norito/conformance/utf8.py
```

The benchmark encodes Rust `String` root frames with the default compact layout (minor 0, flag 2), including the length prefix, UTF-8 text and CRC64-XZ. Both readers validate the complete frame and return a borrow into its bytes. The corpus rotates through 16 text values per size and script mix. Values contain a varying transaction reference and a repeated settlement memo. The multilingual memo includes Latin accents, Japanese characters and a four-byte currency emoji. Strings of 64 and 4,096 UTF-8 bytes occupy 105 and 4,138 wire bytes respectively.

| Operation | Makoto | Rust |
| --- | --- | --- |
| Encode prevalidated | `text::assign` validates and owns the bytes before timing. Each call starts a writer, calls `encoder::write_text` and seals the frame. | A prebuilt String goes through `norito::core::to_bytes_in::<String>` on every call. |
| Encode raw vs String | `encoder::start(Layout::Compact, alignment)`, `encoder::write_string`, `encoder::seal`. The input is a byte slice, so the writer validates UTF-8. The writer emits text and its length into a reusable frame destination and seals the header in place. | `norito::core::to_bytes_in::<String>` receives a prebuilt UTF-8 String and writes directly to a reusable Vec. The driver warms the output allocation before timing and checks its pointer and capacity afterward. |
| Encode raw bytes | The same Makoto public byte-slice writer. | `std::str::from_utf8` validates a borrowed input slice, then `norito::core::to_bytes_in::<&str>` writes the identical String schema into a reusable Vec. Conversion to a borrowed str needs no input allocation. |
| Borrowed decode | `frame::open_frame` and `payload::read_string` parse the advertised layout, validate the length, check UTF-8 and require exact consumption. A checked offset exposes the text in the input frame. | `norito::core::decode_from_bytes::<&str>` reads the String root schema, checks the frame and UTF-8, and borrows the text. The public decoder also installs the payload-derived resource budget, including its reference-counted counter allocation. |

Rust and Makoto each compute the String schema identity before timing. Rust's typed codec consults its normal per-thread schema cache during each operation. The benchmark does not charge either writer for building the input corpus and does not materialize an owned decoded String during timing. The raw Makoto writer validates UTF-8 during each write. The owned writer reuses the validation. Both compute the complete length prefix, copy the bytes and recompute CRC64-XZ and the frame header on each call.

Before timing, the driver compares the independently computed schema hashes, every complete frame byte from all four writer paths and the decoded text from both readers for every corpus element. It asserts that both decode results begin at the same memory address and cross-checks the Rust owned String decoder. The preflight also exercises empty text, compact prefix sizes 127/128, invalid UTF-8 and incorrect string lengths with valid CRCs, truncation, schema mismatch and checksum failures.

The compiler recognizes three UTF-8 algorithms in executable Core, including the [library validator](../../../libraries/simdutf8/src/simdutf8.mkt). It checks the complete helper bodies. On arm64 the generated code uses NEON table lookups. On x86_64 it uses byte comparisons. Both carry the preceding three bytes across vector boundaries and check truncation with an ASCII sentinel. The `--source-utf8` control keeps the compiled Makoto loops, including the word-at-a-time validator, and uses the same hardware CRC as the automatic build. Both controls call the normal public codec.

The Rust differential covers all 1,112,064 Unicode scalars, 61,224,960 legal, corrupted and truncated cases, 524,288 lead/second-byte combinations, 73,472 block-boundary cases and 32,768 seeded input ranges. Lean checks the scalar and block rules, including truncation and the arm64 lookup classification. [Block proof](../../../formal/lean/Makoto/Utf8.lean) · [Lookup proof](../../../formal/lean/Makoto/Utf8Pairs.lean)

The checked-mode Makoto backend emits C compiled with Apple Clang at `-O3 -fwrapv -fno-strict-aliasing -fno-builtin`. Rust links the release build of the actual Iroha Norito crate with its default SIMD acceleration. Both run in a single native Rust driver and use the existing frame benchmark's alternating order, same user-initiated thread, warm-up, wall clock, thread CPU clock and per-sample checksum comparison. QoS sets a scheduling class and does not pin the thread to a core.

The boundary checks include an exact-fit 65,535-byte compact frame carrying 65,492 text bytes. The native adapter also exercises larger buffers to test the owned value’s capacity. Those larger buffers exceed the source verifier’s slice bound.

## Prevalidated inputs on Apple M4 Max

Both sides rotate through 16 owned inputs and reuse output storage. Preparation, allocation of the inputs and UTF-8 validation happen before timing. Makoto's bounded `Text` uses 65,544 bytes per value on this machine and accepts up to 65,535 bytes. That storage cost matters for many short strings. Rust stores its string bytes in a variable-sized allocation.

The compiler follows the output slice from the writer into the frame checksum. When the copied text is the checksum range's exact suffix, it folds the length prefix and then computes the rest of CRC64-XZ while copying the text. This saves a second read of the destination. Each call recomputes the checksum. The [compiler notes](../../../crates/makoto-cgen/NOTES.md) describe when intervening operations require the copy to finish earlier.

On December 3, 2026, the main comparison used 31 alternating pairs of 8 MiB per implementation. Times below are median nanoseconds per complete compact frame. Speedup divides Rust thread CPU time by Makoto thread CPU time. Makoto took less thread CPU time in all 124 pairs and less elapsed time in 117. Elapsed measurements include scheduling delays on this shared machine.

| Bytes | Text | Makoto CPU | Rust CPU | Speedup | Makoto elapsed | Rust elapsed |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 64 | ASCII | 33.23 | 97.67 | 2.94× | 34.25 | 101.94 |
| 64 | Multilingual | 33.34 | 100.40 | 3.01× | 33.41 | 517.78 |
| 4,096 | ASCII | 171.75 | 301.84 | 1.76× | 171.57 | 304.10 |
| 4,096 | Multilingual | 146.24 | 246.26 | 1.68× | 146.10 | 246.05 |

The run used Apple Clang 21.0.0, rustc 1.99.1 and Iroha `b8a14c8a1257` with the Zstandard dictionary builder enabled. The Makoto compiler SHA-256 was `2deabedc957c009de41644bd67adbc6d7ed2ef90197af1815cdb09d289303d24`. The benchmark Core SHA-256 was `2f1f3f4f428f1311e14566262c487da287dc7a33e58ff01545b311d3cc361d82`.

### Prefix and checksum boundaries

The separate `--prevalidated-sweep` run used 15 alternating pairs of 4 MiB per implementation at each size. It checked the complete output against Rust before timing. Makoto used less thread CPU time in all 390 pairs and less elapsed time in 366. Both clocks favored Makoto by median in each of the 26 cases. The table shows thread CPU nanoseconds per frame.

| Bytes | ASCII Makoto | ASCII Rust | Speedup | Multilingual Makoto | Multilingual Rust | Speedup |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 64 | 32.49 | 99.25 | 3.05× | 29.53 | 92.14 | 3.12× |
| 127 | 36.20 | 99.36 | 2.74× | 36.23 | 106.40 | 2.94× |
| 128 | 29.81 | 95.14 | 3.19× | 29.47 | 98.29 | 3.34× |
| 255 | 38.28 | 98.01 | 2.56× | 43.87 | 108.62 | 2.48× |
| 256 | 39.26 | 112.68 | 2.87× | 35.83 | 116.15 | 3.24× |
| 511 | 54.90 | 104.60 | 1.91× | 64.05 | 117.68 | 1.84× |
| 1,023 | 75.25 | 128.74 | 1.71× | 77.94 | 143.17 | 1.84× |
| 4,095 | 197.10 | 363.65 | 1.85× | 199.67 | 283.69 | 1.42× |
| 4,096 | 175.01 | 296.18 | 1.69× | 171.47 | 284.75 | 1.66× |
| 4,097 | 149.68 | 249.76 | 1.67× | 174.69 | 312.97 | 1.79× |
| 16,383 | 622.88 | 1,155.93 | 1.86× | 702.64 | 1,076.82 | 1.53× |
| 16,384 | 620.93 | 1,169.92 | 1.88× | 633.63 | 1,098.14 | 1.73× |
| 65,492 | 2,619.80 | 5,075.52 | 1.94× | 2,951.83 | 5,748.70 | 1.95× |

These results cover repeated writes of prepared strings on this host. Input construction, other schemas and other processors can change the comparison.

## Raw input and borrowed reads

The `--source-utf8` control used nine alternating pairs of 4 MiB per implementation. The last column disables UTF-8 specialization in a second build of the same generated C. Both builds retain hardware CRC and run the wire checks before timing. Values are median thread CPU nanoseconds per frame.

| Bytes | Text | Operation | Makoto | Rust | Makoto with source UTF-8 loops |
| ---: | --- | --- | ---: | ---: | ---: |
| 64 | ASCII | Encode raw bytes | 26.97 | 99.95 | 45.83 |
| 64 | ASCII | Borrowed decode | 20.54 | 166.66 | 42.23 |
| 4,096 | ASCII | Encode raw bytes | 158.49 | 408.41 | 216.71 |
| 4,096 | ASCII | Borrowed decode | 149.62 | 403.61 | 199.22 |
| 64 | Multilingual | Encode raw bytes | 33.52 | 149.63 | 78.06 |
| 64 | Multilingual | Borrowed decode | 35.47 | 210.59 | 78.09 |
| 4,096 | Multilingual | Encode raw bytes | 667.60 | 3,676.27 | 2,741.74 |
| 4,096 | Multilingual | Borrowed decode | 616.33 | 3,460.82 | 2,393.03 |

Input preparation changes the result. In the separate case where only Rust received prevalidated text, Rust encoded 4 KiB of multilingual text in 246.58 ns and Makoto validated and encoded the same bytes in 670.29 ns. Reusing a Makoto `Text` reduced its time to 148.68 ns in this run.

The [repeated Receipt benchmark](typed_batch.md) measures typed writes of one immutable text with a changing counter.
