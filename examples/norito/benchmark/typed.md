# Typed Norito String frames

The runner includes the public benchmark contracts and selects Makoto’s native `makoto-linear/3` proof profile. Building and running the benchmark works without installing Lean or Elan. Repeated builds can reuse witnesses from `target/norito-benchmark-evidence` after the native checker replays them against the regenerated goals. Use `--norito PATH` to select a library checkout. The `--archived-compiler` option reconstructs the historical benchmark with its original manifest and compiler.

The signed benchmark sources use Norito `00df9543`, SHA-2 `cd075577` and
SIMD UTF-8 `09845600`. Put the corresponding `norito`, `sha2` and `simdutf8`
directories beside each other, then pass the Norito directory to `--norito`.
The earlier catalogue pins `cf2f34d6` and `b6d8dbc2` lack the example pairs
required for `frame::extend_crc_range`, `frame::inspect_header_bounded` and
`sha512::update_prefix`.

Run from the Makoto repository with an adjacent Iroha checkout.

```sh
cargo build --release --locked -p makotoc
python3 examples/norito/benchmark/typed.py --iroha ../iroha --target-slot norito-conformance --makotoc target/release/makotoc --samples 31 --mib 8
python3 examples/norito/benchmark/typed.py --iroha ../iroha --target-slot norito-conformance --makotoc target/release/makotoc --processes 7 --samples 31 --mib 4 --prevalidated-sweep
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

On December 3, 2026, the main comparison used 31 alternating pairs of 8 MiB per implementation. Times below are median nanoseconds per complete compact frame. Speedup divides Rust thread CPU time by Makoto thread CPU time. Makoto took less thread CPU time in 124 of 124 pairs and less elapsed time in 110 of 124.

| Bytes | Text | Makoto CPU | Rust CPU | Speedup | Makoto elapsed | Rust elapsed |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 64 | ASCII | 28.39 | 85.57 | 3.01× | 28.77 | 442.14 |
| 64 | Multilingual | 28.63 | 85.88 | 3.00× | 28.74 | 467.86 |
| 4,096 | ASCII | 144.57 | 252.10 | 1.74× | 145.45 | 251.91 |
| 4,096 | Multilingual | 150.51 | 246.87 | 1.64× | 150.33 | 246.74 |

Both runs used Apple Clang 21.0.0 and rustc 1.99.1 on the same M4 Max. The runner recorded Iroha `de9ae2fce1a75f4b8c59f15b752c1afa5eb6b80e` with local Norito source SHA-256 `c31d97c4472ee7a42f9563b2f60d737c385d9796be53112bd9e28fcc48ab796c`. It linked a private copy of the release Rust library with SHA-256 `4e39cd7fe387e35c92282d5793e1f6ec6e7e51e8f2d37c3ea7be5c51093d5ca8`. The Makoto compiler executable SHA-256 was `5f08b73d674c3aae882003f06eb3b6ebac3f5074675e68ba5809ee9ac144bb47`. The benchmark Core digest was `sha256:2f1f3f4f428f1311e14566262c487da287dc7a33e58ff01545b311d3cc361d82`.

### Checked-mode prevalidated Strings

On December 3, a fresh seven-process run retained the exact executable through `--save-binary`. Its SHA-256 was `08593c519911419f1d049171d93e44dddc3a7b969a6b95144a694c0041c8528f`. Median thread CPU and elapsed times favored Makoto in all 182 process/case combinations. Across the 26 combinations of input size and text, the median of the seven process CPU speedups ranged from **1.42× to 3.01×**. Each implementation reused its output and received prevalidated strings. The [linked verification guide](../../../formal/native/README.md) gives the command for checking the saved executable.

### Release-mode prevalidated Strings

Both codecs receive prevalidated owned strings, write complete compact frames into reusable buffers, and check the same wire bytes. The release compiler inlines Makoto’s compact prefix writer and selects the ARM64 CRC-and-copy routine automatically.

#### Native-proof rebuild on December 4, 2026

The frozen Makoto compiler (`da4b042b…07d0885`) replayed all 2,838 benchmark obligations with its native checker in both compiler invocations. The resulting benchmark executable was byte-identical to the one in the signed-source run below. Its encoder preflight matched the independently verified Norito library Core from published revision `00df9543`. Both implementations used prevalidated strings, checked the complete wire frame and reused their output buffers on the Apple M4 Max.

| Prevalidated UTF-8 bytes | Cases | Fresh processes | Alternating pairs per case and process | CPU medians favoring Makoto | Elapsed medians favoring Makoto | Median CPU speedup across cases |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0–63 | 18 | 5 | 15 × 1 MiB | 90/90 | 90/90 | 3.21×–4.60× |
| 64–65,492 | 26 | 7 | 31 × 4 MiB | 182/182 | 182/182 | 1.44×–3.57× |

Makoto won 6,991 of 6,992 individual thread CPU pairs and 6,528 of 6,992 elapsed pairs. Elapsed time includes scheduler contention on this host. The executable-equivalence checker revalidated all 10 encoder paths against the timed executable, including the nine hardware CRC loops used across input lengths. [Proof and timing checker](../../../formal/native/release/benchmark_equivalence.py)

#### Signed-source build on December 4, 2026

The release compiler built signed Norito revision `995161aa387e12d2e1784e087fb30cce1cf9c2e6`. Both `emit-core` and `emit-c --release` replayed all 2,838 obligations in the typed benchmark, including 81 Lean proofs. Apple Clang 21.0.0 compiled the generated C. Rust 1.99.1 linked the SIMD-enabled Norito release library from Iroha revision `89227f74182d469837296ccf2ff4a7c2b44abbef`.

On the M4 Max, Makoto used less thread CPU time and less elapsed time in every process/case median. Each speedup below is the median Rust-to-Makoto thread CPU ratio across fresh processes for one text size and script mix. The range covers all cases in that sweep.

| Prevalidated UTF-8 bytes | Cases | Fresh processes | Alternating pairs per case and process | CPU medians favoring Makoto | Elapsed medians favoring Makoto | CPU speedup across cases |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0–63 | 18 | 5 | 15 × 1 MiB | 90/90 | 90/90 | 3.20×–4.54× |
| 64–65,492 | 26 | 7 | 31 × 4 MiB | 182/182 | 182/182 | 1.48×–3.49× |

Makoto won 6,990 of 6,992 individual thread CPU pairs and 6,567 of 6,992 elapsed pairs. Elapsed measurements include scheduling delays on this shared host. The release build reproduced the natively checked executable byte for byte, with SHA-256 `aa1ac21d6aefc920517bb39c8489666a7c9772abdecb7debb424494e494e6e42`. The executable comparison covered 332,028 instruction bytes, 14 file-backed sections and 92 loader bindings. [Benchmark and reporting method](../../../formal/native/benchmark_result.py) · [Executable-equivalence checker](../../../formal/native/release/benchmark_equivalence.py)

To reproduce both sweeps with one executable, run the following from the Makoto repo with the selected Norito revision in `libraries/norito`. The runner records the compiler and Rust library hashes in the first log.

```sh
work=target/norito-prevalidated
mkdir -p "$work"
python3 examples/norito/benchmark/typed.py --release --iroha ../iroha --target-slot norito-conformance \
  --prevalidated-sweep short --processes 5 --samples 15 --mib 1 \
  --save-binary "$work/prevalidated" --save-core "$work/benchmark.core.json" > "$work/short.log"
python3 examples/norito/benchmark/typed.py --run-binary "$work/prevalidated" \
  --prevalidated-sweep --processes 7 --samples 31 --mib 4 > "$work/standard.log"
```

For texts of 9–15 bytes, the compiler selects two overlapping eight-byte loads and folds the bytes with ARM64 polynomial multiplication. In an alternating comparison with the previous Makoto lowering, median CPU time for a 15-byte ASCII frame fell from 37.94 to 25.38 ns. For multilingual input of the same byte length it fell from 38.50 to 25.93 ns.

#### Archived build of Norito `cf2f34d6`

On the M4 Max, the signed Norito revision `cf2f34d6` produced the following results with the archived release compiler. Each speedup is the median Rust-to-Makoto thread CPU ratio across fresh processes for one size and text class. The range spans every class in the sweep.

| Prevalidated UTF-8 bytes | Process/case medians favoring Makoto, CPU | Process/case medians favoring Makoto, elapsed | CPU speedup across cases |
| --- | ---: | ---: | ---: |
| 0–63 | 90/90 | 89/90 | 2.76×–4.48× |
| 64–65,492 | 182/182 | 182/182 | 1.46×–3.49× |

The single elapsed loss was the 15-byte multilingual case in the fourth short-string process, at 154.82 ns/frame for Makoto and 154.41 for Rust. Across both sweeps Makoto won 6,992 of 6,992 individual thread CPU pairs and 6,355 of 6,992 elapsed pairs. The timed executable SHA-256 was `5608736b3e351b362fde0dac316b3a5bd5a7648d5f92d7faebdada26df708e4d`. The strict timing gate requires every median to favor Makoto on both clocks. Use `--record-all` on the native verifier to retain and report ties and losses while checking the same machine-code properties.

That archived executable and its reference proof have identical linked code, constants and import bindings. The Core preflight obligation also matches. The encoder therefore inherits the checked frame and termination properties on its stated Darwin ABI domain. [Executable-equivalence checker](../../../formal/native/release/benchmark_equivalence.py)

#### Earlier release at `5d44e692`

On the M4 Max, the release executable produced identical wire bytes and beat Rust in all 182 process/case medians on both thread CPU and elapsed time. Across 13 sizes from 64 through 65,492 bytes and both text classes, the median thread CPU speedup by case ranged from **1.48× to 3.54×**. Makoto won 5,642 of 5,642 individual thread CPU pairs and 5,628 of 5,642 elapsed pairs. Both implementations took prevalidated strings and reused their output buffers. Each of seven fresh processes ran 31 alternating 4 MiB pairs per case.

The short-string sweep covers 0, 1, 2, 7, 8, 15, 16, 31, 32 and 63 UTF-8 bytes. It uses ASCII at every size and includes non-ASCII text at each size from two bytes. In five fresh processes with 15 alternating samples per case, Makoto had the lower median on both clocks in all 90 comparisons. The median CPU speedup across processes ranged from **2.95× to 4.72×** across the 18 cases. Makoto won 1,350 of 1,350 CPU pairs and 1,326 of 1,350 elapsed pairs. The empty string produced a 41-byte frame. Each empty-string sample encoded 1,048,576 frames, the same iteration count as the one-byte case.

```sh
python3 examples/norito/benchmark/typed.py --iroha ../iroha --target-slot norito-conformance \
  --archived-compiler "$compiler" --release --processes 5 --samples 15 --mib 1 \
  --prevalidated-sweep short --save-binary "$work/prevalidated" --save-core "$work/benchmark.core.json" > "$work/short.log"
python3 examples/norito/benchmark/typed.py --run-binary "$work/prevalidated" \
  --prevalidated-sweep --processes 7 --samples 31 --mib 4 > "$work/standard.log"
python3 formal/native/release/benchmark.py --image "$work/prevalidated" \
  --core "$work/release-verified/$archive/build/library.core.json" \
  --benchmark-core "$work/benchmark.core.json" --log "$work/standard.log" \
  --short-log "$work/short.log" --out "$work/prevalidated-complete"
```

| Input bytes | Text | Makoto CPU ns/frame | Rust CPU ns/frame | Median paired-process speedup |
| ---: | --- | ---: | ---: | ---: |
| 0 | ASCII | 16.20 | 77.74 | 4.72× |
| 2 | Multilingual | 21.33 | 89.49 | 4.13× |
| 63 | ASCII | 27.19 | 91.05 | 3.48× |
| 64 | ASCII | 22.00 | 77.50 | 3.54× |
| 64 | Multilingual | 25.13 | 79.97 | 3.51× |
| 4,096 | ASCII | 127.03 | 216.23 | 1.68× |
| 4,096 | Multilingual | 129.31 | 215.41 | 1.70× |
| 65,492 | ASCII | 2,181.64 | 3,702.47 | 1.70× |
| 65,492 | Multilingual | 2,177.73 | 3,708.98 | 1.73× |

Both sweeps timed the same executable, with SHA-256 `46ff1b1147a687fcfe029c5243ff594ce8a881e7491e31ace1b1873169a56b4d`. The runner linked the SIMD-enabled Rust release library `31dc87c1ef8c195ebbb97fa95ef8edf70072a5046f830766a0897d6c62d9d926` at Iroha revision `89227f74182d469837296ccf2ff4a7c2b44abbef`. The [native verification guide](../../../formal/native/README.md#release-mode-library) describes the proof of the frame written by this executable.

### Checked-mode prefix and checksum boundaries

For the saved executable, each process compared the wire bytes and timed 31 alternating pairs of 4 MiB per case. Makoto finished faster in 5,641 of the 5,642 individual pairs on each clock. The table gives median thread CPU nanoseconds per frame across seven processes, with the median of their seven Rust-to-Makoto speedup ratios. Elapsed time includes scheduling delays on the shared host.

| Bytes | ASCII Makoto | ASCII Rust | Speedup | Multilingual Makoto | Multilingual Rust | Speedup |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 64 | 17.57 | 52.45 | 2.99× | 18.07 | 52.75 | 2.94× |
| 127 | 20.57 | 55.40 | 2.72× | 19.89 | 56.80 | 2.76× |
| 128 | 19.11 | 56.84 | 2.99× | 18.99 | 56.30 | 3.01× |
| 255 | 24.38 | 57.57 | 2.35× | 24.35 | 56.98 | 2.36× |
| 256 | 21.99 | 58.56 | 2.69× | 21.93 | 58.17 | 2.68× |
| 511 | 29.91 | 62.45 | 2.06× | 30.41 | 64.29 | 2.09× |
| 1,023 | 40.46 | 72.95 | 1.77× | 41.09 | 73.67 | 1.80× |
| 4,095 | 104.65 | 147.01 | 1.42× | 103.47 | 146.20 | 1.42× |
| 4,096 | 91.92 | 151.65 | 1.63× | 90.86 | 146.24 | 1.62× |
| 4,097 | 88.87 | 155.63 | 1.68× | 92.66 | 155.67 | 1.68× |
| 16,383 | 360.02 | 557.13 | 1.55× | 357.75 | 555.99 | 1.56× |
| 16,384 | 330.89 | 594.08 | 1.75× | 333.82 | 595.70 | 1.73× |
| 65,492 | 1,477.86 | 2,455.73 | 1.68× | 1,489.58 | 2,494.78 | 1.68× |

In the ARM64 CRC64 kernel’s 256-byte loop, each half loads eight 16-byte blocks before copying them. Earlier interleaved loads and stores made the 16,383-byte case sensitive to the destination allocation. On four separately selected slow buffers, holding the addresses fixed and then retiming showed the grouped loads reduced median CPU time by 1.32–1.41×. One faster buffer showed a 6.1% regression against the earlier Makoto kernel. In a separate comparison using identical live buffers for all three implementations, the earlier Makoto loop lost to Rust on three of 144 case medians. The grouped loop beat Rust on all 144. These observations measure allocation effects on this host.

## Raw input and borrowed reads

An earlier `--source-utf8` control used nine alternating pairs of 4 MiB per implementation. The last column disables UTF-8 specialization in a second build of the same generated C. Both builds retain hardware CRC and run the wire checks before timing. Values are median thread CPU nanoseconds per frame.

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
