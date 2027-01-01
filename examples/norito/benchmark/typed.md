# Typed Norito String frames

## Self-hosted measurements

Use a [bootstrapped seed](../../../toolchain/README.md#start-without-rust),
Python 3 and Clang. Run from the repository root. The [launcher](typed.py)
uses the [pinned package sources](../../../toolchain/norito-pinned). Use
`--seed PATH` to supply a different bootstrap compiler.

```sh
bench=examples/norito/benchmark/typed.py
python3 -IB "$bench" --source-check
python3 -IB "$bench" --controls-only --check
python3 -IB "$bench" --source-utf8 --samples 2 --mib 1
work=$(mktemp -d)
python3 -IB "$bench" --prevalidated-sweep --samples 2 --mib 1 \
  --save-binary "$work/strings" > "$work/standard.log"
python3 -IB "$bench" --run-binary "$work/strings" --samples 2 --mib 1 \
  --prevalidated-sweep short > "$work/short.log"
```

The [String driver](string_workload.mkt) compares raw writes, writes
from a retained `Text` and borrowed reads with an
[independent compact codec](typed_reference.mkt). Both implementations
reuse fixed-size output buffers. The driver checks every byte, the borrowed
offset, a separately owned decode, tail preservation, invalid UTF-8,
truncation, checksum failures and both sides of the 65,535-byte Text bound.
Each sweep rotates sixteen strings per size and script. The short and
standard sweeps cover 18 and 26 cases. `--controls-only` runs all 704 inputs
without timing. `--check` adds ASan and UBSan. See also the
[Receipt driver](typed_batch.md).

`--source-check` runs the [client](typed.mkt) and unmodified package tests
with the client's [contracts](typed.spec.mkt). The seed recognizes the
entry point without the companion's bare main declaration. The timed
build [stages](typed_client.py) the same client as an imported module.
To avoid repeated prefix checks and the recursive model depth bound on
large inputs, temporary copies of the package use explicit
[copy, backpatch, UTF-8 and CRC bindings](typed_kernel.mkt).
`--source-utf8` repeats the workload with a Makoto loop over the package's
UTF-8 block predicate. The reference always uses the standard library's
scalar UTF-8 validator and an independent CRC table. These measurements
include seed runtime checks and cannot establish native release speed.

The [sweep checker](../../../formal/native/timings/src/main.mkt) recognizes
the new `Reference` columns. It records `"reference":"makoto"` and names
the time of the second implementation `reference_ns_per_frame`. Use
`--record-all` to retain losses. Archived Rust timing reports retain
their original fields. Run the checker regression with
`sh formal/native/timings/test.sh --seed target/toolchain/makoto-seed`.

For the migration check, the new driver also ran against the archived
Makoto adapter object from the signed-source `89fda356` comparison and a
fresh build of its generated C. Both matched the archived sizes, iteration
counts and checksums on both clocks across all 44 sweep cases. The short
sweep used one MiB and the standard sweep used four MiB. The rebuilt
object differed in the SDK and deployment target fields of
`LC_BUILD_VERSION` (27.3 here, 27.2 in the archive). This comparison
does not reproduce the signed binary or renew its proof qualification.

## Package compiler and signed sources

The seed performs runtime checks. For a release, supply the matching package
compiler with `--makotoc PATH --release`. This separate mode still calls
`emit-core` and `emit-c --release` with the benchmark contracts and
`makoto-linear/3`. A rejection stops the build. `--save-core` saves the
client's Core. The driver and reference still use the seed. The optional
`--archived-compiler` selects the earlier client without the companion
contracts. Replaying an old image identity requires that exact archived
executable, Core and log.

The signed benchmark sources use Norito `00df9543`, SHA-2 `cd075577` and
SIMD UTF-8 `09845600`. Put the corresponding `norito`, `sha2` and `simdutf8`
directories beside each other, then pass the Norito directory to `--norito`.
The earlier catalogue pins `cf2f34d6` and `b6d8dbc2` lack the example pairs
required for `frame::extend_crc_range`, `frame::inspect_header_bounded` and
`sha512::update_prefix`.

The staged `0.1.0-proof-compiler.3` ARM64 macOS compiler replayed all 2,838
String obligations natively during both Core and release C emission. With
Lean, Lake and Elan outside the tool search path, the benchmark completed its
wire checks and a 1 MiB timed sample against Rust Norito.

Changing the error result in `encode_text`'s postcondition from zero to one
left `main::encode_text#s9.postcondition.1`,
`main::@example3#d.example.2` and `main::@example4#d.example.2` open.
`emit-c --release` returned 1 with no C output.

## Historical cross-language measurements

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

The [Makoto differential test](../conformance/utf8.mkt) runs separately with
the [self-hosted compiler](../../../toolchain/README.md#start-without-rust).
It needs no Rust toolchain or Iroha checkout. From the repository root, after
bootstrapping, run both kernel selections.

```sh
python3 examples/norito/conformance/utf8.py
python3 examples/norito/conformance/utf8.py --portable
```

The [launcher](../conformance/utf8.py) binds the test call to the same
[C kernel](../../../crates/makoto-cgen/src/utf8.c) used in the historical
benchmark. The default uses Clang to select the host implementation.
`--portable` forces the scalar kernel. Both run direct Makoto examples first
and delegate invalid ranges to the Makoto library.
`--source` runs the [pinned Makoto validator](../../../toolchain/norito-pinned/simdutf8/src/simdutf8.mkt)
directly for every case, including its runtime contracts, which takes longer.
Use `--seed PATH` for another seed. A local simdutf8 package supplied with
`--library PATH` implies `--source` and cannot be combined with `--portable`.

An independent scalar decoder reconstructs code points and rejects overlong
encodings, surrogates, out-of-range values and truncated input. Each run
compares 1,112,064 Unicode scalars, 61,224,960 legal, corrupted and truncated
cases, 524,288 lead/second-byte combinations, 73,472 block-boundary cases,
32,768 seeded input ranges and three maximum-index cases. These runs test
the selected implementation directly. Selection by the legacy compiler is
outside their scope. Lean checks the scalar and block rules, including
truncation and the arm64 lookup classification.
[Block proof](../../../formal/lean/Makoto/Utf8.lean) · [Lookup proof](../../../formal/lean/Makoto/Utf8Pairs.lean)

The checked-mode Makoto backend emits C compiled with Apple Clang at `-O3 -fwrapv -fno-strict-aliasing -fno-builtin`. Rust links the release build of the actual Iroha Norito crate with its default SIMD acceleration. Both run in a single native Rust driver and use the existing frame benchmark's alternating order, same user-initiated thread, warm-up, wall clock, thread CPU clock and per-sample checksum comparison. QoS sets a scheduling class and does not pin the thread to a core.

The boundary checks include an exact-fit 65,535-byte compact frame carrying 65,492 text bytes. The native adapter also exercises larger buffers to test the owned value’s capacity. Those larger buffers exceed the source verifier’s slice bound.

## Prepared String entry points on Darwin ARM64

On an Apple M4 Max, the standalone executable and the one-call shared-library adapter encoded complete compact frames faster than Rust in every measured size and text case by median thread CPU time. The general library API took longer than Rust at 4,096 bytes with both tested input placements. Both codecs received already-owned, prevalidated inputs and reused their output buffers. Rust called `norito::core::to_bytes_in::<String>` on every iteration. A speedup above 1 means Rust took more time.

| Timed Makoto entry | UTF-8 bytes | Cases faster by CPU | CPU speedup by case | Individual CPU pairs favoring Makoto |
| --- | ---: | ---: | ---: | ---: |
| Standalone executable, short sweep | 0–63 | 18/18 | 3.25×–4.47× | 1,350/1,350 |
| Same executable, standard sweep | 64–65,492 | 26/26 | 1.48×–3.58× | 5,639/5,642 |
| One shared-library call, fixed 16-byte schema | 0–65,535 | 26/26 | 1.37×–3.48× | 904/910 |
| Three public calls, contiguous Makoto Text values | 0–65,535 | 24/26 | 0.87×–2.44× | 1,270/1,430 |
| Same three calls, individually allocated Makoto Text values | 0–65,535 | 22/26 | 0.87×–2.41× | 569/702 |

The executable (`aa1ac21d…94e6e42`) links the benchmark consumer and encoder directly. The short sweep used five fresh processes with 15 pairs per case. The standard sweep used seven with 31 pairs. Each case speedup is the median of the per-process CPU speedups. All 272 process/case medians favored Makoto on both clocks. The sweeps omit a separate multilingual case at zero and one byte.

The shared libraries were measured in separate runs. Both cycled through 16 owned inputs at each of 0, 8, 32, 118, 119, 120, 127, 128, 256, 1,024, 4,096, 16,384 and 65,535 bytes in two corpora. The empty strings coincide. Each case speedup is the median of its paired Rust/Makoto ratios. The loops alternate which codec runs first and check equal frame lengths and checksum-byte sums. Before timing, each member of the corpus must produce the same complete frame as Rust and decode to the original String. The raw CSV files retain every CPU and elapsed pair, including ties and losses. The shared-library ABI can supply the 65,578-byte destination required for a 65,535-byte compact String. The standalone source-level sweep bounds the complete output slice at 65,535 bytes.

The one-call adapter (`89fda356…5b20418`) exports `makoto_encode_prepared` and accepts a readable 16-byte schema and a Text prepared before timing. Its five processes ran seven pairs per case. All 130 process/case CPU medians favored Makoto. Six CPU pairs and 136 elapsed pairs favored Rust. The differential check also compares the full destination against the three-call API across alignments, capacities and schema contents. It agreed on 672 successes and 2,364 refusals, and both APIs rejected three invalid Text preparations. [One-call timing driver](fixed_prevalidated.py) · [Output comparison](fixed_prevalidated_diff.py)

The three-call library (`25b4ccf4…6e268cb`) invokes `encoder::start`, `encoder::write_text` and `encoder::seal` through its public entry table. With five processes and eleven pairs, contiguous Makoto Text values lost to Rust at 4,096 bytes in both corpora. With three processes and nine pairs, individually allocated Makoto Text values also lost at 1,024 bytes in both corpora. The one-call adapter allocates each Text individually, and compiling the consumer with its encoder permits inlining across the source calls. Both allocation layout and generated code affect this comparison. [Three-call timing driver](public_prevalidated.py)

A separate three-call measurement added 512, 2,048, 3,072, 6,144 and 8,192 bytes. Three fresh processes each ran twelve triplets per case with Rust, the qualified public library and an experimental Makoto copy variant in all six possible orders. The two Makoto implementations used the same input and output addresses. Counting the qualified image alone, contiguous placement won 25/36 CPU case medians (0.75×–2.39×) and 25/36 elapsed medians. Individual allocation won 23/36 CPU case medians (0.66×–2.38×) and 24/36 elapsed medians. Both placements lost in both corpora at 3,072, 4,096 and 6,144 bytes. The qualification archive retains the observations in `public-copy-experiments-25b4ccf4/qualified-base-vs-rust.csv`.

### Replaying the libraries and checking the measurements

The table above records the historical comparison with Iroha `89227f74`.
The current [Makoto driver](prevalidated.mkt) uses the [independent Compact
encoder](typed_reference.mkt) for both shared-library comparisons. Each
side prepares sixteen owned strings before timing and reuses fixed slices.
The launcher checks alternate schemas, invalid alignment, short buffers,
retained inputs and the final destination. The `reference_` CSV columns
record the independent encoder. New measurements have their own reference
identity and cannot be combined with the historical Rust measurements.

Use a [bootstrapped seed](../../../toolchain/README.md#start-without-rust),
Clang, Python 3.12 and the signed-source qualification archive on Darwin
ARM64. The `strict.json` receipt supplies the two original Core identities.
The commands below reuse the archived images. They do not rebuild the
library or regenerate proofs.

```sh
s=target/norito-native/source-migration-candidate/signed-source
exe_dir="$s/prevalidated-signed-shift-q0Sj95eK"
pub="$s/public-string-boundaries-25b4ccf4"
proof="$s/prepared-onecall-89fda356/prepared-library.json"
out=$(mktemp -d "${TMPDIR:-/tmp}/norito-prepared.XXXXXXXX")

for placement in contiguous individual; do
  case "$placement" in
    contiguous) processes=5; pairs=11 ;;
    individual) processes=3; pairs=9 ;;
  esac
  python3.12 -IB examples/norito/benchmark/public_prevalidated.py --placement "$placement" \
    --image "$pub/release/library.dylib" --core "$pub/library.core.json" --build "$pub/release/build.json" \
    --processes "$processes" --pairs "$pairs" --out "$out/three-$placement"
done

python3.12 -IB examples/norito/benchmark/fixed_prevalidated.py \
  --prepared-proof "$proof" \
  --public-image "$pub/release/library.dylib" --public-core "$pub/library.core.json" \
  --public-build "$pub/release/build.json" --reference "$exe_dir/strict.json" \
  --three-call-receipt "$out/three-contiguous/report.json" \
  --image-sha256 89fda356e9b4b4023e5466e8fd419c618189f2f8f8c44aef0f2fb825f5b20418 \
  --processes 5 --pairs 7 --out "$out/fixed"

sh formal/native/release/prepared_library_timings.sh --seed target/toolchain/makoto-seed \
  --proof "$proof" --timings "$out/fixed/fixed-prevalidated.json" \
  --out "$out/verified-timings.json"
sh formal/native/release/prepared_timings/test.sh --seed target/toolchain/makoto-seed
```

With `--check` on both launchers, ASan and UBSan instrument the callers.
The measurement checker binds the driver inputs, CRC source and both
reference identities, checks the raw samples and replays the summaries.
The three runs matched the 1,430 contiguous, 702 individual and 910
fixed-schema archived rows on case order, input lengths, output capacities,
operation counts and checksum sums. Their timing values are host-specific.

### Rebuilding and qualifying the fixed adapter

For a new build replace `--prepared-proof "$proof"` with
`--norito "$s/native-source-release/norito" --makotoc "$compiler"` using the
matching installed package compiler. The driver requires the pinned image
digest and both canonical Core identities. A changed build fails before
timing. To qualify a newly selected image, run the independent verifier
against that image and the exact sources used to build it.

The fixed-schema driver saves the timed library, raw paired CSVs and the compiled benchmark in the directory named by `fixed-prevalidated.json`. To prove that exact library, pass it to `prepared_library.sh --image`. The verifier replays the signed source Ofuda, checks the consumer during both Core and release-C emission, and compares its relinked library byte-for-byte with the supplied image. It checks the three C exports and models the prepared encoder’s frame bytes, checksum and termination with valid disjoint ABI loans, defined nonwrapping addresses and a returning Darwin `bzero`. The link uses `cc -dynamiclib -Wl,-no_fixup_chains -Wl,-install_name,@rpath/libnorito_onecall.dylib` with the verified consumer’s `bridge.o`. [Native adapter verifier](../../../formal/native/release/prepared_adapter/README.md)

```sh
run=$(jq -er '.directory' "$out/fixed/fixed-prevalidated.json")
source_dir="$s/frozen-native-qualification/proofs-co24h16_/source"
sh formal/native/release/prepared_library.sh --package "$s/native-source-release/norito" \
  --compiler "$s/release-uuid-portable-85/makotoc" --kamotsu "$s/native-toolchain/target/release/kamotsu" \
  --ofuda "$source_dir/norito.ofuda" --core "$source_dir/norito.core" \
  --image "$out/fixed/$run/adapter/libnorito_qualified.dylib" --out "$out/fixed-native-proof"

sh formal/native/release/prepared_library_timings.sh --seed target/toolchain/makoto-seed \
  --proof "$out/fixed-native-proof/prepared-library.json" \
  --timings "$out/fixed/fixed-prevalidated.json" \
  --out "$out/fixed-native-proof/verified-timings.json"
sh formal/native/release/prepared_timings/test.sh --seed target/toolchain/makoto-seed
python3.12 -B examples/norito/benchmark/test_fixed_prevalidated.py
formal/native/benchmark_result_tests.sh
```

The executable report tests build the Makoto checker with `kamotsu` and run it against a temporary Git checkout. To validate a build log directly, use `examples/norito/benchmark/rust_reference.sh check LOG CHECKOUT RLIB`.

The fixed-schema regression suite checks that ties survive aggregation, that missing, duplicated and nonfinite measurements fail, and that the raw CSV files match the three-call report identities. The executable report suite checks iteration counts, both clocks’ correspondence to the same timed output, retention of losses and Rust build identities. The executable-equivalence verifier accepts `--require-faster` when every process/case median must favor Makoto on both clocks. The shared-library reporting commands preserve all outcomes. [Timing regression tests](test_fixed_prevalidated.py) · [Executable report tests](../../../formal/native/benchmark_result_tests.sh)


## Prevalidated inputs on Apple M4 Max

Both sides rotate through 16 owned inputs and reuse output storage. Preparation, allocation of the inputs and UTF-8 validation happen before timing. Makoto's bounded `Text` uses 65,544 bytes per value on this machine and accepts up to 65,535 bytes. That storage cost matters for many short strings. Rust stores its string bytes in a variable-sized allocation.

The compiler follows the output slice from the writer into the frame checksum. When the copied text is the checksum range's exact suffix, it folds the length prefix and then computes the rest of CRC64-XZ while copying the text. This saves a second read of the destination. Each call recomputes the checksum. The [compiler notes](../../../toolchain/cgen/README.md#loops) describe when intervening operations require the copy to finish earlier.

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

Makoto won 6,991 of 6,992 individual thread CPU pairs and 6,528 of 6,992 elapsed pairs. Elapsed time includes scheduler contention on this host. The executable-equivalence checker revalidated all 10 encoder paths against the timed executable, including the nine hardware CRC loops used across input lengths. [Proof and timing checker](../../../formal/native/release/benchmark_equivalence.sh)

A second timing run used the same executable (`aa1ac21d…94e6e42`), the same two sweeps and 12 fresh processes. Makoto again won all 272 process/case medians on both clocks. The median CPU speedup across cases was 3.26×–4.51× for 0–63 bytes and 1.45×–3.42× for 64–65,492 bytes. Makoto won 6,991 of 6,992 individual CPU pairs and 6,390 of 6,992 elapsed pairs. To check new timings from a retained executable, pass the original compiler output to `benchmark_equivalence.sh --build-log`, the two new timing logs to `--log` and `--short-log`, and `--require-faster` to enforce the median comparison.

A third run on the same M4 Max won all 272 size/process medians on both clocks. Across cases, median thread CPU speedups were 3.31×–4.70× for 0–63 bytes and 1.45×–3.52× for 64–65,492 bytes. Makoto won 6,989 of 6,992 individual CPU pairs and 6,927 of 6,992 elapsed pairs. The verifier matched the original build to Iroha revision `89227f74`, the local Rust crate’s source digest `c31d97c4…ab796c` and the linked release archive `31dc87c1…9d926`. Supply `--rust-checkout` and `--rust-rlib` together to repeat those checks. A fourth run won all 272 process/case medians on both clocks. Median CPU speedups by case were 3.35×–4.71× for short strings and 1.49×–3.61× for the standard sweep. Of the 6,992 paired samples, all CPU samples and 6,991 elapsed samples favored Makoto. The single elapsed loss came from the 16,383-byte ASCII case, whose process median was 319.99 ns for Makoto and 505.21 ns for Rust. [Build identity checker](rust_reference.sh)

The compiler with automatic signed right-shift maps (`03e83ff2…47d46940`) replayed all 2,838 benchmark obligations using `makoto-linear/3`. Its ordinary release build reproduced the standalone timing executable `aa1ac21d…94e6e42` byte for byte. Five fresh short-sweep processes and seven standard-sweep processes favored Makoto on all 272 medians on both clocks. Median thread CPU speedups by case were 3.25×–4.47× for 0–63 bytes and 1.48×–3.58× for 64–65,492 bytes. Makoto won 6,989 of the 6,992 individual thread CPU pairs and 6,668 of the 6,992 elapsed pairs.

#### Signed-source build on December 4, 2026

The release compiler built signed Norito revision `995161aa387e12d2e1784e087fb30cce1cf9c2e6`. Both `emit-core` and `emit-c --release` replayed all 2,838 obligations in the typed benchmark, including 81 Lean proofs. Apple Clang 21.0.0 compiled the generated C. Rust 1.99.1 linked the SIMD-enabled Norito release library from Iroha revision `89227f74182d469837296ccf2ff4a7c2b44abbef`.

On the M4 Max, Makoto used less thread CPU time and less elapsed time in every process/case median. Each speedup below is the median Rust-to-Makoto thread CPU ratio across fresh processes for one text size and script mix. The range covers all cases in that sweep.

| Prevalidated UTF-8 bytes | Cases | Fresh processes | Alternating pairs per case and process | CPU medians favoring Makoto | Elapsed medians favoring Makoto | CPU speedup across cases |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0–63 | 18 | 5 | 15 × 1 MiB | 90/90 | 90/90 | 3.20×–4.54× |
| 64–65,492 | 26 | 7 | 31 × 4 MiB | 182/182 | 182/182 | 1.48×–3.49× |

Makoto won 6,990 of 6,992 individual thread CPU pairs and 6,567 of 6,992 elapsed pairs. Elapsed measurements include scheduling delays on this shared host. The release build reproduced the natively checked executable byte for byte, with SHA-256 `aa1ac21d6aefc920517bb39c8489666a7c9772abdecb7debb424494e494e6e42`. The executable comparison covered 332,028 instruction bytes, 14 file-backed sections and 92 loader bindings. [Benchmark and reporting method](../../../formal/native/timings/src/main.mkt) · [Executable-equivalence checker](../../../formal/native/release/benchmark_equivalence.sh)

To exercise the same two workloads with the current Makoto driver, set
`compiler` to the matching package compiler and use the selected Norito
revision in `libraries/norito`. The new reference changes the executable
identity and the meaning of the comparison column.

```sh
work=target/norito-prevalidated
mkdir -p "$work"
python3 examples/norito/benchmark/typed.py --release --makotoc "$compiler" \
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

That archived executable and its reference proof have identical linked code, constants and import bindings. The Core preflight obligation also matches. The encoder therefore inherits the checked frame and termination properties on its stated Darwin ABI domain. [Executable-equivalence checker](../../../formal/native/release/benchmark_equivalence.sh)

#### Earlier release at `5d44e692`

On the M4 Max, the release executable produced identical wire bytes and beat Rust in all 182 process/case medians on both thread CPU and elapsed time. Across 13 sizes from 64 through 65,492 bytes and both text classes, the median thread CPU speedup by case ranged from **1.48× to 3.54×**. Makoto won 5,642 of 5,642 individual thread CPU pairs and 5,628 of 5,642 elapsed pairs. Both implementations took prevalidated strings and reused their output buffers. Each of seven fresh processes ran 31 alternating 4 MiB pairs per case.

The short-string sweep covers 0, 1, 2, 7, 8, 15, 16, 31, 32 and 63 UTF-8 bytes. It uses ASCII at every size and includes non-ASCII text at each size from two bytes. In five fresh processes with 15 alternating samples per case, Makoto had the lower median on both clocks in all 90 comparisons. The median CPU speedup across processes ranged from **2.95× to 4.72×** across the 18 cases. Makoto won 1,350 of 1,350 CPU pairs and 1,326 of 1,350 elapsed pairs. The empty string produced a 41-byte frame. Each empty-string sample encoded 1,048,576 frames, the same iteration count as the one-byte case.

For the earlier linked proof, use the archived executable, benchmark Core
and both logs together under `$work`. The historical results depend on
the exact image that produced the logs.

```sh
formal/native/release/benchmark.sh --image "$work/prevalidated" \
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
