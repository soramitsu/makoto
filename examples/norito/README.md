# Norito binary codec in Makoto

This package reads and writes uncompressed Norito v1 frames in fixed,
compact and dense layouts. The codec, CRC64-XZ and schema digest are
implemented in Makoto. The package uses caller-owned buffers and returns
`None` for malformed input, out-of-range values or insufficient space.

## Frame and literal conformance

Run from the repository root with Python 3.12, a C11 compiler and a
[bootstrapped seed](../../toolchain/README.md#start-without-rust).

```sh
python3.12 -IB examples/norito/conformance/compare.py
```

The [launcher](conformance/compare.py) uses the [pinned packages](../../toolchain/norito-pinned)
by default. Pass `--norito libraries/norito` to compare a separate local
checkout and its declared SHA-2 and SIMD UTF-8 dependencies. Use
`--seed PATH` to select an existing self-hosted compiler.

The [independent reference](conformance/reference.mkt) generates the
original 142 vectors in Makoto. Its [frame encoder](conformance/reference_frames.mkt),
[typed decoder](conformance/reference_decode.mkt) and [literal routines](conformance/reference_literals.mkt)
use the standard library. The [client](conformance/driver.mkt) uses the
Norito package. Each implementation decodes the other's output. Both
must reproduce the 102 frames and ten literals byte for byte and agree
on all 18 binary and 13 literal refusals. The formatted empty body
counts as a parse refusal. Checksums require four uppercase hexadecimal
digits, including leading zeroes. The inputs include `0000`, `FFFF`,
`x:6#01FE` and the refused spelling `x:6#+1FE`.

The launcher pins the vector stream, original generated Makoto program
and complete reply transcript against the archived comparison with Iroha
`89227f74182d469837296ccf2ff4a7c2b44abbef`. Only the seed variant adds
transitive module declarations, moves a match into a local binding and
renames a shadowed variable. The optional `--iroha PATH` checks that the
historical commit is present locally. No external checkout is needed
for the default run.

## Separate proof and ABI checks

The original proof-gated release driver passed 2,920 obligations.
The interpreter, checked native and release native executables each
matched the Iroha implementation on the same corpus. Coverage includes
empty collections, 127- and 128-byte strings, a derived enum with tag
300 and a map with numeric keys. The seed comparison checks runtime
behavior. It does not replay those release proofs.

To exercise the original generated application with existing tools,
select `--backend interpreter` or `--backend native` with `--kamotsu PATH`,
or `--backend release` with `--makotoc PATH`. Use `--backend all` with
both tools to include those three checks alongside the seed. For a
specific release, supply its matching `--norito PATH` and source closure.

The sample frames and decodes the UTF-8 string `Norito 誠` with the
`alloc::string::String` identity. Signed Norito revision `00df9543`
passed independent source verification. To measure current proof coverage
with a matching installed Kamotsu, fetch the [pinned libraries](../../libraries/README.md)
and run `kamotsu --package libraries/norito proof-coverage`. See the
[source proof tasks](../../docs/native-proof-tasks.md) for qualification.


## Public String writer

The [Makoto driver](conformance/public_string_abi.mkt) calls the six
public Text and Writer entries via the [ABI adapter](conformance/writer_abi.c).
The [launcher](conformance/public_string_abi.py) checks the Core types and
signature, image digest and build receipt. It requires a byte-for-byte
match with the 7,044 archived CSV rows. For each library, 587 text lengths,
two corpora and six alignments produced 14,088 successful writes identical
to the independent encoder and 7,044 one-byte-short refusals with the
buffer and cursor preserved.

On Darwin ARM64, use the [seed](../../toolchain/README.md#start-without-rust)
and set `archive` to the directory containing the signed-source library's
`library.core.json`, `checked` and `release`. Add `--check` to instrument
the caller with ASan and UBSan. See also the
[shared-library timings](benchmark/typed.md#replaying-the-libraries-and-checking-the-measurements).

```sh
work=$(mktemp -d)
for mode in checked release
do
  python3.12 -IB examples/norito/conformance/public_string_abi.py \
    --core "$archive/library.core.json" --image "$archive/$mode/library.dylib" \
    --build "$archive/$mode/build.json" --out "$work/$mode"
done
```

## Public frame reader

The [Makoto driver](conformance/public_frame_reader.mkt) checks
`frame::open_frame` against an independent [String codec](conformance/aligned_string.mkt).
The [launcher](conformance/public_frame_reader.py) checks the complete CSV
against the archived Iroha comparison at `89227f74`. It maps the three
`reference_` column names back to their historical names for that check.
The reference models the original framed String view's 64-byte padding limit.
All 64 otherwise valid cases with 88 bytes of padding pass structural and
payload checks but fail the view check. Another 48 structurally valid
frames contain invalid String payloads.

Run from the repository root with the [seed](../../toolchain/README.md#start-without-rust).
The source run uses a temporary copy of the pinned reader. For payloads over
255 bytes it uses a [slicing-by-16 CRC](benchmark/crc_reference.mkt) to avoid
recursive checks of every prefix. The independent reference uses the bitwise
CRC from the standard library.

```sh
reader=examples/norito/conformance/public_frame_reader.py
python3 -IB "$reader"
python3 -IB "$reader" --check
```

On Darwin ARM64, set `archive` to the directory containing the original
`library.core.json` and the `checked` and `release` subdirectories. The
[ABI adapter](conformance/reader_abi.c) calls the unchanged image after
checking its build receipt, Core, entry inventory and signature. The driver
checks 684 comparable cases and 60 ABI-only refusals. Both input slices,
their descriptors and the surrounding bytes must remain unchanged.
`--check` instruments the driver and adapter. It leaves the image intact.
These are runtime checks. Source proof verification remains separate.

```sh
work=$(mktemp -d)
for mode in checked release
do
  python3.12 -IB "$reader" --core "$archive/library.core.json" \
    --image "$archive/$mode/library.dylib" --build "$archive/$mode/build.json" \
    --out "$work/$mode"
done
```

## Using the codec

Declare the codec under `[dependencies]` in the consuming `Kamotsu.toml` with `norito = { path = "../../libraries/norito" }`, adjusting the relative path for your project. The compiler resolves the codec and its SHA-256 and UTF-8 dependencies as part of the complete program it must verify. A library proof does not discharge new obligations in its consumer. [Example manifest](Kamotsu.toml) · [Example entry point](src/main.mkt)

| Module | Public interface |
| --- | --- |
| [encoder](../../libraries/norito/src/encoder.spec.mkt) | Typed write operations update the root cursor, preserve write failures, and track the compact length flag through nested fields. `seal` emits a frame only after every field is closed. |
| [payload](../../libraries/norito/src/payload.spec.mkt) | Little-endian words, signed and nonzero integers, 128-bit limb pairs, IEEE float bit patterns, Booleans, Unicode scalars, validated UTF-8 strings, byte vectors and fixed byte arrays. Includes length and count prefixes, field spans, enum tags, options and results. |
| [collections](../../libraries/norito/src/collections.spec.mkt) | Counted, bounded traversal of sequences and key/value pairs. The final entry must end exactly at the supplied boundary. |
| [frame](../../libraries/norito/src/frame.spec.mkt) | Writes the NRT0 header and alignment padding, and validates magic, version, flags, schema hash, payload size, padding and CRC64-XZ. A successful open returns the payload offset and the declared layout. |
| [text](../../libraries/norito/src/text.spec.mkt) | Owns a validated UTF-8 string for repeated writes. |
| [literal](../../libraries/norito/src/literal.spec.mkt) | Formats UTF-8 `tag:body#HHHH` text with CRC-16 and parses a checked body span. The parser requires a nonempty body and four uppercase hexadecimal checksum digits. |
| [sha256](../../libraries/norito/src/sha256.spec.mkt) | Computes the 16-byte frame identity from the exact root-frame name. A schema with a frame projection uses the projected name. |

Pass the desired layout and archived alignment to `encoder::start`. Share one writer and frame buffer across all field writes. Fields are written directly into that buffer. When a compact length prefix grows, `finish_field` shifts its payload to make room. After all fields are closed, `encoder::seal` computes the checksum and writes the header in place. A failed seal leaves the buffer as it was at entry, including any payload already written. Rust clears the compact flag when the payload never emits a per-value compact length, and the Makoto writer applies the same rule. The lower-level `frame::write_frame` accepts a prepared payload in a separate buffer.

Supply the root's Rust archived alignment and the number of initialized input bytes to the frame reader. For dense frames the payload starts at byte 40 for every alignment. The CRC checks for accidental corruption. The payload decoder establishes whether the bytes are a value of the declared type.

On reads, `at` is inclusive and `end` is exclusive. A field or string returns offsets into the original buffer. Pass the field's own end to its child decoder and check that the child consumes that entire span. At the root, check that the decoded value ends at the frame's used length. For a map, encode keys in strictly increasing order under the schema's comparison and check that ordering on decode.

Use `begin_field` and `finish_field` to encode nested fields in place. They handle compact prefixes that grow when a field reaches 128 bytes. A derived struct is the concatenation of its fields in declaration order. A derived enum adds its tag before its variant fields. A direct fixed byte-array field in a derived record has one field prefix followed by raw bytes. A standalone fixed byte array uses `write_array`, whose minor-0 layout frames each byte. [The conformance driver](conformance/driver.mkt) includes a typed enum and a collection reader.

## Coverage

The package targets the uncompressed binary format. Rust also provides Zstandard-compressed frames, JSON, columnar and streaming codecs, and Rust derive macros. These surfaces are outside this package.

## Verification

Source verification of signed Norito revision `00df9543`, SHA-2 revision `cd075577` and SIMD UTF-8 revision `09845600` regenerated 2,804 obligations across 409 source files. Saniwa independently replayed every proof object, reported zero open obligations and an empty assumption ledger, and reproduced the canonical Core library byte for byte. The Core identity is `sha256:f578fa16548253868a9e55483144320685cb8c29185eaa7d3a96c55f2ba6c79b`. This S0 certificate covers the declared source contracts, dependencies, tests and examples.

On the optimized Darwin ARM64 library `a6eb2198…e4cb50`, entry progress proofs and return and memory-effect checks cover all 153 concrete Core entries and all three generated routines under the recorded input and ABI conditions. The interprocedural checks cover all 195 internal transfers, 60 direct Darwin calls and both stack probes. The public library Text encoder has a proof from successful UTF-8 assignment through its hardware checksum and final frame, including the 65,535-byte maximum. The exact timed executable has a separate entry-to-return proof. Package-wide S3 still requires composing the source contracts, native execution, memory effects and fault behavior into a complete Saniwa-replayable witness. [Native verification and reproduction commands](../../formal/native/README.md)

## Performance comparison

The release compiler recognizes the CRC loop and selects hardware acceleration automatically. The benchmark checks complete frames from both languages before timing them.

The native benchmark compares checked Makoto with the Rust implementation on prepared 64-byte and 4,096-byte payloads. It checks complete frames before timing. It supports borrowed validation via `--read` and a comparison with hardware CRC disabled via `--portable`. [Native benchmark](benchmark/README.md)

On the Apple M4 Max, both codecs emitted complete compact frames from prevalidated owned strings into reused buffers. The standalone release executable beat Rust on all 44 size and text cases, with median thread CPU speedups of 3.25×–4.47× on the short sweep and 1.48×–3.58× on the standard sweep. The fixed-schema one-call shared-library adapter beat Rust on all 26 measured case medians, at 1.37×–3.48×, and won 904 of 910 individual CPU pairs.

Through the general shared library's three public calls, Makoto won 24 of 26 case medians with contiguous Text storage and 22 of 26 with individually allocated Text values. Rust was faster on the 4,096-byte ASCII and multilingual cases in both placements and on the 1,024-byte cases with individual allocations. A separate 18-length comparison found Rust faster at 3,072, 4,096 and 6,144 bytes in both corpora and both placements. The comparison used signed Norito revision `00df9543` and Rust Iroha revision `89227f74`. [CPU and elapsed measurements, timing reproduction and exact-image proof](benchmark/typed.md#prepared-string-entry-points-on-darwin-arm64)

For repeated writes, initialize `let mut value = text::empty();` and check the Boolean returned by `text::assign(&mut value, &bytes)`. Success validates and copies the input once. Failure preserves the previous value. Pass `&value` to `encoder::write_text` or `text::write`. Each value reserves 65,535 bytes plus a length and padding. Use `encoder::write_string` when retaining that storage would cost more than validating the next write. Makoto source verification bounds each slice at 65,535 bytes. A compact String frame with a 40-byte header and a three-byte length therefore fits up to 65,492 text bytes in one output slice.

The [literal benchmark](benchmark/literal.md) measures formatting and borrowed parsing with both raw bytes and prevalidated Rust strings. Its scalar control runs the checked Makoto bit loop from the same generated C.

The [Receipt benchmark](benchmark/typed_batch.md) writes compact records with a changing counter and a shared text field. With validated inputs on both sides, 32 receipts with 4 KiB of multilingual text took 143.25 ns of thread CPU time per frame in Makoto and 357.56 ns in Rust on the M4 Max. Each frame has its own checksum.
