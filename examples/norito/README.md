# Norito binary codec in Makoto

This package reads and writes uncompressed Norito v1 frames in the fixed, compact and dense layouts. The codec, CRC64-XZ and schema digest are implemented in Makoto. The Rust reference is a test dependency. The package uses caller-owned buffers and returns `None` for malformed input, a value outside the wire type's range, or insufficient destination space.

From the Makoto repository root, fetch the pinned libraries and measure current native proof coverage. [Pinned libraries](../../libraries/README.md)

```sh
python3 libraries/checkout.py
cargo build --locked -p kamotsu
target/debug/kamotsu --package libraries/norito proof-coverage
```

The sample frames and decodes the UTF-8 string `Norito 誠` under Rust's `alloc::string::String` identity. Signed Norito revision `00df9543` passed independent source verification. Consumer programs also pass their own proof gate before native code emission. [Source verification and reproduction](../../docs/native-proof-tasks.md)

The proof-gated release conformance driver passed all 2,920 obligations. It independently encoded typed values in Makoto and Rust, compared every frame byte, and sent each implementation's output to the other decoder. Against Iroha Rust revision `89227f74` it matched 102 binary frames and ten text literals. Both implementations rejected the same 18 malformed binary inputs and thirteen malformed literals. [Conformance driver](conformance/compare.py)

The Makoto interpreter, checked native executable and release native executable each matched 102 Rust frames byte for byte across the three layouts and agreed with Rust on all 18 binary rejections. The set includes empty collections, 127- and 128-byte strings, a derived enum with tag 300, and a map with numeric keys.

All three Makoto modes also matched ten Rust text literals byte for byte and agreed with Rust on thirteen rejected spellings. This run used the local Rust checkout with canonical checksum parsing and Zstandard dictionary building enabled. Both formatters accept an empty body and both parsers require a nonempty body. A checksum has four uppercase ASCII hexadecimal digits, including leading zeroes. Both parsers accept `x:6#01FE` and reject `x:6#+1FE`. The valid cases cover CRC values `0000` and `FFFF`. The Rust snapshot used for the original Norito certificate accepted a leading plus sign. The current Rust parser checks each checksum digit against the documented alphabet.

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

On the optimized Darwin ARM64 library `a6eb2198…e4cb50`, entry progress proofs and return and memory-effect checks cover all 153 concrete Core entries and all three generated routines under the recorded input and ABI conditions. The interprocedural checks cover all 195 internal transfers, 60 direct Darwin calls and both stack probes. The optimized compact String encoder also has an entry-to-return proof in the exact timed executable. Package-wide S3 still requires composing the source contracts, native execution, memory effects and fault behavior into a complete Saniwa-replayable witness. [Native verification and reproduction commands](../../formal/native/README.md)

## Performance comparison

The release compiler recognizes the CRC loop and selects hardware acceleration automatically. The benchmark checks complete frames from both languages before timing them.

The native benchmark compares checked Makoto with the Rust implementation on prepared 64-byte and 4,096-byte payloads. It checks complete frames before timing. It supports borrowed validation via `--read` and a comparison with hardware CRC disabled via `--portable`. [Native benchmark](benchmark/README.md)

On the M4 Max, both codecs encoded complete compact frames from prevalidated owned strings and reused their output buffers. The proof-gated Makoto release executable beat Rust on the median thread CPU and elapsed times for each of the 44 size and text combinations in the repeat measurement. All 272 process/case medians also favored Makoto on both clocks. Median CPU speedups across processes ranged from 3.20× to 4.54× for 0–63 bytes and 1.48× to 3.49× for 64–65,492 bytes. An earlier run on the same executable included four elapsed-time losses among its process/case medians. [Benchmark method and timings](benchmark/typed.md#release-mode-prevalidated-strings)

For repeated writes, initialize `let mut value = text::empty();` and check the Boolean returned by `text::assign(&mut value, &bytes)`. Success validates and copies the input once. Failure preserves the previous value. Pass `&value` to `encoder::write_text` or `text::write`. Each value reserves 65,535 bytes plus a length and padding. Use `encoder::write_string` when retaining that storage would cost more than validating the next write. Makoto source verification bounds each slice at 65,535 bytes. A compact String frame with a 40-byte header and a three-byte length therefore fits up to 65,492 text bytes in one output slice.

The [literal benchmark](benchmark/literal.md) measures formatting and borrowed parsing with both raw bytes and prevalidated Rust strings. Its scalar control runs the checked Makoto bit loop from the same generated C.

The [Receipt benchmark](benchmark/typed_batch.md) writes compact records with a changing counter and a shared text field. With validated inputs on both sides, 32 receipts with 4 KiB of multilingual text took 143.25 ns of thread CPU time per frame in Makoto and 357.56 ns in Rust on the M4 Max. Each frame has its own checksum.
