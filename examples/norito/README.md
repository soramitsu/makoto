# Norito binary codec in Makoto

This package reads and writes uncompressed Norito v1 frames in the fixed, compact and dense layouts. The codec, CRC64-XZ and schema digest are implemented in Makoto. The Rust reference is a test dependency. The package uses caller-owned buffers and returns `None` for malformed input, a value outside the wire type's range, or insufficient destination space.

From the Makoto repository root, fetch the [pinned libraries](../../libraries/README.md), then run the sample and comparison.

```sh
python3 libraries/checkout.py
cargo build --locked -p kamotsu
target/debug/kamotsu --package examples/norito run
target/debug/kamotsu --package libraries/norito test --native
python3 examples/norito/conformance/compare.py --iroha ../iroha
```

The sample frames and decodes the UTF-8 string `Norito 誠` under Rust's `alloc::string::String` identity. The comparison tool asks the local Rust crate to generate frames, encodes the same typed values independently in Makoto, compares every byte, and sends the Makoto output to the Rust typed decoder. It also presents corrupted frames and malformed payloads with valid checksums to both implementations.

On December 3, 2026, both the Makoto interpreter and checked native executable matched 102 Rust frames byte for byte across the three layouts and agreed on 18 rejections. The set includes empty collections, 127- and 128-byte strings, a derived enum with tag 300, and a map with numeric keys. The comparison was repeated with the local Rust checkout based on Iroha commit `b8a14c8a1257`, with the Zstandard dictionary builder enabled for the wire archive.

Both Makoto modes also matched eight Rust text literals byte for byte and
agreed on twelve rejected spellings. Both formatters can emit an empty body,
which both parsers reject. The checksum uses four uppercase hexadecimal
digits after `#`. Both writers spell the example
`x:6#01FE`. Rust also reads `x:6#+1FE` because its hexadecimal integer parser
accepts a leading plus sign. Makoto requires the canonical four digits. The
driver reports this difference separately from shared rejections.

## Using the codec

Declare the codec under `[dependencies]` in the consuming `Kamotsu.toml` with `norito = { path = "../../libraries/norito" }`, adjusting the relative path for your project. Kamotsu resolves the codec and its SHA-256 and UTF-8 dependencies for interpreted and checked native execution. [Example manifest](Kamotsu.toml) · [Example entry point](src/main.mkt)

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

The [signed Norito revision](https://github.com/soramitsu/makoto-norito/tree/5d44e69281dcc1b52056e0fe1913ba0489f5c8ad) passed all **2,747 source obligations** with none assumed or open. The package requires memory safety, arithmetic safety, functional correctness, concurrency safety and verified dependencies. The proof covers the declared contracts, including SHA-2, SIMD UTF-8, tests and examples.

Independent verification regenerated the goals, replayed every proof without search or cached verdicts and reproduced the canonical Core artifact byte for byte. At stage S0, native code generation remains trusted. The [verification guide](https://github.com/soramitsu/makoto-norito/tree/5d44e69281dcc1b52056e0fe1913ba0489f5c8ad#norito-source-verification) lists the obligations by module, certificate identity, trust boundary and replay commands.

## Performance comparison

The [native benchmark](benchmark/README.md) compares checked Makoto with the Rust implementation on prepared 64-byte and 4,096-byte payloads. It checks complete frames before timing. Pass `--read` for borrowed validation, or `--portable` to compare both implementations with hardware CRC disabled. Run it from the repository root.

The [typed string comparison](benchmark/typed.md) measures complete frames with prevalidated inputs on both sides, raw bytes on both sides and borrowed reads. On the M4 Max the prevalidated Makoto writer used less thread CPU time for both 64-byte and 4 KiB strings in the measured runs with copy and checksum fusion. The comparison excludes constructing either owned input.

For repeated writes, initialize `let mut value = text::empty();` and check the Boolean returned by `text::assign(&mut value, &bytes)`. Success validates and copies the input once. Failure preserves the previous value. Pass `&value` to `encoder::write_text` or `text::write`. Each value reserves 65,535 bytes plus a length and padding. Use `encoder::write_string` when retaining that storage would cost more than validating the next write. Makoto source verification bounds each slice at 65,535 bytes. A compact String frame with a 40-byte header and a three-byte length therefore fits up to 65,492 text bytes in one output slice.

The [receipt benchmark](benchmark/typed_batch.md) writes compact records with a changing counter and a shared text field. For 32 records with 4 KiB of multilingual text, the compiler reduced the number of UTF-8 scans from 33 to one. Each record still has its own checksum. Starting from raw bytes, Makoto took 415 ns of thread CPU time per record and Rust took 628 ns. Median elapsed times were 481 ns and 1,084 ns respectively.

```sh
python3 examples/norito/benchmark/compare.py --iroha ../iroha
```
