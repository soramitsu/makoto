# prost: proto3 wire runtime for Makoto

## Renames and signature changes

- 2026-12-19 (tonic and kasumi_client lane, at the coordinator's request): prost no longer
  imports std's `string` module. Importing it linked `std::string` into every 0.2 package
  of any graph containing prost and charged each for `String::try_clone`, `try_from` and
  `try_push_str` (`uses alloc`), so every package without an `alloc` grant failed with
  E0701 (found by the fi_store lane). New public module `prost_utf8` with the spec
  functions `scalar_width` and `utf8_span` (and the private `cont`), copied textually from
  `makoto/std/text/src/string.spec.mkt`; `utf8_valid`'s contract and the UTF-8 lemmas now
  name `prost_utf8::utf8_span` / `prost_utf8::scalar_width` where they named
  `std::string::…`. No function signature changed. A contract that states
  `std::string::utf8_span` about a prost result no longer follows from prost's contract
  (the definitions are equal by text, not by proof); no package in `makoto/libraries` or
  `niue-makoto` does that (searched 2026-12-19). `conformance/std_utf8_drift.sh` fails when
  the copy and std's definitions differ.

New library (plain directory, untracked). No dependencies, and no carried std module. Wire rules
follow the Rust `prost` crate 0.14.4 (`encoding/varint.rs`, `encoding.rs`), read from
the local cargo registry.

## Status

Toolchain: `K=/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu`.

All results below are for the files as they are now (18 December 2026), with no
other file open in an editor.

| Check | Command (from `libraries/prost`) | Result |
| --- | --- | --- |
| Proofs | `$K --package . check` | passed: 1585 obligations accepted (makoto-linear/4); 70 functions, 27 spec functions, 36 lemmas, 133 examples; 179 s on a loaded machine (`target/check5.log`) |
| Tests | `$K --package . test --native` | 134 of 134 tests and examples passed in the interpreter; 134 agree natively, 0 disagree (`target/test2.log`) |
| Conformance | `sh conformance/compare.sh` | 85,008 cases in each build and 13,730 answers of the C++ parser, 0 mismatches |

The conformance run is from 31 December 2026 with the self-hosted tools.

## Modules and API

### `prost` (reading, keys, scalars)

* `WireError` (`Truncated`, `VarintOverflow`, `NonCanonical`, `InvalidKey`,
  `FieldNumber`, `WireType`, `LengthOverrun`, `Utf8`, `Duplicate`, `UnknownField`,
  `Missing`, `Limit`), `Field { number, wire_type, value, start, end }`,
  `Span { start, end }`, wire-type constants, `MAX_FIELD`, `MAX_VARINT_LEN`.
* Varints: `encoded_len_varint`, `put_varint`, `read_varint(buf, end, &mut pos,
  canonical)`. At most ten bytes; a value above 64 bits (a tenth byte above 1) is
  `VarintOverflow`; `canonical` refuses a redundant trailing zero byte (the Kasumi
  literal traversal's rule). Non-minimal varints are accepted otherwise, as prost does.
* Zigzag and integer views: `zigzag64`, `unzigzag64`, `zigzag32`, `unzigzag32`,
  `varint_to_bool`, `varint_to_u32`, `varint_to_i32`, `varint_to_i64`, `i64_to_varint`.
* Fixed width: `read_fixed32`, `read_fixed64`, `put_fixed32`, `put_fixed64`.
* Keys and fields: `key_len`, `put_key`, `read_field` (key, then the varint, the 4 or
  8 bytes, or the length and payload span), `seek_field` (next field with a given
  number; `Err(Missing)` with `pos` unchanged when the rest of the message has none),
  `count_fields` (bounded skipping of a whole message, with a field limit).
* Packed and strings: `count_packed_varints`, `packed_fixed_count`, `utf8_valid`
  (exactly `prost_utf8::utf8_span`, std's definition copied).

Key rules, as in prost's `decode_key`: a key above `u32::MAX` is `InvalidKey`, wire
types 6 and 7 are `WireType`, field number 0 is `FieldNumber`, a length beyond the
input is `LengthOverrun`.

### `prost_encode` (writing)

`varint_field_len`, `fixed32_field_len`, `fixed64_field_len`, `len_field_len`,
`packed_varints_len` give the exact size; `put_varint_field`, `put_fixed32_field`,
`put_fixed64_field`, `put_len_header`, `put_len_field`, `put_packed_varints` write
into a caller buffer of that size; `push_varint`, `push_key`, `push_varint_field`,
`push_fixed32_field`, `push_fixed64_field`, `push_len_header`, `push_len_field`
append the same bytes to a `Vec<u8>`, reserving the exact size once and leaving the
vector unchanged on allocation failure (`#[err_only_on_alloc_failure]`;
`push_len_field` assembles the field in a scratch vector first). An empty packed run
writes nothing, as prost does. Payload lengths are limited to 2^62 - 1 (`MAX_LEN`).

## What is proved

* Every reader stays inside `buf[pos..end)` (bounds are checked obligations; no
  read can fail), never moves `pos` on error, and returns spans inside the input
  (`field_in`: `old(pos) < start <= end == pos <= end_of_input`).
* `read_varint` succeeds exactly when `varint_ok` holds (the terminator search
  `varint_stop`, the 64-bit bound and the canonical rule), and its value is the
  base-128 value `horner` of the bytes it consumed.
* `read_field` returns the key relation `key_value(number, wire_type) ==` the key
  varint, the varint, fixed (little-endian `le`) or length values, and the span. The
  span facts (`old(pos) < start <= end == pos`) are also stated as separate clauses,
  so callers such as the Kasumi decoders use them without unfolding `field_in`.
* `seek_field` returns a field with the asked number that lies inside the input, or
  `Missing` with `pos` unchanged.
* Every `*_len` equals the bytes the matching `put_*` writes (`result == at + len`),
  and writers change only `[at, result)` (`wrote`); `put_len_field` keeps the payload
  bytes' base-128 view (`horner_keep`).
* Appenders: only that the vector is unchanged when they fail. See "Contracts dropped"
  below for the growth and prefix clauses the checker could not carry.
* Round trips, proved for all inputs (private theorem functions with
  `ensures result`, also run by `test --native`): `varint_roundtrip` (both modes),
  `zigzag64_roundtrip`, `zigzag32_roundtrip`, `int64_roundtrip`, `int32_roundtrip`,
  `fixed32_roundtrip`, `fixed64_roundtrip`, `varint_field_roundtrip` (key and value
  written by `put_key`/`put_varint` read back by `read_varint`).

## Differences from prost

* Groups (wire types 3 and 4) are refused with `WireType`; prost skips them
  (with a recursion limit of 100). proto3 schemas cannot declare groups.
* prost's message-level rules (merging a repeated singular message, last-wins for
  scalars, refusing a declared field with the wrong wire type) belong to the
  message decoders; see `../kasumi_proto`.
* C++ protobuf (protoc) accepts a tenth varint byte above 1 by truncating; this
  library and prost refuse it (`VarintOverflow`).
* C++ protobuf reads keys and length prefixes as 32-bit varints: it refuses one
  padded to more than five bytes, and it drops the high bits of a fifth key byte
  (`9a 80 80 80 66` is field 201326595 to `protoc --decode_raw`). prost and this
  library accept any varint up to ten bytes there and refuse a key above
  `u32::MAX` (`InvalidKey`). Found by the `kasumi_proto` conformance run. This
  package's oracle compares only inputs whose outcome is success, `Truncated`,
  `LengthOverrun` or `FieldNumber`, and its random inputs produced no padded prefix.

## Conformance

```sh
sh libraries/prost/conformance/compare.sh          # from the repository root
sh libraries/prost/conformance/std_utf8_drift.sh   # the copied spec functions
```

`BIN` names the directory of the [self-hosted tools](../../toolchain/README.md) and
`SANITIZE=1` adds AddressSanitizer and UndefinedBehaviorSanitizer.

[compare.sh](conformance/compare.sh) runs every reader and encoder in the
[driver](conformance/src/main.mkt), built with and without the companion contracts,
and compares the answers with a [reference](conformance/reference). The reference is
a proto3 codec written in Makoto from the encoding specification and shares no code
with the library. It first checks its varint reader against a literal transcription of
prost's `decode_varint_slow` on 3,026 inputs.

[cases/protoc.gz](conformance/cases/protoc.gz) holds the answers of the C++ parser of
protobuf 37.0 for the same inputs: whether it accepts each text, and the top-level
field numbers and varint values it shows for 200 encoded messages. They were recorded
with a small C++ program that makes the library calls of `protoc --decode_raw`, and
`protoc` itself gave the same answer for every 338th text and every fifth message. The
reference must agree with all of them.

The digests in the script are those of the Python reference that this one replaced
(`pbref.py` and `compare.py` in this directory at revision `924fb0a69`, seed
20261218, Python 3.12). Its UTF-8 answers came from Python's decoder.
`pbref.py` stays in this directory because `kasumi_proto/conformance` imports it.

Coverage: varints (all ten widths, both modes, overflow, padding, truncation),
`read_field` and `count_fields` on encoded messages, 30 mutations of each, random
bytes and edge keys (tag 0, wire types 3, 4, 6, 7, keys of 2^32 and above, the
largest field number); the encoders on random field lists, with the `*_len`, `put_*`
and `push_*` results compared with each other byte for byte and with the reference;
the C++ parser reading the encoder output; packed varint counting; UTF-8 validation against Python's
decoder (including surrogates, overlongs and code points above U+10FFFF); zigzag.

Cases. Those of the driver run in both builds.

| Comparison | Cases | Mismatches |
| --- | ---: | ---: |
| read_varint | 12052 | 0 |
| push_varint | 2504 | 0 |
| read_field | 30416 | 0 |
| count_fields | 30416 | 0 |
| acceptance by the C++ parser | 13530 | 0 |
| encode (`*_len` / `put_*` / `push_*` vs the reference) | 300 | 0 |
| encoder output read by the C++ parser | 200 | 0 |
| count_packed_varints | 3798 | 0 |
| utf8_valid | 4017 | 0 |
| zigzag | 1505 | 0 |

## Checker notes

### Contracts dropped or changed to get a complete proof

* `push_*` appenders: the clauses "the vector grew by exactly `*_len`", "the old
  bytes are a prefix" (`extends`) and "the new bytes are the varint of `x`" were
  removed. The checker reports "unsupported record or enum expression" for a
  vector's length or contents after `vec_push`/`vec_extend_from_slice`, and
  "unsupported sequence operation" for `subrange` of a vector view. What remains is
  `is_err(result) ==> v@ == old(v)@`. The bytes are checked by conformance instead
  (every appender is compared with its `put_*` writer and with the reference).
* `seek_field` used to return a number-0 field at the end of the message; it now
  returns `Err(Missing)` with `pos` unchanged, which states the same thing without a
  disjunction over the result.
* `read_varint`'s "succeeds if and only if `varint_ok`" is stated as two
  implications.
* `len_field_size` and `len_header_size` return 0 outside `0..2^64`, so the casts in
  them are well formed.

### Checker and language limits met (frozen compiler `head-d5d61bd`)

* E0655: a call with a `&mut` argument must be a statement or the whole right side of
  a `let`/assignment; it cannot be a `match` scrutinee. `f(&mut v)?;` as a statement
  is accepted.
* E0601: executable functions (the round-trip theorems) cannot be called from proof
  code; they are checked by their own `ensures result` and run as tests.
* E0117: `#[err_only_on_alloc_failure]` goes on the declaration in the `.spec.mkt`
  file, not on the body.
* E0121: `Ok(())` is not a pattern (a one-element tuple pattern); use `Ok(_)`.
* E0503: shift amounts must be `u32`.
* E0212: no local reference bindings such as `let s = &p[a..b];`; pass the slice
  expression directly.
* "unsupported record or enum expression": besides vectors, a value obtained with
  `r?` and re-wrapped as `Ok(f)` loses its facts; returning the callee's result
  directly (`let r = callee(...); r`) keeps them. Large records (about 28 leaf
  fields) in error-path claims hit the same limit.
* Native prover bounds (`kotowari/A3-native-linear.md`): 128 surviving branches, 64
  integer columns, 32 integer conditionals, premise selection of at most 40
  hypotheses. Non-recursive spec functions are inlined, so `field_in` (four
  implications and a four-way disjunction) multiplies branches; the fixes were small
  constructor helpers that each establish `field_in` for one wire type, a boolean for
  the wire-type test, and helpers that move a loop or the overflow test out of the
  function (`varint_scan`, `varint_fold`, `field_body`).
* `!=` splits into two branches and chains of `==` tests explode; a tree of `<` tests
  does not. Enumerating an enum's variants works only up to six variants.
* Euclidean division facts across several `/` and `%` steps are refused ("Euclidean
  division traversal"); the byte-level facts are proved with unfolding lemmas
  (`le4_of`, `le_split8`, `le_frame`) instead.
* Recursive spec functions unfold one layer per use, so lemmas such as `horner_keep`,
  `horner_mono` and `wrote_trans` carry the induction.
