# uuid: notes

A Makoto 0.2 port of the parts of the Rust `uuid` crate the middleware uses
(1.29.0 in niue-core and niue-fi-core/backend, 1.26.0 in
niue-core/operator-gateway). New plain directory, untracked.

## Status

Toolchain: `K=/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu`
(frozen). Commands run from `/Users/takemiyamakoto/soramitsudev/makoto`.

| Check | Command | Result |
|---|---|---|
| proofs | `$K --package libraries/uuid check` | passed: 654 obligations (makoto-linear/4), 46 functions, 36 spec functions, 3 lemmas, 40 examples |
| native | `$K --package libraries/uuid test --native` | 40 agree with the interpreter, 0 disagree, exit 0 |
| conformance | `sh libraries/uuid/conformance/compare.sh` | plain build and build with contracts checked: 0 failures (counts below) |

## Used surface (ripgrep over niue-payments `*.rs`)

| Rust | Uses | Port |
|---|---|---|
| `Uuid::new_v4()` | 192 | caller draws 16 bytes (`libraries/getrandom`), then `from_random_bytes` |
| `.as_bytes()` / `Uuid::from_bytes` | (many) / 7 | the `bytes` field / `Uuid { bytes }` |
| `Uuid::parse_str` | 66 | `parse_str` / `parse_into` (1.29.0 set); `parse_into_v1_26` for operator-gateway |
| `.hyphenated()` / `to_string()` | 36+ | `format_hyphenated` (lowercase) |
| `.simple()` | 6 | `format_simple` (lowercase) |
| `.is_nil()` / `Uuid::nil()` | 17 / 5 | `is_nil` / `nil` |
| `.get_version_num()` | 5 | `get_version_num` |
| `Uuid::from_u128` / `.as_u128()` | 6 / 2 | `from_u64_pair` / `as_u64_pair` (see limits) |
| `.braced()`, `.urn()` | 1 each, test only (`niue-makoto/bindings/tests/workload_vs_rust.rs`) | not ported |
| canonical v4 check (`validate_*` in the services) | | `is_canonical_v4`, `parse_canonical(_into)` |

`as_u128`/`from_u128` appear only in the pagination cursors of
`niue-fi-core/backend/src/fi_auth_state.rs:1160,1168` and
`niue-fi-core/backend/src/audit/native.rs:562,571`
(`value.as_u128() as usize - 1`, `Uuid::from_u128((end + 1) as u128)`). With
a 64-bit usize the port is `as_u64_pair(&u).lo` (the `as usize` truncation;
`- 1` must be checked, Rust panics or wraps on a nil cursor) and
`from_u64_pair(0, end + 1)`. The (hi, lo) pair orders exactly as the u128.
`kasumi_state.rs` uses `from_u128(1..9)` in tests only.

## Public API (module `uuid`)

* `struct Uuid { bytes: [u8; 16] }`, `enum Variant { NCS, RFC4122,
  Microsoft, Future }`, `enum ParseError { Invalid }`, `struct U64Pair { hi, lo }`.
* `parse_into(s, out) -> bool`: uuid 1.29.0 `parse_str` accept set into a
  16-byte slice: 32 hex digits; 36 hyphenated (hyphens at 8, 13, 18, 23);
  38 braced; 45 with a `urn:uuid:` prefix in any ASCII case. Hex digits of
  either case. Output unchanged on refusal.
* `parse_into_v1_26(s, out) -> bool`: the same with the 1.26.0 rule (prefix
  `urn:uuid:` lowercase only).
* `parse_canonical_into(s, out) -> bool`: only the lowercase hyphenated
  spelling (`xxxxxxxx-xxxx-xxxx-xxxx-xxxxxxxxxxxx`, `[0-9a-f]`).
* `is_canonical_v4(s) -> bool`: canonical and byte 14 is `4`. Same rule as
  `niue-makoto/workload` `canonical_uuid_v4` / `uuid_text` (no variant
  restriction; checked by the harness).
* `parse_str(s) -> Result<Uuid, ParseError>`, `parse_canonical(s) -> Result<Uuid, ParseError>`.
* `format_hyphenated(bytes, out) -> bool` (36 bytes), `format_simple(bytes, out) -> bool` (32 bytes), lowercase.
* `get_version_num(&u) -> u8` (`bytes[6] >> 4`), `get_variant(&u) -> Variant`.
* `nil() -> Uuid`, `is_nil(&u) -> bool`.
* `from_random_bytes(r: [u8; 16]) -> Uuid`: `Builder::from_random_bytes`
  (what `new_v4` does with its random bytes): byte 6 = `(r[6] & 0x0F) | 0x40`,
  byte 8 = `(r[8] & 0x3F) | 0x80`.
* `as_u64_pair(&u) -> U64Pair`, `from_u64_pair(hi, lo) -> Uuid` (big endian).

## What is proved

* `parse_into`, `parse_into_v1_26`: `true` exactly when the text is in the
  crate's accept set (`accepted(s, any_case)`) and the output has 16 bytes;
  then every output byte is the value of its two hex digits
  (`text_byte`); output unchanged otherwise.
* `parse_canonical_into`: `true` exactly for the canonical spelling, with
  the bytes; `is_canonical_v4` exactly canonical and version digit `4`.
* `format_hyphenated`, `format_simple`: every output byte is the lowercase
  digit (or hyphen) of the right nibble.
* `get_version_num`, `get_variant`, `is_nil`, `nil`, `from_random_bytes`,
  `as_u64_pair`, `from_u64_pair`: exact bit-level results.
* `parse_str`, `parse_canonical`: Ok exactly on the accept set. The bytes of
  the returned `Uuid` are not stated (a field fact of a `Result` payload is
  not usable); use `parse_into` when the proof needs them. The harness checks
  they agree.

## Dropped or changed against the Rust crate

* `as_u128` / `from_u128` dropped: see limits. `as_u64_pair` /
  `from_u64_pair` (both exist in the crate) replace them.
* One error value (`ParseError::Invalid`): the crate's error kinds and
  positions are not reproduced (every call site only tests for failure).
* `new_v4` itself is not here: entropy is the caller's (`libraries/getrandom`).
* Not ported: other versions (v1, v3, v5, v6, v7, v8), `braced`/`urn`
  formatting, uppercase formatting, `Display`/`FromStr`/serde impls (a
  serde string is parsed with `parse_into`), `try_parse_ascii`, `as_fields`.

## Conformance

`conformance/` (`uuid_vectors`) reads `[mode][len][bytes]` records; text
records print the results of `parse_into`, `parse_into_v1_26`,
`parse_canonical_into`, `is_canonical_v4`, `parse_str` and
`parse_canonical`; 16-byte records print both formats, version, variant,
nil, the (hi, lo) pair, the `from_u64_pair` round trip and
`from_random_bytes`. The [reference](conformance/reference/src/main.mkt)
compares them with a transcription of the crate's `try_parse` (1.29.0 and
1.26.0) exactly, then the transcription with one of Python 3.12
`uuid.UUID`: every accepted text must give the same value in
Python, except the counted deliberate difference `urn-case` (a `urn:uuid:`
prefix not in lowercase: the crate accepts, Python does not strip it); texts
Python accepts beyond the crate (`python-lenient`: hyphens anywhere,
`urn:`/`uuid:` alone, unbalanced braces, `_` or `+` that `int(_, 16)` takes)
are counted. Canonical texts must equal `str(uuid.UUID(...))` and vice
versa, and `is_canonical_v4` must equal the workload `uuid_text` rule. Byte
records are compared with `str()`, `.hex`, `int >> 76 & 0xF`, the variant
bits and `uuid.UUID(bytes=r, version=4)`.

```sh
sh libraries/uuid/conformance/compare.sh
```

The script needs the [self-hosted tools](../../toolchain/README.md) and a C11
compiler. `BIN` selects the tools, by default `target/toolchain`. The script
pins the SHA-256 of the records and of the expected lines. Both digests were
computed with Python 3.12.16 from `corpus`, `expected_text` and
`expected_bytes` of `conformance/compare.py` at revision `924fb0a69`.

`SANITIZE=1` adds AddressSanitizer and UndefinedBehaviorSanitizer to every
build. With `SAMPLE=N` as well, only one more build has them. It reads every
Nth record of each kind, the last and longest ones, and all refusals, which
the shared [sampler](../conformance/sample/src/main.mkt) chooses.

The sanitizers have read 92,265 of the 275,065 records with `SAMPLE=10`: every
tenth text, all refusals and all byte records. An earlier sanitized run read
the first 117,787 records. Neither found an error. The full set has not run
with the sanitizers.

Each run (seed 20261218): 250,059 text records (207,800 accepted, 42,259
refused, 50,617 canonical) and 25,006 byte records; deliberate differences
urn-case 51,417, python-lenient 8,998; failures 0.

## Checker limits hit (head-d5d61bd, makoto-linear/4)

* u128 near 2^128: `pub fn k(v: u128) -> u64 { (v / 18446744073709551616) as u64 }`
  with `ensures result as int == v as int / 18446744073709551616` leaves the
  "fits in u64" obligation of the cast open, so `as_u128`/`from_u128` could
  not be given exact contracts.
* A forall nested in a conjunction (`hyphens_at && forall ...`) is refused as
  a premise ("unsupported nested quantifier"), and a forall whose body
  holds an `if`-term (`hi_pos` with an if-chain) runs into "unsupported
  conditional expression" / "universal instantiation traversal" when
  instantiated. Fix: `digits_at` is quantifier-free, four groups of four
  `pair_ok` facts at fixed offsets, each checked by a helper.
* `E0655`: `return f(&mut x)` and `if f(&mut x)` are refused; bind first
  (`let ok = f(&mut out); ok`).
* "inequalities per branch" for 16 equalities in one postcondition
  (`is_nil`): split into `zero4` groups. "number of branches" for an 8-way
  disjunction (`urn:uuid:` in any case): split into head and tail helpers.

## Decisions for the owner

* Callers who need the parsed bytes in a proof use `parse_into`.
* The pagination cursors should move to `from_u64_pair(0, n)` /
  `as_u64_pair(&u).lo` with an explicit check instead of `as usize - 1`.
