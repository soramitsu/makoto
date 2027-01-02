# serde_json for Makoto 0.2: working notes

Status: library complete and checked; see "Status" at the end (kept current).

Run the checks in a disposable copy of `libraries/serde_json`.
Set `K` to the absolute path of an installed Makoto Kamotsu and give it
a private `XDG_CACHE_HOME`.

- check: `$K --package . check`
- native tests: `$K --package . test --native` then `grep -B1 differs` on the log
- conformance (each builds its own driver natively; `P=/opt/homebrew/bin/python3.12 -I`):
  - `$P conformance/compare.py --kamotsu $K --backend native` (scanner,
    reader, canonical form and writer against Python's `json`;
    `--backend interpreter` for the slow back end, `--random N --seed S` for
    random documents)
  - `$P conformance/float/compare_float.py --kamotsu $K` (json_float)
  - `$P conformance/debug/compare_debug.py --kamotsu $K` (json_debug)
  - `$P conformance/message/compare_message.py --kamotsu $K` (json_message;
    checks the ordered error texts against the pinned upstream data)
  - `$P conformance/serde/compare_serde.py --kamotsu $K` (rule S2 with
    json_serde: typed positions and texts, both wordings)
  - `$P conformance/oracle_selftest.py` (the oracle against serde_json's tests)

## Checking the independent JSON data

The comparisons run offline. The [error table](conformance/message/error-codes.json)
preserves the 23 display strings and their declaration order from
serde_json 1.0.151. The debug model reads the Unicode 17.0.0
[compressed tables](conformance/debug/unicode_17_tables.json) and
[uncompressed test ranges](conformance/debug/unicode_17_test_data.json)
separately. Each reader verifies the SHA-256 before parsing. The two
representations agree on all five properties for all 1,111,936 non-ASCII
scalars. Table generation still uses the compressed lookups.

To review the original sources, run the following in the repository’s
`libraries/serde_json` directory. Supply a Makoto seed, the `src` directories
of serde_json 1.0.151 and serde_core 1.0.229, and the `library` directory
of the 1.99.1 standard library source distribution with its tests.

```sh
sh conformance/audit.sh "$SEED" "$SERDE_JSON_SRC" "$SERDE_CORE_SRC" "$LIBRARY"
```

The [Makoto reader](conformance/audit.mkt) checks all ten original files
and all three extracts by SHA-256. It reads the supplied files as data.
A missing or changed file fails the review. Before archiving, the original
checks found all 48 message fragments and 28 debug fragments in these files.
Review source changes and regenerate independent extracts before updating
a pin. Do not derive expectations from the library under test.

## Renames and signature changes (2026-12-19; lands in one step)

No public name is renamed, no public signature changes, no public struct
changes. The module list grows from 4 to 8 (`json_float`, `json_debug`,
`json_message`, `json_serde` added), which moves every consumer's C type
numbering once. New structs: `json_serde::Unexpected` (public),
`json_float::Dec`, `json_debug::Scalar`, `json_message::Suffix`,
`json_message::Parsed` (private). No new module imports `std::string` or
`std::collections`; `json_scan::ignore_end` and `json_serde::ignore`/`raw_end`
are the only new functions that use `alloc`.

### Text for AGENTS.md (the coordinator pastes it at landing)

To go under "Text and time", after chrono's entry. The time and the
re-verified totals are filled in at landing from
`target/logs/landed/land.out`.

> **serde_json grew from 4 to 8 modules on 2026-12-19 HH:MM**
> (`json_float`, `json_debug`, `json_message`, `json_serde`). They give
> serde_json 1.0.151's exact error texts and positions, " at line L column C"
> included, for request decoders: rule S2 and the recipe are at the top of
> `serde_json/NOTES.md`. No public name or signature changed, but existing
> functions changed behaviour:
>
> - `json_read::u64_value` and `i64_value` refuse `-0` with `ERR_FLOAT`
>   (serde's typed path reads it as -0.0), and give `ERR_FLOAT` for an
>   integer beyond u64/i64.
> - `u128_value` refuses any minus.
> - Integer and string error offsets moved to serde's index minus one.
>
> Where Rust reads a stored body through `from_value`, `-0` is 0, so a
> package that relied on `u64_value` reading `-0` as 0 must now accept the
> exact token `-0` itself: kyc_vault (`vjson`, `vreq`, `vresp`), core
> (`core_encode` `policy_read_inner`) and operator_gateway (`gw_json`
> `need_u64`/`need_u32`/`need_i64`). The list per consumer, with file and
> line, is "What each known consumer must change" in `serde_json/NOTES.md`.
>
> The longer module list moved every consumer's type numbering. A package
> without padding may meet C0712 (`mk_s128` above).
>
> Re-verified in place after landing: (totals).

### Behaviour changes in existing functions

Offsets are `JsonError.offset`. Every row was produced by running the landed
library and this version on the input (`target/scratch/diff_rows.py`).

| Function | Input | Before | After |
|---|---|---|---|
| `json_read::u64_value` | `-0` | `Ok(0)` | `Err{ERR_FLOAT, 1}` |
| `json_read::i64_value` | `-0` | `Ok(0)` | `Err{ERR_FLOAT, 1}` |
| `json_read::u128_value` | `-0` | `Ok(0)` | `Err{ERR_RANGE, 0}` |
| `json_read::i128_value` | `-0` | `Ok(0)` | `Ok(0)` (unchanged) |
| `json_read::u64_value`, `i64_value` | `18446744073709551616` | `Err{ERR_RANGE, 0}` | `Err{ERR_FLOAT, 19}` |
| `json_read::u64_value`, `i64_value` | `-9223372036854775809` | `Err{ERR_RANGE, 0}` | `Err{ERR_FLOAT, 19}` |
| `json_read::u64_value` | `-1` | `Err{ERR_RANGE, 0}` | `Err{ERR_RANGE, 1}` |
| `json_read::i64_value` | `9223372036854775808` | `Err{ERR_RANGE, 0}` | `Err{ERR_RANGE, 18}` |
| `json_read::u64_value`, `i64_value` | `1.5` | `Err{ERR_FLOAT, 0}` | `Err{ERR_FLOAT, 2}` |
| `json_read::u128_value` | `-1.5` | `Err{ERR_FLOAT, 0}` | `Err{ERR_RANGE, 0}` |
| `json_read::u128_value`, `i128_value` | `1.5` | `Err{ERR_FLOAT, 0}` | `Err{ERR_FLOAT, 1}` |
| `json_read::u128_value` | `340282366920938463463374607431768211456` | `Err{ERR_RANGE, 0}` | `Err{ERR_RANGE, 38}` |
| `json_scan::string_end` | `"\q"` | `Err{ERR_ESCAPE, 1}` | `Err{ERR_ESCAPE, 2}` |
| `json_scan::string_end` | `"\u12` (input ends) | `Err{ERR_ESCAPE, 1}` | `Err{ERR_EOF, 5}` |
| `json_scan::string_end` | `"\u12G4"` | `Err{ERR_ESCAPE, 1}` | `Err{ERR_ESCAPE, 6}` |
| `json_scan::string_end` | `"\uDC00"` | `Err{ERR_SURROGATE, 1}` | `Err{ERR_SURROGATE, 6}` |
| `json_scan::string_end` | `"\uD800\u0041"` | `Err{ERR_SURROGATE, 1}` | `Err{ERR_SURROGATE, 12}` |
| `json_scan::string_end` | `"\uD800\uDC0G"` | `Err{ERR_SURROGATE, 1}` | `Err{ERR_ESCAPE, 12}` |
| `json_scan::string_end` | `"\uD800\uDC0` (input ends) | `Err{ERR_SURROGATE, 1}` | `Err{ERR_EOF, 12}` |
| `json_scan::string_end` | `"a<FF>b"` | `Err{ERR_UTF8, 2}` | `Err{ERR_UTF8, 4}` (the closing quote) |
| `json_scan::string_end` | `"<FF>\q"` | `Err{ERR_UTF8, 1}` | `Err{ERR_ESCAPE, 3}` |
| `json_scan::string_end` | `"<FF>` (input ends) | `Err{ERR_UTF8, 1}` | `Err{ERR_EOF, 2}` |
| `json_scan::parse` | `["\q"]` | `Err{ERR_ESCAPE, 2}` | `Err{ERR_ESCAPE, 3}` |

The rules behind the table:

- **Integers** (`json_read`): `u64_value` and `i64_value` refuse `-0` with
  `ERR_FLOAT`, because serde_json reads `-0` as the float -0.0 (de.rs 509-528,
  quoted below); an integer beyond u64 or below i64 is also `ERR_FLOAT`
  (serde converts it to f64). `u128_value` refuses any leading minus with
  `ERR_RANGE` at the minus (de.rs `do_deserialize_u128`); `i128_value` keeps
  `-0` as 0. Offsets are now serde's position minus one: the last byte of the
  number for `u64`/`i64`, the `.`/`e` for a 128-bit fraction, the last digit
  for a 128-bit overflow, the minus for `u128`.
- **Strings** (every function that scans a string token: `json_scan::parse`,
  `value_end`, `string_end`, `token`; `json_read::raw`, `get`, `required`,
  `string*` on spans that were not validated; `json_canon` and
  `json_write::raw` on bad input): the offset is the byte serde blames
  (serde's index minus one), not the opening quote; `\u` with fewer than four
  bytes before the end is `ERR_EOF`; a bad hex digit in the second escape of a
  pair is `ERR_ESCAPE`; invalid UTF-8 is reported at the closing quote, so a
  later escape or control-character error in the same string, or the end of
  input, wins.
- Everything else (numbers outside strings, structure, depth, `json_canon`
  output, `json_write` output) is unchanged; the 7575-record conformance run
  passes with only the `-0` expectation of the dump format updated.
  `json_canon`'s receipt profile still accepts `-0` (written `0`): it no
  longer goes through `i64_value` for it.

**Type numbering.** Because the module list grows from 4 to 8, every
consumer's C type numbering moves once. A package without a 129-enum padding
module (or `aa_<lane>_pad` package) may meet C0712 `mk_s128` at
`test --native` or `build` (`check` is unaffected): see "`mk_s128`" in
`libraries/AGENTS.md` (lines 202-235), cases 1 and 1b, before reaching for
the fix-only compiler.

### What each known consumer must change

**To prepare against this version before it lands**, point the staging
manifest's serde_json dependency at the copy. Kamotsu takes only relative
paths (O0005). From a package directly under `niue-makoto/services/` it is

```
serde_json = { path = "../../../../makoto/libraries/serde_json/target/work/serde_json" }
```

From a nested package (a conformance client, `fi_models/wire`), add one
`../` per extra level. The copy is
`/Users/takemiyamakoto/soramitsudev/makoto/libraries/serde_json/target/work/serde_json`.
It is frozen until landing, and landing copies exactly its files, so a result
against it holds for the landed library. After landing, switch back to the
usual path (`../../../../makoto/libraries/serde_json`).

From a read-only survey of the service packages on 2026-12-19 (file:line
evidence spot-checked; only jsonwebtoken was run against this version). Who
reads `-0` as 0 on purpose matters: serde gives `-0` as the integer 0 on the
`from_value` path (a stored body read through `Value`: `-0` becomes the
Number `"0"`, number.rs 762-791, then `deserialize_u64` reads 0) and as the
float -0.0 on the typed `from_slice` path.

| Consumer | What it must change when this lands |
|---|---|
| kyc_vault | `vjson.mkt` `number_class` (152-171), `vreq.mkt` content u64 branch (433-447) and `vresp.mkt` `ev_u64` (551-561) rely on `i64_value`/`u64_value` reading `-0` as 0 (serde's `arbitrary_precision` class for `-0` is I64(0), de.rs 938-954): accept the exact token `-0` as 0 there, or `vjson.spec.mkt:229` (`number_class(b"-0", 0, 2) == 2`) and `:385` (`content_kind(b"-0", 0, 2) == 4`) fail. `scan_string`/`scan_number` (vjson.mkt 107-150) take `json_scan` offsets as serde's index: add 1, or use `serde_string_end`/`serde_number_end`. Its float placeholder F1 can use `json_message::put_unexpected`. |
| torii_adapter | Nothing in code: both `u64_value` calls (`tad_status.mkt:164`, `tad_envelope.mkt:93`) sit behind its own leading-digit check. NOTES 183-184 ("reads `-0` as 0 by design") become stale. |
| fi_store | Nothing in code: `u64_token` (`fst_wire.mkt:52-59`, `fst_doc.mkt:86-93`) refuses a leading `-` before `u64_value`; `1.5` and 2^64 stay refusals (only kind and offset change, which it never compares). Comments `fst_wire.mkt:50-51`, `fst_doc.mkt:84-85` and NOTES 182-185, 232-233 become stale. |
| fi_models/wire | None of its 28 differences (10 time bound, 18 duplicate key) is about error text, so none goes away by itself. The three recovery endpoints (`decode_start` for `/start`, `decode_finish` for `/complete` and `/recover`) can now answer `Json deserialize error: <serde text>` once rewritten as one left-to-right walk per rule S2 with `json_serde` and `json_message`. `unsigned_value` (`fi_wire.mkt:79-98`) tests `-` first: unaffected. |
| fi_cases | Replace `FAULT_PENDING_FLOAT` / `PENDING float` (`fcs_json.mkt:492-525`) with `json_serde::number`, `visit_unsigned` and `json_message::invalid_type`; its model needs zmij texts: `{"expected_revision":1.5}` is ``invalid type: floating point `1.5`, expected u64 at line 1 column 24``, `-0` gives `` `-0.0` `` at column 23, 2^64 gives `` `1.8446744073709552e+19` `` at column 41. Its `fcs_kasumi.mkt` u64 reads (63, 122, 265, 340, 383) now refuse `-0`, as typed Rust does. |
| core | (1) `core_json` texts: use `json_message`, and fix `conformance/reference.py`: `rust_float_display` prints Rust `{}` (`-9223372036854776000.0`) where serde prints zmij (`-9.223372036854776e+18`): these are the 8 `flat-float-text` records; `core_bodies.spec.mkt:62` expects `18446744073709552000.0` (serde: `1.8446744073709552e+19`); both print `unit value` where serde 1.0.151 prints `null` (error.rs 469, test.rs 2278). (2) `core_encode.mkt:705-706` (`policy_read_inner`) reads the stored policy with `u64_value`; Rust reads it through `from_value`, where `-0` is 0: accept `-0` there. (3) `pending_serde_json` (`main.mkt:275`, `make_redemption`) also waits on core_native's `RedemptionReviewV1`. |
| fi_admin | Replace the `pending_serde_error_text` marker (`manifest/src/fad_manifest.spec.mkt:71`, 135-143, examples 155-160; `manifest/conformance/compare.py:91`; `http/conformance/routes_check.py:95`) with `json_message` text from an S2 walk of each document type; DateTime fields still need chrono's `ParseError` text. |
| operator_gateway | Stored-record readers `need_u64`/`need_u32`/`need_i64` (`gw_json.mkt:154-185`: `decode_otp_record`, `decode_admission`, `decode_credential`) rely on `-0` reading as 0, as Rust's `from_value` does (its `compare.py:131-151` uses `int("-0")` and mutates `0` to `-0` at 1219): accept the exact token `-0` there. |
| jsonwebtoken; `decode_claims` in core and operator_gateway | No change. A numeric claim (`exp`, `nbf`, `iat`) given as `-0`, `-0.0`, `1.5`, `1e3`, `18446744073709551616` or `-1` is refused before and after, as Rust jsonwebtoken 10.4.0 refuses it (`numeric_type` gives FailedToParse, then MissingRequiredClaim; `validation.rs` 199-203, 267-279, 362-398). jsonwebtoken against this version (a scratch copy pointing at it): check 12528 obligations; native 701 of 701 agree; its conformance 8073 records all match, OpenSSL cross-check 1630 agree, 0 disagree. Same outcomes against the landed library. |
| core_fees, fi_auth, core_kagemusha | Nothing: they refuse `-0` before `u64_value`/`i64_value` (`fees_json.mkt` `member` u64 path, `fees_kasumi.mkt:119`, `fia_jwt.mkt:72`, `fia_proof.mkt:84`) or only compare the result with 1 (`ckg_ta_install.mkt:85`). The comment `fees_json.spec.mkt:15` becomes stale. |

**Coordinator's correction, 2026-12-23 19:10.** The table above answers "does
this landing change the package", not "does the package read `-0` as the Rust
does". Two rows are wrong on the second question, found by the packages' own
lanes today, by reading (nothing compiled yet):

- fi_store: `u64_token` refuses a leading `-` at seven stored-body fields. The
  Rust reads those bodies with `from_value`, where `-0` is 0.
- core_fees: `FeeStatementCheckpoint.height` and `.next_sequence` and
  `Guard.height` are read with `from_value` (`niue-core/src/kasumi_state.rs:564`)
  and the port refuses `-0`. It fails closed. Its other integers are typed from
  text and agree.

fi_auth and core_kagemusha have not been re-read yet. The rule and the two
source lines (`de.rs:938` through a `Value`, `de.rs:519` typed from text, in
Kasumi's fork with `arbitrary_precision`) are in `libraries/AGENTS.md`, "State
on 2026-12-23". This library has the typed-from-text reader only.

### Getting serde's exact error text (new modules)

All texts are serde_json 1.0.151's `Error` Display, including " at line L
column C". Buffers: a syntax message is at most 119 bytes; each data message
states its bound in its contract (`json_message.spec.mkt`).

- **Syntax error of a whole body**: `json_scan::serde_parse(data)` returns
  `Err(JsonError{kind: SE_..., offset: serde_index})`; then
  `json_message::syntax_message(data, e.kind, e.offset, out, 0)`.
  Example: `[1,]` gives `trailing comma at line 1 column 4`.
- **Typed decoding (rule S2 below)**: walk the body with `json_serde`
  (`peek`, `open`, `next_key`, `string`, `colon`, `next_element`,
  `close_map`, `close_seq`, `end`); every step's `Err` is a syntax error for
  `syntax_message`. Data errors:
  - wrong type at `p`: `u = json_serde::invalid_type(data, p, arbitrary)?`, then
    `json_message::invalid_type(out, 0, u.kind, u.bits, text, b"u64")` and
    `json_message::put_position(data, u.end, out, n)`; `text` is the decoded
    string for `UNEXPECTED_STR` (`json_read::string` on `[u.start, u.end)`),
    else empty. Example: `"abc"` for a u64 gives
    `invalid type: string "abc", expected u64 at line 1 column 5`.
  - a number for an integer field: `u = json_serde::number(data, p)?`;
    `json_serde::visit_unsigned(u, 255)` (or `visit_signed(u, min, max)`)
    says ok / invalid type (`json_message::invalid_type`) / invalid value
    (`json_message::invalid_value`), positioned at `u.end`. Example: `-0` for a
    u64 gives `invalid type: floating point `-0.0`, expected u64 at line 1 column 2`.
  - missing, unknown, duplicate field: `json_message::missing_field`,
    `unknown_field`, `duplicate_field`, positioned at
    `json_serde::after_map(data, pos)`. Example: `{"amount":1}` without `memo`
    gives `missing field `memo` at line 1 column 12`.
  - wrong array length: `json_message::invalid_length`, at `after_seq`.
- **`json_float`**: `from_parts` is serde's decimal-to-f64 conversion without
  `float_roundtrip`; `shortest` writes a float as serde's error text does
  (zmij: `1.8446744073709552e+19`). Services do not call it directly;
  `json_message::put_unexpected` does.
- **`json_debug`**: `debug_str` is Rust's `str` Debug escaping, used by
  `put_unexpected` for strings. Services do not call it directly.
- fi_core's backend prints `Json deserialize error: ` before the text (no JSON
  error handler is installed; see "Which wording is mine").

## Error positions (2026-12-19)

**What changed.** The library now reports every error where serde_json
1.0.151 does. Two conventions, both exact:

- `serde_` functions (`json_scan::serde_parse`, `serde_value_end`,
  `serde_string_end`, `serde_number_end`, `ignore_end`, and all of
  `json_serde`) return serde's own index: `SliceRead.index` for `error()`,
  `min(len, index + 1)` for `peek_error()`. `json_message::put_position` turns
  it into " at line L column C" (line = 1 + LF bytes before it, column = bytes
  since the last LF; CR is an ordinary byte, so CRLF counts one line).
- The older functions keep their coarse `ERR_` kinds and report the byte serde
  blames, so serde's index is `min(offset + 1, len)` for syntax errors.
  `json_scan::coarse(se_code)` maps an `SE_` code to its `ERR_` kind.

The serde codes are `json_scan::SE_EOF_LIST` (32) to `SE_RECURSION_LIMIT`
(54), in `ErrorCode` order; `SE_MESSAGE` (55) is a custom message.

**Rule S2: how a service decoder must read a body to give serde's error.**
serde_derive and de.rs consume the body strictly left to right and stop at
the first error; nothing is validated ahead. So a decoder must not run
`serde_parse` (or `json_scan::parse`) first and then decode: a type error
early in the body has to win over a syntax error later in it. Walk it once:

1. Root: `p = peek(data, 0)?`, decode the value, then `end(data, after)?`
   (trailing characters).
2. Struct (`{`): `open(data, p, room)?` (room starts at `json_scan::SERDE_DEPTH`
   and drops by one per enclosing container), then loop
   `k = next_key(data, i, first)?`; `}` ends it; else `e = string(data, k)?`,
   match the decoded key; unknown key with `deny_unknown_fields`:
   `unknown_field` at `after_map(data, e)`; repeated known key:
   `duplicate_field` at `after_map(data, e)`; then `colon(data, e)?` and the
   value (an unknown key without `deny_unknown_fields`: `ignore(data, v)?`).
   After `}`: a required field never seen is `missing_field` at
   `after_map(data, i)`, in declaration order (the first missing one);
   Optional fields and fields with declared defaults use those defaults. A struct
   given as an array (`[`) reads the fields in order; too few elements is
   `invalid_length(n, "struct Name with N elements")` at `after_seq`.
3. Data errors raised inside an object or array (missing, unknown, duplicate
   field, invalid length) are positioned where serde's index stands after
   `end_map`/`end_seq` ran: `after_map`/`after_seq`. A data error from a
   scalar (`invalid type`, `invalid value`) is positioned right after the
   scalar token: `Unexpected.end`. An array or object given for a scalar is
   positioned at its bracket (`Unexpected.end == start`, column = index, so
   `[1]` for a u64 is `column 0`).
4. Scalars: `u64`..`u8`, `i64`..`i8`: if the byte at `p` is `-` or a digit,
   `number(data, p)?` then `visit_unsigned`/`visit_signed`; otherwise
   `invalid_type(data, p, arbitrary)?` and report it (a syntax error inside the
   token, such as `tru`, wins). `f64`: `number` then `float_bits`. `u128`,
   `i128`: `u128_value`/`i128_value` (a following `.5` is left for the
   enclosing step to refuse). `bool`, `String`, `()`: `literal`/`string`, or
   `invalid_type`. `serde_json::Value`: `value_end`. `RawValue`: `raw_end`.
   `IgnoredAny`: `ignore`.
5. `Option<T>`: `null` (via `literal`) is `None`; any other byte is `T`.
6. Externally tagged enum: `"Name"` is a unit variant (a non-unit variant
   named this way is `invalid type: unit variant, expected ...` with no
   position at all: serde prints no " at line"); `{` opens
   `variant_key(data, i)?`, the name, `colon`, the content, then
   `close_enum(data, e)?`; an unknown name is `unknown_variant` at the index
   right after the name's closing quote (no whitespace skipped). Any other
   first byte is `ExpectedSomeValue` (`peek_error`).
7. Expected texts (serde_core visitors): `u8`...`u64`, `i8`...`i64`,
   `u128`, `i128`, `f64`, `a boolean`, `a string`, `a character`, `unit`,
   `option`, `a sequence`, `a map`, `struct Name`, `enum Name`,
   `tuple variant Name::V`, `struct variant Name::V`.

**API added for S2**: `json_serde` (navigation steps with serde's codes and
indices, typed number reading and serde_core's visitor decisions, the
`Unexpected` record) and `json_message` (every text, with proved length
bounds). `json_float` and `json_debug` are its internals.

**core_json**: `core` carries its own copy of serde positions in
`core_json`; it is meant to switch to these functions. Its expected float
texts such as `-9223372036854776000.0` contradict serde 1.0.151, which prints
floats in errors with zmij (error.rs 465-479): `-9.223372036854776e+18`.

### Source lines this rests on (serde_json 1.0.151, the Kasumi vendor copy)

- read.rs 421-430 `position_of_index`: line = 1 + count of `\n` before the
  start of the line, column = `i - start_of_line`; read.rs 573-581
  `position` uses `self.index`, `peek_position` uses
  `cmp::min(self.slice.len(), self.index + 1)`.
- error.rs 337-346 `fix_position`: only an error whose line is 0 gets the
  position. An existing position is preserved.
- de.rs 441-443 `fix_position` uses `self.error(code)`, the current index.
- de.rs 509-528 `parse_number` negates the signed interpretation of the
  significand with wrapping arithmetic. A nonnegative result, including
  negative zero, selects the negated floating-point value.
- de.rs 319-343 `deserialize_number`: `-` or a digit goes to
  the integer parser and visitor. Other inputs take the `peek_invalid_type`
  path. Both finish with `fix_position` for every integer and float target,
  with or without `arbitrary_precision`.
- de.rs 269-316 `peek_invalid_type` and 933-955 `parse_any_number`: only here
  does `arbitrary_precision` matter (`scan_integer`, then the text as u64 or
  i64, else `ParserNumber::String`, printed "number").
- de.rs 1820-1866 `deserialize_struct`: `end_map`/`end_seq` runs even after the
  visitor failed. Then `fix_position` supplies the position.
- error.rs 465-479 formats unexpected floats with zmij and the unit value
  as `null`.
- error.rs 483-540 `make_error`/`parse_line_col`: a custom message ending in
  " at line N column M" is cut there and keeps N and M.

### The oracle (no Rust is built here)

Two independent sources, each checked against the other:

1. **Known answers copied from Rust test sources.** serde_json 1.0.151's
   tests/test.rs and tests/debug.rs (the cargo registry copy and the Kasumi
   vendor copy) were copied by hand, with each case's Rust type, into
   `conformance/oracle_selftest.py`: 392 expectations, plus 810 prefix checks
   of the property test.rs 632-639 asserts. serde itself publishes no test
   suite (the serde 1.0.228-1.0.230 crates in the registry ship none;
   serde_test 1.0.177 is the assertion library), so serde_core's visitor
   texts are instead found verbatim in serde_core-1.0.229 `de/mod.rs` and
   serde_json’s in error.rs and de.rs. The [source audit](#checking-the-independent-json-data)
   fixes all three files by digest. The message test checks the spelling
   and order of all 23 errors on every run.
2. **A transcription.** `conformance/serde_oracle.py` is a Python
   transcription of read.rs, de.rs and error.rs (serde_json 1.0.151) and of
   the serde_core/serde_derive 1.0.229 visitors, written from the Rust
   source independently of the Makoto code.

Cross-checks: the transcription agrees with all 392 + 810 known answers
(`oracle_selftest.py`). `compare_serde.py` also runs the known answers
straight against the Makoto driver: the 308 selftest cases whose Rust type
is one of the driver's types (u128, i128, f64, bool, String, (), Value,
IgnoredAny, RawValue), 13 test.rs cases whose type is the driver's after
renaming a struct, field or variant to one of the same length (so no
position moves; each names its test.rs line), and the 6 negative zeros of
test.rs 831-850 for f64: 651 records in both wordings, all equal to the
driver's output and to the transcription's.

**Classes with no Rust-sourced known answer** (they rest on the
transcription only, cross-checked by reading the Rust source):

- `duplicate field` (no case in test.rs);
- `invalid value` for an integer out of a typed range (`integer `256`,
  expected u8`): test.rs has `invalid value` only for `char`;
- "floating point `X`" inside messages, that is zmij's float text, and with
  it `-0`, `-0.0`, `-0e0` for every integer width giving
  ``floating point `-0.0` ``; the f64 value of those inputs (-0.0) does have
  a known answer (test.rs 831-850);
- the `arbitrary_precision` wording ("number"; "integer `0`" for `-0`):
  test.rs has no case built with the feature;
- CR and CRLF line counting: test.rs counts lines with LF only (1078, 1117,
  1407, 2607); that CR is an ordinary byte rests on read.rs 421-430;
- positions of data errors two or more containers deep beyond test.rs 1237
  (one nested `missing field`), and `invalid length` of a top-level struct
  given as an array (test.rs has it for struct variants, 1327-1328);
- `RecursionLimitExceeded` from typed containers (test.rs 1913 has it for
  `Value` only).

## Which wording is mine

serde_json has two wordings for a number given where a non-number is
expected: with `arbitrary_precision`, "invalid type: number, expected ..."
for floats and integers beyond u64/i64 (and "integer `0`" for `-0`); without
it, "invalid type: floating point `X`" / "integer `N`". Typed integer and
float targets are not affected: they always go through `deserialize_number`
and print "floating point `X`" or "integer `N`" in both configurations (so
`1.5` for a u64 is `invalid type: floating point `1.5`, expected u64` either
way). The choice is the `arbitrary` argument of `json_serde::invalid_type`.

All four Rust services build serde_json with `arbitrary_precision` on
(`kasumi/Cargo.toml` line 17 enables it for the workspace; `kasumi-client`
adds `raw_value`) and with neither `float_roundtrip` nor `unbounded_depth`:

| Service | `arbitrary_precision` | What a client sees for a `web::Json` body error |
|---|---|---|
| niue-core | on | `Json deserialize error: <text>`: its `JsonConfig`s set only `limit` (src/main.rs 1802-1825) |
| operator-gateway | on | no serde text: its `JsonConfig::error_handler` answers `INVALID_REQUEST` (src/main.rs 683-691); the text stays in the error cause |
| niue-fi-core/backend | on | `Json deserialize error: <text>`: `JsonConfig` sets only `limit` (online_device_recovery.rs 312) |
| niue-fi-core/kyc-vault | on | `Json deserialize error: <text>`: no `JsonConfig` (its only `error_handler` is for `QueryConfig`, main.rs 94-95) |

`Json deserialize error: {}` is actix-web's `JsonPayloadError::Deserialize`
Display, sent as the 400 body by the default `ResponseError` (read in the
actix-web 4.22.0 source in the local cargo registry; which 4.x each service
locks was not checked). Handlers that call `serde_json::from_slice`
themselves (57 call sites in kyc-vault and operator-gateway outside tests)
map errors their own way and were not traced.

So every port passes `arbitrary = true`. The conformance corpus covers both
values.

This package replaces `serde_json` in the Niue Pay services. It is an
allocation-free reader and writer over caller buffers: the reader works on
byte spans of the original input, the writer appends to `&mut Vec<u8>` or to a
fixed `&mut [u8]`. Owned conveniences are thin wrappers.

## Canonical JSON rules (recorded before coding)

Sources read: `kasumi/crates/kasumi-types/src/canonical_json.rs`,
`kasumi/crates/kasumi-types/src/exact_json.rs`,
`kasumi/crates/kasumi-types/tests/canonical_json.rs`, the vendored serde_json
fork at `kasumi/vendor/serde_json-1.0.151` (`de.rs`, `number.rs`, `ser.rs`,
`read.rs`), `niue-core/src/validation_fee_browser_receipt.rs::canonical_json`
and `niue-core/src/audit/mod.rs::{canonicalize_value, canonical_json_string}`.

Kasumi decodes a document as a serde_json value and serializes it with
the canonical value writer. The workspace enables
`arbitrary_precision` (and `raw_value`) on Kasumi's reviewed fork of
serde_json 1.0.151. The Niue crates use the same fork through a `[patch]`
entry. The rules below follow from that path.

1. **Whitespace.** None is emitted. Input whitespace is the four RFC 8259
   bytes (space, tab, LF, CR) around tokens. Leading and trailing whitespace
   of the document is accepted and dropped.
2. **Separators.** `,` between elements and members, `:` between key and
   value. No trailing commas. Empty containers are `[]` and `{}`.
3. **Object key order.** Recursively, keys sort by Rust `str` order of the
   decoded (unescaped) key, which is byte-wise lexicographic order of the
   UTF-8 bytes, a proper prefix first. This equals code point order. Keys are
   compared after unescaping, so `"\u0062"` sorts as `"b"`. Arrays keep their
   order. The literal keys `$serde_json::private::Number` and
   `$serde_json::private::RawValue` are ordinary keys in the fork (the
   Kasumi test vector `BODY` relies on that), so no key is special.
4. **Duplicate keys.** serde_json's `Value` keeps the last value of a repeated
   key and the canonical form emits the key once. **Deliberate difference:**
   this library rejects a document with a repeated key (`ERR_DUPLICATE`)
   instead of collapsing it. `exact_json::decode_exact` in Kasumi rejects
   such records too, and typed serde structs reject duplicate fields.
5. **Strings.** Decoded, then re-escaped with serde_json's compact formatter
   (`ser.rs`, `ESCAPE` table and `write_char_escape`):
   - `"` becomes `\"` and `\` becomes `\\`;
   - U+0008 `\b`, U+0009 `\t`, U+000A `\n`, U+000C `\f`, U+000D `\r`;
   - every other U+0000 to U+001F becomes `\u00` plus two **lowercase** hex
     digits (`\u001f`);
   - everything else is raw UTF-8: `/` is not escaped, U+007F is not
     escaped, U+2028 and U+2029 are not escaped, non-ASCII is never written
     as `\u` escapes. A surrogate pair escape becomes the 4-byte UTF-8 form.
   - A lone surrogate escape is rejected when parsing (serde_json parses
     strings with `validate = true`: `LoneLeadingSurrogateInHexEscape`,
     `UnexpectedEndOfHexEscape`).
6. **Numbers.** With `arbitrary_precision`, `parse_any_number` scans the
   number text into a buffer (`scan_integer`, `scan_decimal`,
   `scan_exponent`):
   - An integer (no fraction, no exponent) that parses as `u64` (non-negative)
     or `i64` (negative) becomes `itoa` of that value. JSON forbids leading
     zeros, so the text is unchanged **except `-0`, which becomes `0`**
     when parsed as a signed integer. Integers outside those ranges keep
     their text (`18446744073709551616`, `-9223372036854775809`).
   - A number with a fraction or exponent keeps its text, except that the
     exponent marker is written as lowercase `e` and is always followed by a
     sign: `E` becomes `e`, and `+` is inserted when the input has no sign
     (`1E5` becomes `1e+5`, `1e-5` stays, `1.50E+03` becomes `1.50e+03`).
     Fraction digits, trailing zeros and exponent leading zeros are kept.
     `-0.0` stays `-0.0`. Nothing is converted to a float, so `1e400` stays
     `1e+400`.
7. **Literals.** `true`, `false`, `null`.
8. **Depth.** serde_json's parser has `remaining_depth = 128` and fails when
   entering a container would make it 0. A document may therefore nest at
   most 127 containers; scalars inside the 127th container are fine.
   `SERDE_DEPTH = 127` is that limit.
9. **Top level.** Any value may be the root, including scalars. Nothing but
   whitespace may follow the root value. A UTF-8 byte-order mark is an error.
10. **Input encoding.** The whole input must be UTF-8 inside strings
    (serde_json validates string bytes). Outside strings only ASCII
    structural bytes are legal anyway.

### Niue receipt canonical form (`validation_fee_browser_receipt::canonical_json`)

Same output form as rules 1 to 7 (keys sorted with `Vec<&String>::sort`,
strings and keys through `serde_json::to_string`, numbers through
`Number::to_string`), with two extra refusals:

- **Depth:** `write(value, depth)` fails when `depth > 64`, the root having
  depth 0 and every value (scalars included) counting. A value may sit at
  depth 64 at most: 65 nested empty arrays are accepted, 65 nested arrays
  around a scalar are refused. This library implements exactly that rule
  as the receipt profile.
- **Numbers:** a number is refused when `is_f64()` holds or when it is an
  `i64`/`u64` outside `±(2^53 − 1)`. **Deliberate difference:** with
  `arbitrary_precision`, an integer outside both 64-bit ranges is neither
  `is_f64` nor `as_i64`/`as_u64`, so the Rust writer emits it verbatim, and
  a number like `1e400` is not `is_f64` (it does not parse to a finite
  `f64`) and is also emitted. The receipt payloads are typed structs with
  64-bit integer fields, so neither case occurs in practice. The receipt
  profile here refuses every number that is not an integer within
  `±(2^53 − 1)` (`ERR_FLOAT` for a fraction or exponent, `ERR_RANGE` for the
  magnitude).

Known answers taken from the Rust tests (all reproduced in the conformance
harness):

- receipt test: `{"z":[true,null,{"b":2,"a":1}],"a":"é"}` canonicalises to
  `{"a":"é","z":[true,null,{"a":1,"b":2}]}`; `{"amount":1.25}` and
  `{"height":9007199254740992}` are refused in the receipt profile.
- audit test: `{"b":2,"a":{"d":4,"c":3}}` becomes `{"a":{"c":3,"d":4},"b":2}`.
- Kasumi test: the `BODY` constant of `kasumi-types/tests/canonical_json.rs`
  is its own canonical form (it contains the two private marker keys, an
  escaped key `q"\` + LF and the number
  `900719925474099312345678901234567890.123456789`), and so is
  `{"$serde_json::private::Number":"1e400"}`.

### Audit canonical form (`audit::canonicalize_value` + `serde_json::to_string`)

Identical to the Kasumi rules: keys sorted with `Vec<&String>::sort`, values
cloned, compact output through the same fork. No extra depth or number rule.

### Not covered

The browser's `canonicalValidationFeeJson` (TypeScript) sorts keys with the
JavaScript default comparator, which orders UTF-16 code units. That differs
from the Rust byte order only for keys that contain both a character in
U+E000..U+FFFF and one above U+FFFF at the first difference. Not this
library's concern; recorded for whoever ports the browser side.

## Public API

Four modules, 63 public functions, every one with a contract and at least
one proved positive and one proved negative example (126 examples).

`json_scan`: the tokenizer and validator.

- `parse(data, max_depth, max_size) -> Result<Span, JsonError>`: validates a
  whole document (RFC 8259, UTF-8 checked, escapes and surrogate pairs
  checked, at most `max_depth` nested containers, at most `max_size` bytes)
  and returns the span of the root value without its surrounding
  whitespace. `SERDE_DEPTH = 127` is serde_json's limit.
- `value_end`, `string_end`, `number_end`, `skip_ws`: the same scanner on a
  part of the input; they return the end of the token or 0, with the
  failure in a `&mut JsonError`.
- `token(data, pos) -> Token`: one token at a time (pull tokenizer).
- `char_at` decodes one character of a string body (escapes included),
  `utf8_valid` checks raw text, `put_char`/`char_size` write one character
  with serde_json's escaping.
- `JsonError { kind, offset }` with the `ERR_*` kinds (byte offset of the
  failure; for `ERR_FIT` the offset is the length the output would need).

`json_read`: the span reader (no allocation, except the `_vec` helpers).

- `kind`, `present`, `entry` (iterate members and elements: key span,
  value span, next cursor), `count`, `element`.
- Member lookup: `get` (absent is `Ok` of an empty span), `required`
  (absent is `ERR_MISSING`); keys compare through escapes; a key that occurs
  twice is `ERR_DUPLICATE`.
- Exact objects: `check_object(data, object, names)` refuses a key not in the
  NUL-separated allow-list (`ERR_UNKNOWN`, the `deny_unknown_fields` role) and
  a repeated key, and returns the set of names present as a bit mask (at most
  `MAX_NAMES = 64` names); `unique_keys(data, object, scratch)` refuses a
  repeated key in `O(m log m)`.
- Scalars: `is_null`, `boolean`, `string` (unescape into a caller buffer;
  `ERR_FIT` carries the needed length), `string_len`, `string_vec`,
  `string_body` (zero-copy body when there is no escape), `string_equals`,
  `string_order`.
- Numbers: `u64_value`, `i64_value`, `u128_value`, `i128_value` (exact,
  with serde_json's typed rules: `ERR_RANGE` outside the type, `ERR_FLOAT`
  for a fraction, an exponent, `-0` for u64/i64 and an integer beyond
  u64/i64; `u128_value` refuses any minus, `i128_value` reads `-0` as 0),
  `is_integer` (the predicate that rejects floats and exponents),
  `number_text` (the decimal text span). `json_read` converts nothing to a
  float; `json_float` and `json_serde` do.
- `raw(data, s, max_depth)`: validates and returns a value span verbatim
  (the `RawValue` role).

`json_canon`: canonical JSON.

- `canonical(data, profile, max_size, scratch, out) -> Result<usize>` writes
  the canonical form into a fixed buffer; `canonical_len` measures it;
  `canonical_vec` appends it to a `Vec` and allocates its own scratch;
  `check(data, profile, max_size)` accepts only a document already in
  canonical form (whitespace, escape and number spellings, key order);
  `span_canonical` does the same for one value.
- Profiles: `PROFILE_KASUMI` (Kasumi, Niue audit) and `PROFILE_RECEIPT`
  (Niue browser receipts), as recorded above.

`json_write`: the writer.

- `Writer` state (depth up to 127, object/array per level, comma state, the
  first refusal); `new(canonical)`, `finish(w)`.
- Fixed buffer: `begin_object`, `end_object`, `begin_array`, `end_array`,
  `key`, `string`, `unsigned` (u8..u128), `signed` (i8..i128), `boolean`,
  `null`, `raw` (a pre-validated span) on `&mut [u8]`; a token that does not
  fit is refused whole (`ERR_FIT`, offset = needed length).
- `Vec`: the same eleven calls with a `_vec` suffix on `&mut Vec<u8>`.
- Canonical mode (`new(true)`): keys must arrive in strictly ascending
  decoded order (`ERR_ORDER`, `ERR_DUPLICATE`) and raw spans must already be
  canonical (`ERR_NONCANONICAL`); the output is then the Kasumi canonical form.
- Misuse (a value where a key is due, closing the wrong container, a
  second root) is refused with `ERR_STATE`.

`json_serde`: rule S2's steps (see "Error positions"). Navigation with
serde's codes and indices (`peek`, `peek_error`, `open`, `next_element`,
`next_key`, `string`, `colon`, `close_seq`, `close_map`, `after_seq`,
`after_map`, `end`, `literal`, `variant_key`, `close_enum`); typed numbers
(`number` returns an `Unexpected` record, `visit_unsigned`/`visit_signed` give
serde_core's verdict, `float_bits`, `u128_value`, `i128_value`);
`invalid_type` (de.rs `peek_invalid_type`, both wordings); `value_end`,
`ignore`, `raw_end`.

`json_message`: every text serde_json 1.0.151 prints, each with a proved
length bound: `syntax_message`, `code_text`, `put_position`, `line_of`,
`column_of`, `put_unexpected`, `invalid_type`, `invalid_value`,
`invalid_length`, `missing_field`, `duplicate_field`, `unknown_field`,
`unknown_variant`, `one_of`, `custom_message`, `put_text`, `put_u64`,
`put_i64`.

`json_float`: `from_parts` (serde's decimal to f64 without
`float_roundtrip`, including its out-of-range rules) and `shortest` (zmij's
text). `json_debug`: `debug_str` (Rust's `str` Debug escaping over the Rust
Unicode tables). Both are internals of `json_message`.

## What is proved

The checker (`makoto-linear/4`, nothing assumed) proves for every function:
memory safety (every index in bounds), arithmetic safety (no overflow, no
division by zero, every cast fits), termination (every loop and recursion
has a measure), and the contracts below. Highlights:

- The validator and scanners are total: any input, any position, no fault.
  `parse` returns `start < end <= data.len()` and `data.len() <= max_size`;
  `value_end`/`string_end`/`number_end` return 0 or an end in `(pos, end]`.
  Depth is bounded by a decreasing budget (recursion `decreases room`).
- `entry` returns spans inside the container, in order, non-overlapping:
  `cursor < key.start <= key.end <= value.start < value.end == next <
  container.end <= data.len()`; so consecutive siblings never overlap and
  iteration terminates. `element`/`required`/`string_body` return spans
  strictly inside their container; `number_text` and `raw` return the input
  span itself.
- Writer, slice family: `result ==> old(w).len < w.len <= out.len()` and
  `!result ==> w.len == old(w).len` with an error recorded; `out.len()` never
  changes. Canonical output: `len <= out.len()` and `len <= 2 * data.len()`
  (also for `canonical_len`, `canonical_vec`).
- `string` returns at most `out.len()`; `unique_keys` at most
  `scratch.len()`; `json_canon::check` returns exactly the whole input and
  only when `data.len() <= max_size`.

Not proved, tested instead (conformance harness):

- `canonical(canonical(x)) == canonical(x)` and `check(canonical(x))` accept:
  tested on every accepted document of the corpus.
- That the decoded values are the right ones (the contracts give bounds, not
  values): tested against Python.
- Writer, Vec family: only `w.len` facts are proved; the checker cannot
  relate `out.len()` after `vec_push`/`vec_extend_from_slice` (limit 1
  below). The harness compares the Vec output byte for byte with the slice
  output (whose length is proved) on every accepted document.
- Writer refusals for misuse (`ERR_STATE`) and for a full buffer (`ERR_FIT`)
  are covered by the contracts and examples only; the harness drives the
  writer with well-formed sequences.

## Checker limits met (with minimal repros)

1. **Vec length after push/extend is not derivable.** The intrinsic contract
   says `v@ == old(v)@.push(x)`, but `v.len()` or `v@.len()` after it is an
   "unsupported record or enum expression":

   ```
   pub fn one(v: &mut Vec<u8>) -> bool
       uses alloc
       ensures result ==> v@.len() == old(v)@.len() + 1;   // stays open
   { let ok = vec_try_reserve(&mut v, 1); if !ok { return false; }
     vec_push(&mut v, 0); true }
   ```

   Workarounds used: reserve immediately before each push or extend (the
   precondition is provable right after `vec_try_reserve`), and runtime
   length checks where a length is needed (`canonical_vec`).
2. **Facts from a callee's `Result` inside loops or recursion**
   (`unwrap_spec(r)` after `match r`) give "unsupported conditional
   expression". The scanners therefore return a sentinel `usize` (0 =
   failure) with `ensures result == 0 || (pos < result && result <= end)`
   and report the failure through `&mut JsonError`; the `Result` API is a
   thin outer layer.
3. **`vec_truncate` has no intrinsic contract** (U0007), so a Vec writer
   cannot roll back a partial token. Refusals are recorded first and the
   Vec family reserves before writing; after an allocation failure or a
   refused raw span with a pending comma, the Vec may hold bytes past the
   last complete token. `w.len` and the error stay exact.
4. **`1u128 << d` overflow is not provable** for a variable `d`; the
   wrapping `<<%` is used (bit masks of the writer).
5. **"native proof limit: number of branches"** for functions with many
   returns: `token` and `name_index` were split into helpers with their own
   contracts.
6. **Redundant runtime guards help the linear prover**, for example the
   4-byte UTF-8 decoder checks `plane > 3 || mid > 63 || low > 4095` before
   combining; casts to `u8` need helpers with range `ensures`.
7. **`old(x)` in loop invariants** fails: capture `let size = out.len();`.

No contract was weakened to get a proof through, and no wanted contract was
dropped except the Vec-length facts of limit 1.

## Missing compared with the Rust crate

- No `Value` tree, no serde derive. Callers read typed fields with the span
  reader (`required` + `u64_value` + `string`...) and write with the writer.
- No float conversion: numbers with a fraction or exponent are read as text
  only (`number_text`) and written as raw spans. Niue's payloads are
  integers; no port needs `f64`.
- No pretty printer (`to_string_pretty`).
- Duplicate keys are refused by `get`, `check_object`, `unique_keys` and the
  canonical form; serde_json keeps the last one. Plain iteration with
  `entry` still sees both.
- `max_size` and depth limits are explicit parameters.

## Performance notes

- Iteration with `entry` finds each member's end by scanning it, and the
  canonical form re-scans each member when it emits it, so a document nested
  `d` deep costs `O(d × n)` (at most 127 × n, since depth is bounded). For
  flat documents this is linear. A single-pass emitter with an explicit
  stack would remove the factor; not needed for Niue's shallow payloads.
- `get` is a linear scan per lookup (`O(m)` per key); `check_object` and
  `unique_keys` are the tools for whole-object validation (`O(m × k)` for k
  names of at most 64, `O(m log m)` with the sort).

## Conformance harness (`conformance/`)

`conformance/` is a binary package (`json_vectors`) that reads
length-prefixed records on standard input and prints one line per record;
`conformance/compare.py` builds the records, derives every expected line
independently and compares. Operations per document: validate, dump (every
reader: kinds, typed integers through all four widths, float text, decoded
strings via `string_vec`/`string_len`/`string_equals`, `entry`/`element`/
`count` consistency, `get` on every key, `unique_keys`), canonical form in
both profiles (plus idempotence `canonical(canonical(x)) == canonical(x)`,
`check` of the output, `canonical_len` and `canonical_vec` agreement, and
`check` of the input), the writer (both families must produce identical
bytes), the canonical writer mode, and the exact-object helper.

Expected values come from Python 3.12's `json` (with hooks that keep number
text and member order, and with the three documented restrictions below) and
from an independent Python implementation of the canonical rules above.
Literal known answers from the Rust unit tests are checked byte for byte.

Corpus (359 hand-written documents): the RFC 8259 examples; 272
JSONTestSuite-style cases (101 `y_`, 171 `n_`) written for this harness (no network: the suite itself was not fetched);
invalid UTF-8 (overlong, encoded surrogates, above U+10FFFF, truncated, lone
continuation, in keys, outside strings); lone and reversed surrogate
escapes; nesting at 1, 64, 65, 66, 126, 127, 128, 129, 1000 and 100000
(arrays and objects, empty and around a scalar, and unclosed); integer
boundaries at 2^53, 2^63, 2^64, 2^127, 2^128 and a 60-digit integer; exponent
spellings; key-order cases where UTF-8 and UTF-16 order differ; duplicate
keys raw and through escapes; a 70 000-byte string; 500-member objects in
both orders; and a seeded random generator (documents with random
whitespace, escapes, surrogate pairs, numbers and key orders, half of them
then mutated byte-wise to produce invalid inputs).

Commands (from `libraries/serde_json`):

```
/opt/homebrew/bin/python3.12 -I conformance/compare.py --kamotsu $K --backend native
/opt/homebrew/bin/python3.12 -I conformance/compare.py --kamotsu $K --backend interpreter
/opt/homebrew/bin/python3.12 -I conformance/compare.py --kamotsu $K --backend native \
    --skip-build --random 5000 --seed 1
```

The interpreter stops a run after 10^7 execution steps, so the script feeds
it batches and reports any record that alone exceeds the limit as skipped
(covered by the native run).

### Typed corpus for rule S2 (`conformance/serde/`)

`serde_typed` is a binary package whose decoders follow rule S2 with
`json_serde` and `json_message` only. The driver covers every integer width,
f64, Boolean, string, unit, general, ignored and raw JSON values, optional
u64, lists of i32, string-to-u8 maps and four composite schemas.

| Schema | Fields or variants in declaration order |
| --- | --- |
| Req | `amount` u64, `memo` string, optional `tag` Boolean |
| Strict | `id` u32 and `name` string. Reject unknown fields. |
| Op | Stop, Move with i64, Pair with two u8 values, Rect with u32 fields `w` and `h` |
| Outer | `items` list of Strict, `kind` Op, optional `note` string |

It prints `ok <value>` or `err <serde_json Display>` per record
(`src/main.mkt`; no recursion, since 0.2 refuses mutual recursion: the
structs whose fields are all scalars use one walker, `Outer` another).
`compare_serde.py` compares every line with the known answers and the oracle
("The oracle" above), in both wordings (`Value` with `arbitrary_precision`
only). Corpus (seed 2026): the `-0` matrix (`-0`, `-0.0`, `-0e0`, `0`, `-00`,
`-` for every integer width, u128, i128 and f64, alone and inside a
container); ~150 number and literal tokens in every scalar type with LF, CR,
CRLF, tab and trailing-garbage wrappers; every token in every field position
of every composite type, map and array forms, including multi-line bodies
with CR and CRLF; every prefix, deletion, single-byte substitution and
insertion of 50 valid documents; 20 000 random typed documents and one
random mutation each.

```
$P conformance/serde/compare_serde.py --kamotsu $K
```

### Deliberate differences from Python's `json`

Python's default `json.loads` accepts these; the library (like serde_json)
refuses them:

- `NaN`, `Infinity`, `-Infinity` (not JSON);
- a string whose escapes leave a lone surrogate (`"\ud800"`), which cannot be
  UTF-8 (`ERR_SURROGATE`);
- nesting deeper than 127 containers (`ERR_DEPTH`; Python's own limit is the
  interpreter recursion limit).

And these are not differences but traps the harness avoids: `json.loads` of
bytes autodetects UTF-16/32 (the harness decodes strictly as UTF-8 first);
Python's int-to-text limit of 4300 digits (lifted in the harness); repeated
keys (Python keeps the last, as serde_json does; the library parses them,
reports them in `get`/`check_object`/`unique_keys` and refuses them in the
canonical form).

### Deliberate differences from serde_json

- Repeated keys are refused in the canonical form and by the lookup helpers
  instead of last-wins.
- The receipt profile refuses every non-integer and every integer beyond
  `±(2^53 − 1)` (see above).
- `f64` conversion exists only where serde's behaviour depends on it:
  `json_float::from_parts` (serde's decimal-to-f64 without
  `float_roundtrip`, for f64 fields and for the float text in messages) and
  `json_serde::number`. `json_read` and `json_canon` convert nothing to a
  float.
- `serde_json::Value` (`json_serde::value_end`) is modelled with
  `arbitrary_precision` on only, as all four services build it; without the
  feature serde refuses `1e400` there (NumberOutOfRange) and the library
  accepts it.

## Requests from other lanes

- **fi_models W2 (completeness contracts; their `target/scratch/wire2/repro/carry`)**:
  not in this landing; no contract was dropped or weakened for it.
  Requested:
  - (a) after `parse` returns Ok with a root of kind STRING, and `out` at
    least as long as the data, `string` is Ok;
  - (b) `kind` of the root span is the kind `parse` saw;
  - (c) `get` succeeds on a key that `parse` saw;
  - (d) a byte model of what `json_write` appends.

  (b) is proved in a scratch probe (`target/scratch/w2lib`, diff in
  `target/scratch/w2lib/kind.diff`). `kind` gets six postconditions stating
  its result as a function of `data[s.start]`, and its bounds test is written
  inline. With `inside(..)` the first return stayed open, and strengthening
  `inside`'s own postcondition instead reopened `literal_is` and `number_ok`.
  `check` passed: 4928 obligations, 313 functions, 256 examples.

  Against that probe, fi_models' reproduction (my scratch copy
  `target/scratch/w2carry`, with chrono's 13:21 rename `parse::` →
  `chrono_parse::` applied) leaves only `string_after_parse` (a) and
  `write_then_parse` (d) open. `kind_again` now proves: the W3 case for
  `kind`. `time_again` proves too.

  (a), (c) and (d) need one spec-level grammar of JSON tokens: a recursive
  spec function over the bytes (escapes, surrogate pairs, UTF-8, nesting)
  named by `parse`'s postcondition and by the readers' and writer's
  contracts, then proved for the scanner, the decoders and the writer. Their
  open obligations ("unsupported nested quantifier") are that missing link.
  Not attempted yet.

  (b) lands as a separate contract-only step after this landing (one body
  line changes in `kind`).

## Owner decisions wanted

- Repeated keys: refused in the canonical form (Kasumi's `decode_exact` and
  typed serde structs refuse them too, `Value` keeps the last). Confirm.
- Receipt profile numbers: refused unless integer within `±(2^53 − 1)`,
  slightly stricter than the Rust writer for inputs no typed receipt can
  produce. Confirm.

## Status

On 2 January 2027 the self-hosted arm64 macOS Kamotsu (`918dda56…`)
replayed all 4,871 obligations. All 256 examples agreed between the
interpreter and the native build. The debug, message and typed drivers
replayed 4,920, 5,018 and 5,082 obligations respectively. The offline
comparisons reproduced the debug, message (both sample sizes), typed
and oracle results below with Python 3.12. The source audit passed for both
the vendor and registry copies. It rejected missing inputs, substituted
symbolic links and all three changed data files.

The following results describe the earlier private copy
(`target/work/serde_json`, 19 December 2026, frozen compiler and private cache).

- Eight modules: `json_scan`, `json_read`, `json_canon`, `json_write`,
  `json_float`, `json_debug`, `json_message`, `json_serde`. All checked with
  nothing open.
- `$K --package . check`: `check passed: 313 functions, 3 spec functions, 0
  lemmas, 256 examples`, 4871 obligations replayed.
- `$K --package . test --native`: 256 of 256 interpreter examples pass, 256
  agree natively, no example reports "differs".
- `compare.py`, native: 7575 records agree (1259 documents: 806 accepted, 453
  refused; 11 exact-object cases; 10 Rust known answers); random run seed 1,
  5000 documents: 47175 records agree.
- `compare.py`, interpreter: 7563 records agree, 12 skipped at the reference
  interpreter's 10^7-step limit (the dump and canonical operations on the
  70 000-byte string (5 records), the dump and both canonical profiles on the
  two 500-member objects (6), and the Kasumi canonical operation on 127
  nested objects (1); all 12 agree natively).
- `float/compare_float.py`: 2 821 390 records agree, 0 differences
  (1 246 820 `from_parts`, 1 087 598 `shortest`, 486 972 fit).
- `debug/compare_debug.py`: 1 114 119 escape records and 302 373 corpus
  records, 0 differences.
- `message/compare_message.py`: sources check 0 problems; 55 360 records, 0
  differences; with `--seed 2026 --floats 50000 --random 20000`: 209 704
  records, 0 differences.
- `serde/compare_serde.py`: 651 known-answer records and 207 304 corpus
  records (336 in the `-0` matrix), 207 955 of 207 955 agree, 0 differences;
  4 267 records print differently in the two wordings.
- `oracle_selftest.py`: 392 expectations and 810 prefix checks, 0 mismatches.
- jsonwebtoken (a scratch copy pointed at this version): check 12 528
  obligations, native 701 of 701 agree, its conformance 8 073 records match.
- Python's default `json.loads` accepts 15 corpus documents that the
  library refuses: 3 NaN/Infinity, 5 lone surrogates, 7 deeper than 127.
