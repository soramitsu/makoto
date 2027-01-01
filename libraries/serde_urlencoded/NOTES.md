# serde_urlencoded

Small text rules the Niue services still held placeholders for and that no other lane owns,
for the Niue Pay middleware port (Makoto 0.2, `makoto-linear/4`). No capabilities: every
function works over `&[u8]` spans, returns scalars or spans, and writes only into a buffer
the caller passes.

1. `web::Query<T>` / `web::Form<T>` decoding as serde_urlencoded 0.7.1 does it under
   actix-web 4.15.0 (module `serde_urlencoded`), with serde's and actix's error text byte
   for byte.
2. The `Accept-Language` choice of the operator gateway and of the FI services (module
   `ue_language`), composing `language_tags` (header items) with the 0.1 locale kernel
   `niue-payments/niue-makoto/locale` (the decision), both unchanged.
3. Rust 1.99.1 text rules (module `ue_text`, tables in `ue_tables`): `str::to_lowercase`,
   the test `s == s.to_lowercase()`, `<str as Debug>::fmt` (`{:?}`), and `str::trim`.

`Accept-Encoding` is not here (the `actix_web` lane has it). The e-mail rules themselves
(`normalize_email`, `canonical_email`, `canonical_admin_email`) stay in fi_registration /
fi_models; only the std text rules they call are here.

## Status (2026-12-19)

Done. Nothing is open: `check` accepts every obligation, the native run agrees with the
interpreter on every example, and both conformance runs report 0 mismatches.

| Item | State |
| --- | --- |
| `serde_urlencoded` (pairs, decoding, scalars, serde/actix messages) | done, proved, conformance 0 mismatches |
| `ue_language` (gateway and FI Accept-Language) | done, proved, conformance 0 mismatches |
| `ue_text` + `ue_tables` (lowercase, lowercase test, `{:?}`, trim) | done, proved, conformance 0 mismatches |
| call-site list (four Rust services) | below |
| requests to other lanes | below |

Last results (frozen compiler `target/head-d5d61bd/kamotsu`):

- `check`: proof replay accepted all 2,872 obligations (makoto-linear/4); 175 functions,
  25 spec functions, 0 lemmas, 172 examples (closure: url, language_tags, locale).
- `test --native`: 174 agree with the interpreter, 0 disagree, 0 not run natively.
- Query, form and Accept-Language conformance: 156,673 records (pairs 30,520, scalars 30,090, typed
  decodes 66,043, Accept-Language 30,020), 0 mismatches; the reference agrees with all known
  answers; Python `parse_qsl` second opinion on 8,484 ASCII bodies: 0 differ.
- Text conformance: 267,636 records (lower 67,448, lower_fixed 133,152,
  debug_str 31,738, trim 35,298), 0 mismatches; the reference agrees with every Rust
  test-suite answer listed below; Python 3.12 (Unicode 15.0.0) `str.lower()` second opinion:
  0 of 20,000 random texts differ.
- The retired Python generator's `--check`: tables up to date; every decoded std table
  equalled test_data.rs over every code point.
- A scratch probe package with no `[capabilities]` at all, calling `ue_text::debug_str` and
  `ue_text::lower_fixed`, checks (2,878 obligations accepted).

## Commands (one each, for re-running)

From `/Users/takemiyamakoto/soramitsudev/makoto/libraries/serde_urlencoded`, with
`K=/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu` and
`export XDG_CACHE_HOME=$PWD/target/xdg-cache`:

- check: `$K --package . check`
- native tests: `$K --package . test --native`
- conformance, with `BIN` as the directory of the Makoto tools:
  `sh conformance/compare.sh [SEED [quick]]` (`quick` runs about a tenth of the
  random cases; `SANITIZE=1` adds the sanitizers)
- regenerate / verify the Unicode tables: see [generators/unicode](../generators/unicode/README.md)

`target/run.sh <log> <kamotsu args>` runs a kamotsu command detached and prints the PID; the
log is `target/logs/<log>.log`. A check takes two to three minutes on this Mac.

## API

`Kamotsu.toml`: `[library] modules = ["serde_urlencoded", "ue_language", "ue_text",
"ue_tables"]`. `Written { ok: bool, n: usize }` is `url::Written`. Contracts are in
`src/<module>.spec.mkt`; every function has positive and negative examples there.

### `serde_urlencoded`

Constants: `MAX_INPUT: usize = 131072`; `next_pair` kinds `END 0`, `PAIR 1`, `TOO_LONG 2`;
`NO_ENTRY`, `LONG_ENTRY`; scalar errors `ERR_NONE 0`, `ERR_EMPTY 1`, `ERR_INVALID_DIGIT 2`,
`ERR_TOO_LARGE 3`, `ERR_TOO_SMALL 4`, `ERR_BOOL 5`; `BOOL_FALSE 0`, `BOOL_TRUE 1`,
`BOOL_ERROR 2`; frames `FRAME_SERDE 0` (serde's text), `FRAME_QUERY 1` ("Query deserialize
error: {}"), `FRAME_FORM 2` ("Parse error: {}."); `NONE_MISSING: usize = 64`.
Structs: `Entry { kind: u8, key_start, key_end, value_start, value_end, next: usize }`,
`Unsigned { error: u8, value: u64 }`, `Signed { error: u8, value: i64 }`; spec fn
`entry_shape(e, at, len)`.

```
pub fn next_pair(input: &[u8], at: usize) -> Entry
pub fn decode(input: &[u8], start: usize, end: usize, out: &mut [u8]) -> Written
pub fn name_count(names: &[u8]) -> usize
pub fn name_index(names: &[u8], input: &[u8], start: usize, end: usize) -> usize
pub fn parse_unsigned(input: &[u8], start: usize, end: usize, max: u64) -> Unsigned
pub fn parse_signed(input: &[u8], start: usize, end: usize, min: i64, max: i64) -> Signed   // requires min < 0 && max > 0
pub fn parse_bool(input: &[u8], start: usize, end: usize) -> u8
pub fn first_missing(seen: u64, required: u64) -> usize
pub fn scalar_message(frame: u8, error: u8, out: &mut [u8]) -> Written
pub fn unknown_field_message(frame: u8, input: &[u8], start: usize, end: usize, names: &[u8], out: &mut [u8]) -> Written
pub fn unknown_variant_message(frame: u8, input: &[u8], start: usize, end: usize, names: &[u8], out: &mut [u8]) -> Written
pub fn duplicate_field_message(frame: u8, names: &[u8], index: usize, out: &mut [u8]) -> Written
pub fn missing_field_message(frame: u8, names: &[u8], index: usize, out: &mut [u8]) -> Written
pub fn custom_message(frame: u8, text: &[u8], out: &mut [u8]) -> Written
```

`names` is one string of field (or variant) names in declaration order, separated by single
spaces, each non-empty ASCII without spaces (Rust identifiers and serde renames are).
`parse_*` and `name_index` decode their span on the fly (no buffer); `decode` writes the
decoded text and needs at most `3 * (end - start)` bytes.

A typed decode is the service's own loop, in serde's order (the conformance harness's
`typed` is this loop, run for every call-site struct):

```
at = 0; seen = 0
loop: e = next_pair(input, at); TOO_LONG -> refuse; END -> break; at = e.next
  i = name_index(FIELDS, input, e.key_start, e.key_end)
  i == name_count(FIELDS): deny_unknown_fields -> unknown_field_message(...); else continue
  seen has i -> duplicate_field_message(frame, FIELDS, i, out)   (before the value)
  convert now: decode (String), parse_unsigned (u8/u16/u32/u64/usize), parse_signed,
    parse_bool, name_index(VARIANTS, ...) for a unit enum (absent -> unknown_variant_message);
    a failure -> scalar_message(frame, error, out) and the decode ends
  seen |= 1 << i
after: m = first_missing(seen, REQUIRED); m != NONE_MISSING -> missing_field_message(frame, FIELDS, m, out)
Option fields absent -> None; present with an empty value -> Some("") for strings, ERR_EMPTY for numbers.
```

The answer is then the service's: `web::Query` with the default `QueryConfig` answers 400
`text/plain` with the `FRAME_QUERY` text; `web::Form` answers 400 with the `FRAME_FORM` text;
kyc-vault maps both to its JSON `INVALID_QUERY` error with the same text.

### `ue_language`

```
pub const SELECTED_NONE: u8 = 0;
pub fn item_kind(value: &[u8], it: language_tags::Item) -> u8     // 0 '*', 1 en, 2 niu, 3 ja, 4 other
pub fn gateway_language(value: &[u8]) -> locale::Language          // operator-gateway i18n.rs:20 `language`
pub fn selected_tag(tag: &[u8]) -> u8                              // FI locale.rs:30 `Language::from_tag`
pub fn fi_language(selected: u8, value: &[u8]) -> locale::Language // FI locale.rs:41 `Language::from_request`
```

`value` is the `Accept-Language` value with several header lines joined by `,` (what
actix-http's `from_comma_delimited` iterates); an absent header is the empty value. A value
with a byte other than tab or 0x20..0x7E makes actix's parse fail, which both services
answer with English (proved: `!all_visible(value) ==> English`).

### `ue_text` (no capabilities, caller buffers)

```
pub const MAX_TEXT: usize = 16777216;
pub const LOWER_SAME: u8 = 0;  pub const LOWER_CHANGES: u8 = 1;  pub const TEXT_INVALID: u8 = 2;
pub struct TextSpan { pub ok: bool, pub start: usize, pub end: usize }

pub fn lower(s: &[u8], start: usize, end: usize, out: &mut [u8]) -> Written
    // s[start..end].to_lowercase(); out needs at most 2 * (end - start) bytes
pub fn lower_fixed(s: &[u8], start: usize, end: usize) -> u8
    // s[start..end] == s[start..end].to_lowercase(): LOWER_SAME / LOWER_CHANGES / TEXT_INVALID
pub fn debug_str(s: &[u8], start: usize, end: usize, out: &mut [u8]) -> Written
    // format!("{:?}", &s[start..end]) with the quotes; out needs at most 6 * (end - start) + 2 bytes
pub fn trim(s: &[u8], start: usize, end: usize) -> TextSpan
    // s[start..end].trim() as a sub-span
```

Each refuses (`ok` false and `n` 0 / both bounds 0 / `TEXT_INVALID`) a span that is out of
range, longer than `MAX_TEXT`, or not valid UTF-8 (a Rust `&str` is always valid, so a caller
has already checked; `ue_text` refuses rather than guess), and `lower` / `debug_str` refuse
an `out` shorter than the result. Both size the result before writing, so a refusal for a
short buffer or invalid text writes nothing (checked by conformance; the contracts prove
only `!ok ==> n == 0`).

`ue_tables` (generated, used by `ue_text`): `pub fn props(c: u32) -> u32` (bit 0 Debug
escape, bit 1 `is_case_ignorable`, bit 2 `is_cased`), `pub fn lower_char(c: u32) -> u32`
(`conversions::to_lower` of one char; `LOWER_MULTI = 1114112` for U+0130).

A tool that declares only `io` and `env` can depend on this package (its closure is `url`,
`language_tags` and the locale kernel, none with capabilities) and call `ue_text` directly.

## What is proved

Every public function's contract, with nothing assumed. The main ones:

- `next_pair`: kind ≤ 2; `TOO_LONG` exactly when the input exceeds `MAX_INPUT`; spans in
  order inside the input with progress (`at < next`); no pair at or past the end.
- `decode`: success implies the span is in range, `n ≤ out.len()` and `n ≤ 3 * (end -
  start)`; success is guaranteed when the span is valid, at most `MAX_INPUT` long, and `out`
  has `3 * (end - start)` bytes.
- `parse_unsigned` / `parse_signed`: a success lies within the given bounds; errors carry 0;
  an empty span is `ERR_EMPTY`.
- Message writers: success implies `n ≤ out.len()`; a refusal gives `n == 0`.
- `ue_language`: kinds 0 to 4 with `*` exactly 0; invisible values give English in both
  services; a supported FI selection always wins.
- `ue_text::lower`: success implies the span is valid and in range, `n ≤ out.len()` and
  `n ≤ 2 * (end - start)`; `debug_str`: `2 ≤ n ≤ 6 * (end - start) + 2`; `trim`: the result
  is a sub-span.
- Memory and arithmetic safety of everything, including the generated tables' lookups.

Byte equality with Rust is established by the conformance runs, not by the contracts.

## Rules and their sources

Crate versions are those of all four `Cargo.lock` files (niue-core, operator-gateway,
niue-fi-core/backend, kyc-vault): actix-web 4.15.0, actix-http 3.18.12 (the gateway 3.13.6;
the header code used is the same), serde / serde_core / serde_derive 1.0.229,
serde_urlencoded 0.7.1, form_urlencoded 1.2.3, percent-encoding 2.3.2, language-tags 0.3.2;
Rust 1.99.1 (`rust-toolchain.toml` of niue-core and niue-fi-core).

Pairs and decoding (`next_pair`, `decode`):
- form_urlencoded 1.2.3 `parse`: split on `&` only, skip empty sequences, split at the first
  `=`, a sequence without `=` has an empty value; `decode`: `+` becomes a space, then
  percent-decoding, then `decode_utf8_lossy` (`String::from_utf8_lossy`).
- percent-encoding 2.3.2: `%` followed by two hex digits of either case is one byte; any
  other `%` stays.
- `from_utf8_lossy`: Rust 1.99.1 `core/src/str/lossy.rs` `Utf8Chunks::next`; one U+FFFD per
  maximal invalid prefix (the reference's transcription is also checked against Python's
  decoder with `errors="replace"`).
- `url::form_decode` follows the same rule but refuses spans over 4,096 bytes, while a query
  value can be up to `MAX_INPUT` long, so `decode` is its own streaming decoder.

Serde order and text (serde_derive 1.0.229 `de/struct_.rs` 255-345, `identifier.rs` 268;
serde_core 1.0.229 `de/mod.rs` 252-298, `OneOf` 2333):
- keys are handled in input order; an unknown key is refused at once under
  `deny_unknown_fields`, otherwise its value is skipped (`IgnoredAny`); a key seen before is
  "duplicate field `x`" before its value is looked at; values are converted immediately;
  after the last pair, missing fields in declaration order ("missing field `x`"; `Option`
  fields become `None`).
- "unknown field `{}`, expected {}" / "unknown field `{}`, there are no fields";
  "unknown variant `{}`, expected {}" / "... there are no variants"; `OneOf`: one name
  "`a`", two "`a` or `b`", more "one of `a`, `b`, `c`".
- serde_urlencoded 0.7.1 `de.rs`: `Part::deserialize_option` is `visit_some` (an empty value
  is `Some("")`); numbers use `str::parse` and `Error::custom(e)`; `usize` goes through
  `deserialize_u64`; enums accept unit variants only.
- Rust 1.99.1 integer parsing (`core/src/num/mod.rs` 1775-1865, messages
  `core/src/num/error.rs` 152-156): empty is `Empty`; a lone `+` or `-` is `InvalidDigit`;
  `+` is accepted, `-` only for signed types; per digit, the digit check comes before the
  overflow check. `bool`: `core/src/str/traits.rs` 897, `core/src/str/error.rs` 140.
- actix-web 4.15.0 `error/mod.rs` 184-194 (`QueryPayloadError` "Query deserialize error:
  {}", 400) and line 83 (`UrlencodedError::Parse` "Parse error: {}.").

`MAX_INPUT`: actix-http's h1 decoder (`h1/decoder.rs` `MAX_BUFFER_SIZE` = 131,072) closes a
connection whose head reaches that size, so no query a service sees is longer; `web::Form`
bodies are limited to 16,384 bytes by default (`FormConfig`). A longer input is `TOO_LONG`
and the caller refuses it.

Accept-Language: actix-web `http/header/accept_language.rs` (`common_header!`) parses with
actix-http 3.18.12 `src/header/utils.rs:10` `from_comma_delimited`: a value failing
`to_str` fails the whole parse; items split at `,`, trimmed, empty ones skipped, unparsable
ones dropped; per item the `QualityItem` rule (language_tags library). The gateway
(operator-gateway `src/i18n.rs` 20-44) and FI (`niue-fi-core/backend/src/locale.rs` 41-63;
kyc-vault includes the same file) folds are the locale kernel's `gw_observe`/`gw_finish` and
`fi_observe`/`fi_finish`, called as the Rust calls its bindings (the gateway's `quality <=
weight` skip and `weight == 1000` break do not change the kernel's result and are omitted).

Text rules (Rust 1.99.1, Unicode 17.0.0):
- `str::to_lowercase` (`alloc/src/str.rs` 433-465): per char `conversions::to_lower`
  (`core/src/unicode/unicode_data.rs` 1039-1046: below U+00C0 ASCII lowercase, else
  `LOWERCASE_LUT`), except U+03A3, which becomes U+03C2 when word-final and U+03C3 otherwise
  (`map_uppercase_sigma`, 213-226: case-ignorable chars skipped, then a cased char before and
  none after, judged over the whole string being lowered — here the span).
- `char::is_cased` (`core/src/char/methods.rs` 828-834), `is_case_ignorable` (1299-1305).
- `<str as Debug>::fmt` (`core/src/fmt/mod.rs` 2916-2962): `"`, then each char through
  `escape_debug_ext` with `escape_grapheme_extender: true` (line 2944),
  `escape_single_quote: false`, `escape_double_quote: true`, then `"`. `escape_debug_ext`
  (`methods.rs` 478-508): `\"`, `\\`, `\n`, `\t`, `\r`, `\0`; 0x20..=0x7E, U+FF9E and U+FF9F
  verbatim; `\u{..}` (lowercase hex without leading zeros: `core/src/escape.rs` 9, 137-160)
  when `is_control`, `is_private_use`, `is_whitespace`, `is_grapheme_extender` (above
  U+02FF), `is_default_ignorable` or `is_format_control` (above U+00AC), or not
  `is_assigned` (`methods.rs` 1087-1281); otherwise verbatim. In 1.99.1 `Debug for str`
  escapes grapheme extenders at every position; `str::escape_debug`, a different function,
  escapes them only as the first char. The port follows `Debug`, which `{:?}` calls.
- `str::trim` (`core/src/str/mod.rs` 2187-2189): `trim_matches(char::is_whitespace)`.

### Unicode data: version and derivation (no network)

The tables are those of the Rust standard library the services are built with, not of a
crate: Rust 1.99.1 from `rust-toolchain.toml`, whose `core::char::UNICODE_VERSION` is
(17, 0, 0). The [Makoto generator](../generators/unicode/README.md) builds them from four
files of the Unicode 17.0.0 Character Database and accepts no other version:

- `UnicodeData.txt`: assigned code points, the control, format and private-use categories,
  and the simple lowercase mappings;
- `DerivedCoreProperties.txt`: `Grapheme_Extend`, `Default_Ignorable_Code_Point`,
  `Case_Ignorable` and `Cased`;
- `PropList.txt`: `White_Space`, which must be the list that `ue_text` spells out;
- `SpecialCasing.txt`: U+0130 → U+0069 U+0307 must be the only longer lowercase mapping
  that applies in every context.

Its tables are byte for byte those of the retired Python generator. That one read the
rust-src component instead: it decoded `core/src/unicode/unicode_data.rs` with
transcriptions of std's lookups and compared every property with
`coretests/tests/unicode/test_data.rs`. The Makoto generator does not read the Rust sources,
so check a later Rust version's `UNICODE_VERSION` before regenerating.

Output: `src/ue_tables.mkt` (`PROPS`: 2,326 run starts with 3 flag bits; `LOWER` /
`LOWER_DELTA`: the 184 `LOWERCASE_LUT` ranges of planes 0 and 1). The text conformance
reference reads another source of Unicode 17.0.0 (see "Conformance"), so a table that
differs from it shows up as a mismatch.

## Conformance

No Rust is built. `conformance/reference` transcribes the rules of the crates (sources
above and in its modules). It shares no code with the library. `conformance/compare.sh`
first checks it against the crates' own test expectations, then compares it with the
Makoto functions through the harness (`conformance/src/main.mkt`: records
`[mode][u24 length][payload]`, one output line each), with and without the contracts
checked. The script pins the digests of the records and answers of the default seed. They
are byte for byte those of `compare.py` and `compare_text.py` at revision 924fb0a69.

The library needs the package `niue_locale`, which is not in this repository. The script
builds the harness with this repository's own implementation of it in
[`toolchain/maintainer/locale`](../../toolchain/maintainer/locale).

Query, form and Accept-Language (156,673 records):
- known answers replayed first: form_urlencoded's doc example (`%23first=%25try%25`),
  serde_urlencoded's doc test (`cheese=comt%C3%A9`) and `tests/test_deserialize.rs`
  (`""`, `"&"`, `"&&"`, `first=23&last=42` as fields and as options, `one=A&two=B&three=C`
  as a unit enum), actix-web `query.rs` tests (`id=test`; an empty query gives "Query
  deserialize error: missing field `id`"), kyc-vault handlers.rs:7157 (`doc_id=a&doc_id=b`
  gives duplicate field `doc_id`), Rust integer-parse cases, the operator-gateway `i18n.rs`
  and FI `locale.rs` test vectors; the reference agrees with all of them.
- corpus: random and malformed query strings (`%` without digits, `%zz`, invalid UTF-8 raw
  and percent-encoded, every byte value as key and value), the `MAX_INPUT` boundary, numbers
  at every type boundary with signs and junk, every call-site struct below with random and
  malformed inputs in its own frame (and the empty input in all three frames), random schemas (0 to 6 fields of every kind, with
  and without `deny_unknown_fields`), random `Accept-Language` values (q-values including
  the f32 exceptions, wildcards, malformed items, invisible bytes) with and without a
  selected tag.
- the q-values of Accept-Language items are computed with exact f32 arithmetic, where the
  language_tags library uses integers and a table.
- second opinion for the archived digests: Python `urllib.parse.parse_qsl(keep_blank_values=True,
  errors="replace")` on ASCII bodies (the same WHATWG rule): it agrees on all. It is not
  used for raw non-ASCII bytes (it takes `str`) nor for typed decoding.

Text rules of `ue_text` (267,636 records). `conformance/cases/unicode.txt.gz` has the
properties and small letters of Unicode 17.0.0 as Node.js 22.24.0 (ICU 78.3) gives them
for the regular expressions `\p{...}` and `toLowerCase`, for the codes from U+0080. With
them the Python program gave the record counts that it gave with `test_data.rs` of Rust
1.99.1:
- Rust test-suite answers replayed first: `alloctests/tests/str.rs` `to_lowercase`
  (1864-1913: the sigma cases, 512 × U+0130, 511 × `A`), `test_escape_debug` (1140-1161,
  through a `str::escape_debug` transcription), `test_trim` (860-867);
  `alloctests/tests/fmt.rs` 71-74 (`{:?}` of strings); `coretests/tests/char.rs`
  `test_to_lowercase` (155-180) and `test_escape_debug` (275-304). All are also sent to the
  library.
- corpus: every scalar value U+0000..U+10FFFF through `debug_str` and `lower` (512 per
  record); `lower_fixed` on every `TO_LOWER` key and image and a sample; `debug_str` on each
  side of every Grapheme_Extend, Cf, Default_Ignorable, unassigned and White_Space boundary;
  random sigma contexts (case-ignorable and cased neighbours, chars that are both); trim over
  every White_Space char and near misses (U+200B, U+180E, U+FEFF); invalid UTF-8 (overlong,
  surrogates, above U+10FFFF, truncated) for every function; buffers of exactly the result
  size, one byte short, and zero.

## Call sites in the four Rust services

`web::Query` / `web::Form` / direct serde_urlencoded use (searched in niue-core,
niue-core/operator-gateway, niue-fi-core/backend, niue-fi-core/kyc-vault):

| # | Site | Extractor | Struct (fields) |
| --- | --- | --- | --- |
| 1 | niue-core/src/main.rs:2621 `list_audit_events` | `web::Query<audit::AuditQuery>` | audit/mod.rs:33: dataspace_id, request_id, correlation_id, actor_id, action, resource_type, resource_id: Option<String>; from, to: Option<DateTime<Utc>>; cursor: Option<String>; limit: Option<usize>; format: Option<String> (then `trim_query_fields`, a Unicode trim, and `validate_query_lengths`) |
| 2 | niue-core/src/native_browser_http.rs:849 | `web::Query<ContextQuery>` | line 19, `deny_unknown_fields`: public_key_hex, signing_key_id: String |
| 3 | niue-fi-core/backend/src/main.rs:4950 | `web::Query<audit::AuditQuery>` | backend/src/audit/mod.rs:33, same fields as 1 |
| 4 | backend/src/main.rs:5789 | `web::Query<AdminActionEvidenceTemplateQuery>` | 5781: multisig_account_id: Option<String> |
| 5 | backend/src/multisig.rs:2954 | `web::Query<ListMultisigSignerKeysQuery>` | 85: multisig_account_id: String |
| 6 | backend/src/multisig.rs:3101 | `web::Query<MultisigSignerKeyStatusQuery>` | 90: multisig_account_id, public_key: String |
| 7 | backend/src/auth.rs:5001 | `web::Query<AppleOAuthCallbackQuery>` | 647: code, state, error, error_description: Option<String> |
| 8 | backend/src/auth.rs:5010 | `web::Form<AppleOAuthCallbackQuery>` | same struct; FormConfig default (16 KiB) |
| 9 | backend/src/auth.rs:7576 | `web::Query<DeviceEnrollmentStatusQuery>` | 7568, `deny_unknown_fields`: device_id, client_app: String |
| 10 | backend/src/native_browser_http.rs:243 | `web::Query<ContextQuery>` | 236, `deny_unknown_fields`, as 2 |
| 11 | kyc-vault/src/handlers.rs:187 | `web::Query<ListAuditEventsQuery>` | 114: cursor: Option<String>, limit: Option<usize> |
| 12 | kyc-vault/src/handlers.rs:1008 | `web::Query<ListSubmissionsQuery>` | 100: status: Option<KycSubmissionStatus> (PENDING, APPROVED, REJECTED; models.rs:8), cursor, limit |
| 13 | kyc-vault/src/handlers.rs:3485 | `web::Query<ListRecoveryQuery>` | 107: status: Option<RecoveryRequestStatus> (PENDING_FI_SIGN, PENDING_NIUE_COSIGN, COMPLETED, REJECTED; models.rs:16), cursor, limit |
| 14 | kyc-vault/src/handlers.rs:4414, used at 2091 | `web::Query::<DecryptStreamQuery>::from_query` | 121: doc_id: Option<String>; an error becomes `AppError::bad_request("INVALID_QUERY", err.to_string())` |

kyc-vault main.rs:94 sets a `QueryConfig` error handler with the same `INVALID_QUERY`
mapping. operator-gateway has no query or form extractor (main.rs 575-583 only checks the raw
query length and proxies it); niue-core main.rs:1605 uses the raw `query_string()` for
request binding, not decoding. Direct `form_urlencoded` use is only `byte_serialize` in
backend auth.rs:2408/2410 (the url lane) and tests.

Accept-Language: operator-gateway/src/i18n.rs:20 (`gateway_language`);
niue-fi-core/backend/src/locale.rs:41 and kyc-vault (the same file via lib.rs:22)
(`selected_tag` + `fi_language`); vault presentation.rs localizes errors with
`Language::from_request(None, req)` (`fi_language(SELECTED_NONE, value)`).

Unicode text: `str::to_lowercase` in backend main.rs:2010 `normalize_email` (`trim`, then
`to_lowercase`; fi_registration's `pending_unicode_lowercase`); the fixed-point test in
fi_admin_delegation.rs:119 `canonical_email` and fi_admin_authority.rs:559
`canonical_admin_email` (fi_models `fi_canon::email_canonical`'s flag; fi_admin
verify-invited); `{:?}` of strings in the fi_admin tools (`fad_tools::debug_byte`) and in
fi_core's JWT_ALG configuration message (`fic_config`).

## Requests to other lanes (not edited here)

- core lane (`services/core`): `pending_serde_urlencoded` in `audit_list` can be replaced by
  the loop above over `AuditQuery`'s 12 names (`dataspace_id request_id correlation_id
  actor_id action resource_type resource_id from to cursor limit format`, all optional;
  `limit` via `parse_unsigned(.., 18446744073709551615)`), `FRAME_QUERY`;
  `trim_query_fields` can use `ue_text::trim`. The two date fields `from` / `to`
  (`Option<DateTime<Utc>>`; an empty value is parsed too and refused) take their message
  from chrono (done 2026-12-19, see below).
- chrono (done 2026-12-19, by this lane, which took chrono over): a bad `from` / `to` value
  answers "Query deserialize error: " followed by chrono's `ParseError` text. chrono now gives
  the kind and the text (`chrono_parse::rfc3339_relaxed_error`, `chrono_parse::error_text`;
  modules renamed to `chrono_*` the same day), so the core lane's loop writes the two
  messages byte-equal with
  `custom_message(FRAME_QUERY, &text[0..error_text(rfc3339_relaxed_error(&value), &mut text)], &mut out)`
  when the kind is not 0 (written out in libraries/chrono/NOTES.md, "For core and
  fi_store"). A scratch probe linking this package and chrono checked that composition on
  9,024 values against actix-web's message: 0 differ. This package's code is unchanged (no
  dependency on chrono, as in Rust); `custom_message` was already the framing.
- actix_web lane: `web::Form` transport (content type 415, length 411/413, the 16 KiB
  default limit, a non-UTF-8 charset decoded with encoding_rs) is outside this library; it
  hands the body to the loop. Several `Accept-Language` lines must be joined with `,` before
  `gateway_language` / `fi_language`.
- fi_registration: `pending_unicode_lowercase` → `ue_text::lower` (and `ue_text::trim` for
  `normalize_email`'s `trim`).
- fi_models / fi_admin: `fi_canon::email_canonical`'s Unicode-lowercase flag →
  `ue_text::lower_fixed(s, start, end) == LOWER_SAME`; verify-invited can then accept the
  non-ASCII addresses Rust accepts.
- fi_admin (`fad_tools::debug_byte`) and fi_core (JWT_ALG message): `ue_text::debug_str`
  writes the whole `{:?}` including the quotes, escaping non-printable and
  grapheme-extending non-ASCII chars as Rust does (their NOTES list the copy-through
  difference).

## Differences, limits and owner decisions

- Inputs longer than `MAX_INPUT` (131,072 bytes) are `TOO_LONG`; actix never hands one to a
  service, so no request Rust accepts is refused. Proposed as an owner decision.
- Names strings must be ASCII names without spaces; every call-site struct's fields and
  variants are.
- A message writer refused for a short `out` may have written a prefix (`n` is 0); a caller
  with a buffer of the size the doc comments state never sees a refusal.
- `ue_text` refuses invalid UTF-8 and spans over `MAX_TEXT` (16 MiB); a Rust `&str` cannot be
  invalid, and no caller passes that much.
- `{:?}`: the coordinator's request described grapheme extenders as escaped except as the
  first char; the pinned std (`fmt/mod.rs` 2944) escapes them at every position in `Debug for
  str`, and the port follows the std. `str::escape_debug` is the function that treats only
  the first char specially.
- `usize` is 64 bits on both service targets (aarch64, x86-64), so `limit: Option<usize>` is
  `parse_unsigned(.., 18446744073709551615)`.
- Compiler limits met (frozen compiler): arrays are limited to 65,535 elements (E0403; the
  harness uses `Vec` with `alloc`); spec and body files share one namespace (E0331); a
  negative example must be an outcome the contract forbids; shift amounts must be `u32`
  (E0503); no local reference bindings (E0212); `print_str` takes literals only (E0504); a
  `const` cannot be borrowed (the tables are indexed directly). "`out` unchanged on refusal"
  was not proved (nested quantifiers); it is tested.
- No wanted contract was weakened. Exact output lengths of the message writers and "refused
  exactly when invalid" for `ue_text` are not in the contracts (they would need a UTF-8 spec
  function and the tables in specs); conformance covers them.
