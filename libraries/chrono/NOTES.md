# chrono: notes

A Makoto 0.2 port of the parts of the Rust `chrono` crate (0.4.45, the
version in every services Cargo.lock that has chrono: niue-core,
niue-fi-core/backend, niue-fi-core/kyc-vault, backend/operator-tools,
backend/staging-tools; niue-core/operator-gateway has none) that the
middleware uses: Unix time and civil dates in UTC and at fixed offsets (Niue
is UTC-11), RFC 3339 and `%Y-%m-%d` text with chrono's error kinds, and
`TimeDelta` arithmetic. Plain directory, untracked. Clock reads are the
caller's (`os_unix_ms()` then `from_timestamp_millis`).

## Renames of 2026-12-19

Module names are one flat namespace in a linked program. chrono's `civil`
clashed with the kernel package `niue_calendar`'s `civil` (K0003), and
`time`, `parse`, `text` were clashes waiting to happen. All four now carry
the full `chrono_` prefix (the short prefixes in the tree, `h1_`, `aw_`,
`ue_`, are for a package's internal modules; no `chrono_*` module existed
anywhere).

| Old module | New module | Old files | New files |
|---|---|---|---|
| `civil` | `chrono_civil` | `src/civil.mkt`, `src/civil.spec.mkt`, `src/civil.proof.mkt` | `src/chrono_civil.mkt`, `src/chrono_civil.spec.mkt`, `src/chrono_civil.proof.mkt` |
| `time` | `chrono_time` | `src/time.mkt`, `src/time.spec.mkt`, `src/time.proof.mkt` | `src/chrono_time.mkt`, `src/chrono_time.spec.mkt`, `src/chrono_time.proof.mkt` |
| `parse` | `chrono_parse` | `src/parse.mkt`, `src/parse.spec.mkt` | `src/chrono_parse.mkt`, `src/chrono_parse.spec.mkt` |
| `text` | `chrono_text` | `src/text.mkt`, `src/text.spec.mkt` | `src/chrono_text.mkt`, `src/chrono_text.spec.mkt` |

The change for a linking package is mechanical: `use civil::X;` becomes
`use chrono_civil::X;` (likewise `time::` → `chrono_time::`, `parse::` →
`chrono_parse::`, `text::` → `chrono_text::`, in `use` lines and qualified
paths). No item was renamed; every struct (`DateTime`, `Fields`,
`TimeDelta`, `CivilDate`, `ParsedDateTime`, `ParsedDate`), enum
(`SecondsFormat`), constant, signature and spec function keeps its name and
shape; existing contracts only gained `ensures` clauses. New items are
additive (below). Uses found on 2026-12-19 (the lanes make the change
themselves):

| Package | Uses to rename |
|---|---|
| services/core | `parse::{parse_rfc3339_relaxed, ParsedDateTime}`, `time::{DateTime, to_local, signed_duration_since, num_seconds, from_timestamp, TimeDelta, Fields}`, `text::{format_rfc3339, SecondsFormat}` |
| services/fi_store | `time::{DateTime, TimeDelta, valid_instant, total, to_local, tdiv_sec, signed_duration_since, seconds, num_seconds, checked_add_signed, adj_up, adj_down, Fields}`, `text::{format_rfc3339, SecondsFormat}`, `parse::{parse_rfc3339_relaxed, ParsedDateTime}` |
| services/kyc_compliance | `time::{DateTime, local_date_days, to_local}`, `parse::{parse_rfc3339, parse_date}`, `civil::{days_from_civil, civil_from_days, iso_weekday}`, `text::{format_rfc3339, format_date, SecondsFormat}` |
| services/kyc_vault | `parse::{parse_rfc3339_relaxed, ParsedDateTime}`, `time::{to_local, Fields, DateTime}`, `text::{format_rfc3339, SecondsFormat}` |
| services/fi_models/wire | `time::{valid_offset, valid_instant}`, `parse::{parse_rfc3339_relaxed, ParsedDateTime}` |
| services/fi_admin/http | depends on chrono since 13:02 today; no `civil::` / `time::` / `parse::` / `text::` reference in its `src` when checked |

Probe (`target/probe_clash`, removed afterwards): a package linking chrono
and `niue_calendar` with one function from each. Before the rename `check`
answered `error[K0003]: module 'civil' is owned by both 'niue_calendar' and
'chrono'`; after it, see Status.

## Status

Toolchain: `K=/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu`
(frozen), `XDG_CACHE_HOME=libraries/chrono/target/xdg-cache`. Commands run
from `/Users/takemiyamakoto/soramitsudev/makoto/libraries/chrono`.

| Check | Command | Result |
|---|---|---|
| proofs | `$K check` | passed: 2,739 obligations (makoto-linear/4), 134 functions, 138 spec functions, 37 lemmas, 163 examples (13:21) |
| native | `$K test --native` | 167 agree with the interpreter, 0 disagree, 0 `differs` notes, exit 0 (13:23) |
| harness build | `$K --package conformance build` | passed, 2,823 obligations, binary `conformance/target/debug/chrono_vectors` (13:24) |
| conformance | `sh conformance/compare.sh` with the self-hosted tools | 0 differences in the plain build and with contracts checked (counts below) |
| clash probe | `$K --package target/probe_clash check` (scratch, removed afterwards; links chrono and niue_calendar; calls `chrono_parse::parse_rfc3339`, `zone::local_day`, `civil::is_leap_year` and `chrono_civil::is_leap_year`) | before the rename: `error[K0003]: module 'civil' is owned by both 'niue_calendar' and 'chrono'`, exit 1 (12:22); after: check passed, 3,759 obligations, exit 0 (13:27) |

The same sources were checked, tested and passed conformance in a staging
copy under `target/` before they replaced the old files (13:21:11).

## Error kinds

chrono's `ParseErrorKind` (format/mod.rs, declaration order from 1) as
`chrono_parse::PE_*`, and the `Display` text of `ParseError`:

| Const | Kind | Text |
|---|---|---|
| `PE_NONE` = 0 | (parsed) | |
| `PE_OUT_OF_RANGE` = 1 | OutOfRange | `input is out of range` |
| `PE_IMPOSSIBLE` = 2 | Impossible | `no possible date and time matching input` |
| `PE_NOT_ENOUGH` = 3 | NotEnough | `input is not enough for unique date and time` |
| `PE_INVALID` = 4 | Invalid | `input contains invalid characters` |
| `PE_TOO_SHORT` = 5 | TooShort | `premature end of input` |
| `PE_TOO_LONG` = 6 | TooLong | `trailing input` |
| `PE_BAD_FORMAT` = 7 | BadFormat | `bad or unsupported format string` |

`error_text(kind, out) -> usize` writes the text (`PE_TEXT_MAX` = 44 bytes
hold any). NotEnough and BadFormat cannot occur on the four entries below
(every item they use sets a field and none has a bad format); Impossible
occurs only on the relaxed date-time parser (a local time whose UTC instant
is outside chrono's range, e.g. `+262142-12-31T23:59:59-00:01`); the strict
parser has an `unreachable!()` there (a four-digit year is always in range)
and its spec says Impossible for that branch.

| Rust entry | Port: outcome / kind | Kind spec |
|---|---|---|
| `DateTime::parse_from_rfc3339(s)` | `parse_rfc3339` / `rfc3339_error` | `strict_kind` |
| `s.parse::<DateTime<Utc>>()`, `s.parse::<DateTime<FixedOffset>>()`, serde `Deserialize` of `DateTime<Utc>` | `parse_rfc3339_relaxed` / `rfc3339_relaxed_error` | `relaxed_kind` |
| `NaiveDate::parse_from_str(s, "%Y-%m-%d")` | `parse_date` / `date_error` | `date_kind(s, false)` |
| `s.parse::<NaiveDate>()`, serde `Deserialize` of `NaiveDate` | `parse_date_relaxed` / `date_relaxed_error` (new) | `date_kind(s, true)` |

Each `*_error` contract is `result as int == <kind spec>(s@)`, and each
parser's is `result.ok == (<kind spec>(s@) == 0)`: the contract decides
which kind a refusal has. The kind specs follow chrono's code stage by
stage in its order (`parse_rfc3339`'s digit and separator checks,
`from_ymd_opt`, the fraction, `from_hms_nano_opt`, `timezone_offset` with
`scan::char(':')`, the remainder, `east_opt`; for the item parsers each
`Item` with `trim_start`, `scan::number`, the setter range checks of
`Parsed`, `Literal`'s too-short-before-invalid rule, `parse`'s trailing
check, then `to_naive_date` / `to_datetime`), so the kind of a refusal is
the kind of the first check chrono fails. serde's message for both
`Deserialize` impls is `value.parse().map_err(E::custom)`, i.e. exactly the
kind's text.

## Call sites in the four services

ripgrep over niue-core, niue-core/operator-gateway (no chrono),
niue-fi-core/backend and niue-fi-core/kyc-vault, 2026-12-19.

Request-facing (the refusal text can reach a client):

| Site | Entry | What a refusal does |
|---|---|---|
| niue-core main.rs:2621 `web::Query<audit::AuditQuery>` (audit/mod.rs:33 `from`, `to`: `Option<DateTime<Utc>>`) | serde `Deserialize` of `DateTime<Utc>` via serde_urlencoded | 400 `Query deserialize error: <kind text>` (see "For core and fi_store") |
| niue-fi-core/backend main.rs:4950, same struct (backend audit/mod.rs:33) | same | same |
| backend kyc.rs:1245 `Json<ComplianceMonitoringEventIngestRequest>` (types.rs:1206 `occurred_at`) | serde `Deserialize` of `DateTime<Utc>` via serde_json | the json extractor's error with the kind text |
| kyc-vault handlers.rs:149 `Json<AuditIngestRequest>` (audit.rs:18/40 `events[].timestamp`) | same | same |
| backend fi_case_state/account_deletion/model.rs:75 `wire_time::deserialize` (stored `created_at` / `updated_at`) | `parse_from_rfc3339` with `D::Error::custom(ParseError)` | the strict kind text, then the canonical-milliseconds check |

Direct calls whose kind is discarded (`.ok()`, `.is_err()`, `map_err(|_| ..)`):
`parse_from_rfc3339` at backend registration.rs:1196, fi_case_state.rs:933,
fi_retail_state.rs:992, niue_settlement.rs:206, kyc-vault compliance.rs:1819
and 4281; `NaiveDate::parse_from_str(_, "%Y-%m-%d")` at niue-core
redemption_evidence.rs:118, backend consumer_protection.rs:152,
niue_settlement.rs:114, kyc-vault compliance.rs:1816 and 4285. Test-only:
backend retail_account_deletion.rs:744, types.rs:2952, niue_settlement.rs:486/492,
account_deletion/model.rs:444, bin/fi_admin_lifecycle.rs:1390
(`"...".parse::<DateTime<Utc>>()`), main_tests.rs (7), kyc-vault
compliance.rs tests (17). No service deserializes `NaiveDate` through serde
(niue_settlement's `NaiveDate` fields are `#[serde(skip)]`); 88
`Deserialize` structs carry `DateTime`/`NaiveDate` fields, almost all stored
records read back from the service's own writes.

## Used surface (ripgrep over niue-payments `*.rs`)

| Rust | Uses | Port |
|---|---|---|
| `Utc::now()` | 383 | caller: `from_timestamp_millis(os_unix_ms())` |
| `.timestamp_millis()` | 105 | `chrono_time::timestamp_millis` |
| `.timestamp()` / `.timestamp_subsec_nanos()` | 35 / 1 | the `secs` / `nanos` fields |
| `Duration::seconds/minutes/hours/days/milliseconds` | 55/40/16/7/3 | `seconds`, `minutes`, `hours`, `days`, `milliseconds` (the `try_` forms: `None` where chrono panics) |
| `DateTime::parse_from_rfc3339` | 36 | `chrono_parse::parse_rfc3339`, kind `rfc3339_error` |
| `s.parse::<DateTime<Utc>>()` and serde `Deserialize` | (serde fields) | `parse_rfc3339_relaxed`, kind `rfc3339_relaxed_error` |
| `.with_timezone(&FixedOffset / Utc)` | 34 | `chrono_time::to_local(d, offset_minutes)` |
| `.to_rfc3339()` / `.to_rfc3339_opts(form, z)` / serde `Serialize` | 24 / 3 | `chrono_text::format_rfc3339(f, o, AutoSi, false)` / `(f, o, form, z)` / `(f, 0, AutoSi, true)` |
| `.timestamp_micros()` | 13 | `timestamp_micros` |
| `.format("%Y-%m-%d")` / `.format("%Y%m%d")` | 11 / 5 | `format_date(_, _, _, false/true, _)` |
| `.format("%Y-%m-%dT%H:%M:%SZ")` | 1 | `format_rfc3339(f, 0, Secs, true)` |
| `.date_naive()` | 11 | `local_date_days` then `civil_from_days` / `date_from_epoch_days` |
| `DateTime::from_timestamp_millis` / `from_timestamp` / `Utc.timestamp_opt` / `timestamp_millis_opt` | 9 / 3 / 3 / 2 | `from_timestamp_millis` / `from_timestamp` |
| `.signed_duration_since` | 9 | `signed_duration_since` |
| `.num_seconds()` / `.num_days()` / `.num_nanoseconds()` | 9 / 1 / 1 | same names |
| `NaiveDate::parse_from_str(s, "%Y-%m-%d")` | 5 | `parse_date`, kind `date_error`; with the round-trip check, `chrono_text::parse_date_canonical` |
| `.year()` / `.weekday()` | 4 / 1 | `Fields.year` / `chrono_civil::iso_weekday(local_date_days(..))` |
| `.checked_add_signed` / `+ Duration` | 3 | `checked_add_signed`, `checked_sub_signed` |
| `NaiveDate::from_epoch_days` | 2 | `date_from_epoch_days` |
| `with_ymd_and_hms`, `and_hms_opt`, `FixedOffset::east_opt`, `succ_opt` | 2 / 1 / 1 / 1 | `from_local(Fields, offset)`; `succ_opt` is `days_from_civil + 1` |

## Public API

`chrono_time`:
* `struct DateTime { secs: i64, nanos: u32 }` (chrono's `DateTime<Utc>`:
  nanos up to 1,999,999,999 for a leap second, only at second 59);
  `struct Fields { year, month, day, hour, minute, second, nanos }`;
  `struct TimeDelta { secs: i64, nanos: u32 }` (|total| <= i64::MAX ms);
  constants `SECS_MIN/MAX`, `DATE_DAY_MIN/MAX`, `DATE_YEAR_MIN/MAX`
  (-262143..=262142), `NIUE_OFFSET_MINUTES = -660`.
* `is_valid`, `from_timestamp(secs, nanos)`, `from_timestamp_millis(ms)`,
  `timestamp_millis(d)`, `timestamp_micros(d)`.
* `to_local(d, offset_minutes) -> Option<Fields>`,
  `from_local(f, offset_minutes) -> Option<DateTime>`,
  `local_date_days(d, offset_minutes)`, `date_from_epoch_days(days)`.
* `delta_new`, `seconds`, `minutes`, `hours`, `days`, `milliseconds`,
  `num_seconds`, `num_days`, `num_nanoseconds`.
* `checked_add_signed(d, t)`, `checked_sub_signed(d, t)`,
  `signed_duration_since(a, b)` with chrono's leap-second rules.

`chrono_civil`: `is_leap_year`, `month_length`, `days_from_civil`,
`civil_from_days`, `iso_weekday` (1 = Monday), `struct CivilDate` (a copy of
`niue-payments/niue-makoto/calendar/src/civil*`, apart from a provenance
line, so both agree; the two now link side by side).

`chrono_text`:
* `enum SecondsFormat { Secs, Millis, Micros, Nanos, AutoSi }`.
* `format_rfc3339(f, offset_minutes, form, use_z, out) -> usize`: chrono's
  `write_rfc3339` byte for byte (years 0..=9999 in four digits, others as
  `{:+05}`; a leap second as second 60; `Z` only when asked for and the
  offset is zero). `out` needs 38 bytes.
* `format_date(year, month, day, compact, out) -> usize`: `%Y-%m-%d` /
  `%Y%m%d` (same year rule). `out` needs 13 bytes.
* `parse_date_canonical(s) -> ParsedDate`: `parse_date` accepted only when
  `%Y-%m-%d` writes the input back.

`chrono_parse`:
* `struct ParsedDateTime { ok, secs, nanos, offset_minutes }`,
  `struct ParsedDate { ok, year, month, day }` (all zero when not ok).
* `parse_rfc3339(s)`: `DateTime::parse_from_rfc3339`: exactly 4-digit year,
  `T`/`t`/space, fraction of any length (first nine digits count), `Z`/`z`
  or `+`/`-`/U+2212 `HH:MM` up to 23:59, second 60 as a leap second.
* `parse_rfc3339_relaxed(s)`: `str::parse::<DateTime<Utc>>` (serde):
  Unicode whitespace before every number and around separators, 1-2 digit
  fields, signed years of any length, `UTC` in any case, offsets with any run
  of `:` and whitespace between hours and minutes, trailing whitespace.
* `parse_date(s)`: `NaiveDate::parse_from_str(s, "%Y-%m-%d")`.
* New: `parse_date_relaxed(s)` (`str::parse::<NaiveDate>`: whitespace may
  also precede each `-` and follow the day); `rfc3339_error`,
  `rfc3339_relaxed_error`, `date_error`, `date_relaxed_error` (the kind,
  0 when parsed); `error_text(kind, out)`; constants `PE_*`, `PE_TEXT_MAX`.

## What is proved

* `chrono_civil`: the calendar package's results (round trips between day
  numbers and dates over +-10^9 years, leap years, month lengths, weekday).
* `chrono_time`: every result exactly as a formula of the inputs:
  `from_timestamp` is `valid_instant`; `timestamp_millis` = `secs * 1000 +
  nanos / 10^6`; `to_local` fields are the civil date and time of `secs + 60
  * offset` (`from_local` is its inverse); `TimeDelta` constructors and
  accessors with chrono's range and rounding; `checked_add_signed` / `sub` /
  `signed_duration_since` follow `NaiveTime::overflowing_add_signed` and
  `signed_duration_since` including leap seconds, and return `None` exactly
  where chrono does (or where chrono would panic).
* `chrono_text`: `format_rfc3339` and `format_date` byte for byte against
  spec functions of the fields (`rfc_byte`, `date_byte`), with exact lengths
  and unchanged output on refusal; `parse_date_canonical` returns a valid
  date whose `%Y-%m-%d` text is the input.
* `chrono_parse`: for all four entries, acceptance and the error kind of
  every refusal are exactly the kind specs (the reject side is now stated:
  a parser refuses exactly when its kind spec is non-zero). `parse_rfc3339`
  also returns `offset_minutes == strict_off(s)` (the offset written) and
  `secs == utc_secs(fields of the text, offset)` with the leap-second flag;
  the relaxed parsers and `parse_date` return only valid instants / dates in
  chrono's range. `error_text` writes exactly the kind's text (per-kind byte
  equalities `text_1` .. `text_7`), or nothing when `out` is too short or the
  number is no kind.

## Dropped or weakened contracts

* The relaxed date-time parser's and the date parsers' returned values are
  not tied to the text in the contract (only acceptance and kind are); the
  conformance harness checks every value against the chrono transcription.
* The fraction digits of `parse_rfc3339` are not in its contract (only the
  leap-second flag); the harness checks them. The executable fraction scan
  saturates at 999,999,999 on branches that nine digits cannot reach.
* Offsets are whole minutes (every use in niue-payments is): chrono's
  second-resolution `FixedOffset` is not offered.
* `weekday` was dropped from `time`: callers combine `local_date_days` and
  `chrono_civil::iso_weekday`.
* Inputs are bytes; Rust's are `&str`. For invalid UTF-8 the parsers still
  answer (a byte that is not ASCII whitespace or part of a whitespace
  character is refused); the harness only feeds valid UTF-8.
* Removed (it was in the previous notes): "chrono's error kinds are not
  reproduced". They are, and the contracts decide them.

## Conformance

`conformance/` (`chrono_vectors`) reads `[mode][len][payload]` records (day numbers; instants
with an offset; texts; duration and arithmetic records) and prints every result. A text record
prints the four parsers' outcomes and each entry's kind with its text (`k|text|`).

```
sh libraries/chrono/conformance/compare.sh
SANITIZE=1 SAMPLE=10 sh libraries/chrono/conformance/compare.sh
```

The [script](conformance/compare.sh) needs the self-hosted tools and a C11 compiler. `BIN`
selects the tools. `SANITIZE=1` adds AddressSanitizer and UndefinedBehaviorSanitizer to every
build. With `SAMPLE=N` as well, only one more build has them. It reads every Nth record of
each kind, the last and longest ones, and all texts that the four parsers refuse, which the
shared [sampler](../conformance/sample/src/main.mkt) chooses. `SAMPLE=10` ran here: 73,244
records, of which 50,907 are texts, with all 45,839 refused ones.

The script runs the harness as is and with contracts checked, and compares every
line with the [reference](conformance/reference/src/main.mkt), which shares no code with the
library:

* [`chrono`](conformance/reference/src/chrono.mkt) transcribes chrono 0.4.45: `format/scan.rs`
  (`number`, `nanosecond`, `char`, `colon_or_space`, `timezone_offset`), `format/parse.rs`
  (`parse`, `parse_internal` for Literal, Space, the Numeric items Year..Nanosecond, Fixed
  Nanosecond and the TimezoneOffset family; `parse_rfc3339`; `parse_rfc3339_relaxed`;
  `FromStr for DateTime<FixedOffset>`) and `format/parsed.rs` (setters, `set_if_consistent`,
  `to_naive_date`, `to_naive_time`, `to_naive_datetime_with_offset`, `to_datetime`), with
  kinds and `Display` texts;
* [`separate`](conformance/reference/src/separate.mkt) parses the strict, the relaxed and the
  `%Y-%m-%d` texts again without following chrono's code, and must agree on every text;
* [`model`](conformance/reference/src/model.mkt) and
  [`calendar`](conformance/reference/src/calendar.mkt) write the lines for days, instants and
  durations;
* [`corpus`](conformance/reference/src/corpus.mkt) repeats CPython's generator with seed
  20261218.

The expectations of chrono's own tests are in two tables. [`entries.tsv`](conformance/cases/entries.tsv)
has 165 for the four entries: `test_rfc3339` (with explicit kinds), the `parse_from_rfc3339`
asserts of `test_datetime_rfc3339`, `test_datetime_from_str`, the valid and invalid lists of
`test_parse_datetime_utc` and `test_date_from_str`, and the `"%Y-%m-%d"` case of
`test_date_parse_from_str`. The texts are also records, so the library answers them too.
[`items.tsv`](conformance/cases/items.tsv) has 521 for lists of items, which check the
transcription: every `check` / `parses` in `test_parse_whitespace_and_literal` ..
`test_parse_practical_examples` whose items the transcription has. Another 159 use names,
AM/PM, ordinals, timestamps or weeks. `test_issue_1010` uses `NaiveDateTime::parse_from_str`
with an arbitrary format, outside the entries.

The reference is a port of `conformance/compare.py` at revision `924fb0a69`. Its functions
`entry_known_answers` and `item_known_answers` read both tables from the sources of chrono
0.4.45. The script pins the SHA-256 of the records and of the expected lines that
`corpus` and the `model_*` functions gave there. That tool also compared the same expected
values with Python 3.12 `datetime` and `calendar` where Python can represent them (years
1..=9999, microseconds, no leap second): 89,471 days, 42,269 instants, 15,978 duration records
and every strict text. Deliberate differences: 605 leap seconds, year 0 once, `z` or U+2212
in 10 texts, and 1,826 texts that Python accepts and RFC 3339 does not.

The records: 99,407 day records (every day 1970-01-01 ..= 2200-12-31, chrono's and the
calendar's range edges, random days over the whole range), 92,400 instant records (range edges
with every nanosecond edge and offsets 0, -660, +-1439, +-1440, leap seconds, random instants
1970..2200 and over the whole range), 96,742 text records (RFC 3339 forms of 20,000 instants, a
hand-written malformed corpus, 40,000 mutations including Unicode whitespace and near misses,
15,000 generated dates, and the 165 texts of chrono's tests), 31,523 duration records.
[`expected.txt`](conformance/cases/expected.txt) has the texts accepted and refused by kind.

## For fi_cases

`fcs_body::stamp_text(t, out)` (fi_cases' private copy of chrono's serde
`Serialize` text) agrees with chrono on every instant tried: a scratch probe
(`target/probe_stamp`, removed afterwards)
linking `niue_calendar` and the renamed chrono, with `stamp_text` copied
verbatim from fi_cases/src/fcs_body.mkt (sha256 8b143410…2b490b; only `pub`
dropped and its fcs_body.spec contract written inline), fed 202,553 instants
(range edges ±60 s with 23 nanosecond edges including leap and invalid
values, i64 extremes, years 0/9999/10000 boundaries, 200,000 random):
140,074 written by both, byte-equal; 62,479 refused by both; 0 differ.
Once chrono links there, the replacing call is

```
use chrono_text::format_rfc3339;
use chrono_text::SecondsFormat;
use chrono_time::to_local;
use chrono_time::DateTime;

// stamp_text(t, out), for out.len() >= 38 (chrono_text::RFC3339_MAX_LEN):
let n: usize = match to_local(DateTime { secs: t.secs, nanos: t.nanos }, 0) {
    Some(f) => format_rfc3339(f, 0, SecondsFormat::AutoSi, true, &mut out),
    None => 0,
};
```

One difference: `format_rfc3339` returns 0 and writes nothing when `out` is
shorter than 38 bytes even if the text would fit, where `stamp_text` writes
any text that fits; write to a 38-byte buffer and copy if the caller's
buffer is smaller. `format_rfc3339`'s contract states every byte
(`rfc_byte`), which `stamp_text`'s does not. `STAMP_SECS_MIN/MAX` become
`chrono_time::SECS_MIN/MAX`.

## For core and fi_store: the `AuditQuery` date messages

`web::Query<AuditQuery>` answers a bad `from` / `to` value (after
percent-decoding; an empty value is parsed too and refused as too short)
with `Query deserialize error: ` and chrono's text. With
serde_urlencoded's framing:

```
let kind: u8 = chrono_parse::rfc3339_relaxed_error(&value);
if kind != 0 {
    let mut text: [u8; 44] = [0; 44];                 // PE_TEXT_MAX
    let n: usize = chrono_parse::error_text(kind, &mut text);
    let w: Written = serde_urlencoded::custom_message(FRAME_QUERY, &text[0..n], &mut out);
}
```

A scratch probe (`target/probe_audit`, removed afterwards) linking
serde_urlencoded and the renamed chrono ran exactly
this on 9,024 values (the quick text corpus and the known answers; kinds
0: 3,847, 1: 738, 2: 10, 4: 3,088, 5: 908, 6: 433) against "Query
deserialize error: " + the transcription's text: 0 differ.

## Missing compared with chrono

Time zones other than fixed offsets (`Local`, tz database), `NaiveTime` /
`NaiveDateTime` as separate types, general `strftime` / `parse_from_str`
formats (only the formats in use), `Months` arithmetic, ISO week dates,
RFC 2822, serde impls (the port is the text functions and kinds),
`Display` of the types, and second-resolution offsets.

## Checker limits hit (head-d5d61bd, makoto-linear/4)

* Signed `/` and `%` in executable code are not related to the spec
  operators (even for non-negative operands): `fn f(x: i64) -> i64 requires
  x >= 0 ensures result as int == x as int / 10 { x / 10 }` stays open.
  Fix: cast to u64 first (as the calendar package does).
* Spec functions dividing by a variable raise `spec_wf` divisor obligations
  at every use; write constant-divisor variants (`tdiv_sec`, `tdiv_day`).
* "one-layer recursive equations" / "universal instantiation traversal" /
  "integer conditional" are budget limits of the native prover (32 observed
  calls, 4,096 instantiation visits, 32 lifted integer `if`-terms per goal).
  A postcondition about `d2(s, 17)` stayed open in a function whose context
  also held `from_local`'s facts; small helpers with term-identical
  `ensures` (`d2_of`, `s_inst`, `instant_at`) closed it.
* A loop invariant `forall i < k: s[i] == date_byte(.., i)` over a read-only
  `s` stays open ("integer conditional"); the same invariant over a buffer
  the loop writes proves (see `date_text_matches`).
* Recursive spec functions (2026-12-19): the termination check admits only
  an integer end parameter with measure `e - i`, the end test first and
  constant steps: `if i >= e { i } else if c(s, i) { f(s, i + 1, e) } else
  if w(s, i) == 2 { f(s, i + 2, e) } else { i }`. `decreases s.len() - i`
  is "unsupported recursive measure"; `f(s, i + w(s, i), e)` is "interval
  endpoints do not strictly shrink"; `if i < e && c { f(i + 1) }` is
  "original interval has no proven nonnegative length". `ws_to`, `cws_to`,
  `run_end`, `dec` have that shape.
* Indexing a `const` byte array in a spec position (`PE_TEXT[k]` in an
  invariant or `ensures`) is "unsupported sequence operation or literal";
  `error_text` states the texts as per-kind byte equalities instead, each
  written by its own straight-line function. With one 7-way `text_is`
  spec function the 14- and 21-byte texts proved and the 22- to 44-byte
  ones did not ("number of branches", "one-layer recursive equations");
  one spec function per kind (`text_1` .. `text_7`) proved all.
* A spec function with `let` bindings and `||` inside `if` conditions used
  as `result == ws_w(s, i)` is "unsupported conditional expression"; boolean
  spec functions per case (`ws1`, `ws2`, `ws3`) with `byte_is` / `byte_in`
  proved.
* An integer-valued `if` chain (`colon_kind`) used as a condition inside
  another (`off_kind_s`) hit "integer conditional"; inlining its branches
  closed it. A compound byte test in an `if` condition next to a spec
  function call with the same meaning (`utc_at`) did too until it became a
  helper `utc_ok` with `ensures result == utc_at(s@, q)`.
* `match` on an `Option` postcondition works at the caller when the callee's
  `ensures` is a `match` (`from_local`, `days_from_civil`), but chains of
  them in one function hit the budgets; `add_raw` / `stays_flag` /
  `in_range` split `checked_add_signed`.
* A negative example (`f(x) != v`) must be refuted by the contract alone.
* A `&mut [u8]` parameter is passed on as `&mut out` (E0504 otherwise).

## Decisions for the owner

* Serde forms: `Serialize` = `format_rfc3339(f, 0, AutoSi, true)` on UTC
  fields; `Deserialize` = `parse_rfc3339_relaxed` (`DateTime<Utc>`) and
  `parse_date_relaxed` (`NaiveDate`), the message `error_text` of the kind.
* Where chrono panics (`Duration::seconds` out of range, `naive_local` out of
  range, `parse_rfc3339`'s `unreachable!()`) the port returns `None` or a
  kind; callers decide.
* The `AuditQuery` messages are composed by the caller (recipe above) rather
  than by a serde_urlencoded helper: a helper would make serde_urlencoded
  depend on chrono, which Rust's serde_urlencoded does not.
