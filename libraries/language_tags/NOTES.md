# language_tags

`Accept-Language` items with actix's q-values, and BCP 47 language tags as
language-tags 0.3.2 parses them, for the Niue Pay middleware port. Makoto 0.2,
`makoto-linear/4`, no dependencies, no capabilities, allocation-free (results
are spans into the caller's bytes).

## Status

| Check | Result (2026-12-18, frozen `head-d5d61bd` kamotsu) |
| --- | --- |
| `$K --package libraries/language_tags check` | passed: 399 obligations proved, 0 open; 31 functions, 5 spec functions, 0 lemmas, 14 examples |
| `$K --package libraries/language_tags test --native` | 14 of 14 examples pass in the interpreter; 14 agree natively, 0 disagree |
| `sh libraries/language_tags/conformance/compare.sh` | plain build and build with contracts checked: 984,597 records (83,158 items kept), 0 mismatches |

`$K = /Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu`.

## Used surface in niue-payments

`rg -n 'AcceptLanguage|LanguageTag|Preference::|Quality|primary_language|from_tag'`
over the four services:

| Rust | Where | Ported as |
| --- | --- | --- |
| `AcceptLanguage::parse(&req)` (actix-web 4.15, actix-http 3.18.12 `from_comma_delimited`, `QualityItem::from_str`; the gateway pins actix-http 3.13.6, same code) | `backend/src/locale.rs`, `kyc-vault`, `operator-gateway` via `niue-makoto/actix_locale.rs` | `first_invisible` per header value, then `next_item` in a loop |
| `HeaderValue::to_str` failing (a byte outside tab and 32..=126) makes the whole parse fail, and both services answer English | same | `first_invisible(value) == value.len()` is `header_ok` |
| `Preference::from_str` (`*` is `Any`) | same | `Item.any` |
| `LanguageTag::parse`, `primary_language()` | same | `parse_tag`, `Item.primary_end` / `Tag.primary_end` |
| `primary_language().eq_ignore_ascii_case("en" / "niu" / "ja")` | `actix_locale.rs` `kind` | `eq_ignore_case(value, start, primary_end, b"en")` |
| `Quality` as thousandths (`actix_locale.rs` `thousandths`) | same | `Item.quality` |
| `Language::from_tag(tag)` = `tag.trim().parse::<LanguageTag>()` | `backend/src/locale.rs` | `parse_trimmed` |

Composition with `niue-makoto/locale` (the negotiation kernel stays there):
for each header value in order, `header_ok &= first_invisible(v) == v.len()`;
then `at = 0; loop { it = next_item(v, at); if !it.found break; kind = if
it.any { ITEM_ANY } else if eq_ignore_case(v, it.start, it.primary_end, "en")
{ ITEM_EN } ...; fi_observe(&mut s, kind, it.quality, position); position +=
1; at = it.next }`, numbering positions from 0 across all values as
`header.iter().enumerate()` does. The two wildcard policies (FI: explicit
ranges beat `*`; gateway: `*` means English) are `fi_finish` / `gw_finish` and
are unchanged.

Left out: the rest of language-tags (canonicalization, extensions and variants
as values, `matches`, registry checks — language-tags 0.3.2 does none of these
for `parse` either), `Accept-Language` serialization, `QualityItem::max`/`min`
helpers, other headers with q-values (no service reads them).

## Public API (`src/language_tags.spec.mkt`)

| Function | Contract (proved) |
| --- | --- |
| `first_invisible(value) -> usize` | the first byte `HeaderValue::to_str` refuses, or `len`: every earlier byte is visible, and the byte at the result (if any) is not |
| `next_item(value, at) -> Item` | spans ordered `at <= start < primary_end <= end <= next <= len`, `at < next`; quality at most 1000; `any` means the single byte `*`; otherwise every byte of the range is a letter, digit or `-`; not found is `NO_ITEM`, and always so when `at >= len` |
| `parse_tag(text) -> Tag` | accepted tags span the whole text, made of letters, digits and `-`, with a non-empty primary subtag; failure is `NO_TAG` |
| `parse_trimmed(text) -> Tag` | the same on the trimmed span |
| `eq_ignore_case(a, start, end, lit) -> bool` | `result == span_eq_ci(a, start, end, lit)` exactly: in range, same length, and `lower(a[start + k]) == lit[k]` for every `k`. For a lower-case `lit` this is `str::eq_ignore_ascii_case`; the services only pass "en", "niu", "ja" |

### What is proved, and what is only tested

Proved: memory and arithmetic safety, the contracts above (structural facts),
the examples. Only tested (differential run): that the items, their order, the
spans and the qualities are exactly actix's, that `parse_tag` accepts exactly
what language-tags 0.3.2 accepts, and the Unicode trimming of `parse_trimmed`.

### The f32 quality rule

actix computes `Quality::try_from(f32)` as `(v * 1000f32) as u16` on the
`f32` nearest to the decimal text. The library computes the quality from the
decimal digits with integers: `floor(x * 1000)` for a value that is not an exact
multiple of 0.001, and `n` for `x = n/1000`, except `n` in
{251, 253, 502, 506, 511}, which give `n - 1` because `fl32(n/1000) * 1000`
rounds below `n` in `f32`. The exception table was derived and is checked by an
exact model of `f32` arithmetic (128-bit integers, round to nearest even) over every `n/1000` and every q-value of up to five characters.
Accepted q-value syntax is Rust's `f32::from_str` grammar
(`[+-]?(digits[.digits?]|.digits)([eE][+-]?digits)?`, with `inf`, `infinity`,
`nan` out of range), `q=`/`Q=` with at most five characters after it, the value
in `0.0..=1.0`; `-0` and `-0.0` are 0.

## Conformance

```sh
sh libraries/language_tags/conformance/compare.sh
```

The script needs the [self-hosted tools](../../toolchain/README.md) and a C11
compiler. `BIN` selects the tools, by default `target/toolchain`. The script
pins the SHA-256 of the records and of the expected lines. Both digests were
computed with Python 3.12.16 from `corpus` (seed 20261218) and `ref_line` of
`conformance/compare.py` at revision `924fb0a69`. That model used
`fractions.Fraction`.

`SANITIZE=1` adds AddressSanitizer and UndefinedBehaviorSanitizer to every
build. With `SAMPLE=N` as well, only one more build has them. It reads every
Nth record of each kind, the last and longest ones, and all refused tags,
which the shared [sampler](../conformance/sample/src/main.mkt) chooses.
`SAMPLE=20` ran here: 114,527 records, with all 68,715 refused tags.

The [reference](conformance/reference/src/main.mkt) is a transliteration of the actix and language-tags code with an
exact `f32` model (the library uses integers and the exception table, so the
two computations are independent). Corpus: real browser headers, every
grandfathered tag in several cases, private-use tags, every q-value of up to
five characters over `0-9 . e E + -`, the `n/1000` grid,
random tags and headers, byte mutations, Unicode white space around tags for
`parse_trimmed`, an `eq_ignore_case` grid.

Deliberate differences: none in behaviour. `eq_ignore_case` compares with a
lower-case literal (see above).

## Checker limits met (with minimal reproductions)

1. A spec function on `u8` that adds to its argument must return `int`
   (`spec fn lower(b: u8) -> u8 { b + 32 }` is E0500 "expected u8, found int").
2. Private helpers are used through their contracts only: `is_digit` without
   `ensures result == (b >= 48 && b <= 57)` leaves `t[k] - 48` (overflow) open
   in its callers.
3. A spec function quantifying over `t[i]` needs its own bounds
   (`0 <= s && e <= t.len() && forall |i in s..e| ...`), otherwise the index is
   an open `spec_wf` obligation.
4. A loop invariant comparing two case-folded bytes,
   `forall |j in 0..i| lower(a[start + j]) == lower(b[j])`, exceeds the native
   prover's 128 surviving branches (K0207 "inequalities per branch"): each
   `lower` unfolds to a three-way case split. Comparing with a lower-case
   literal (`lower(a[start + j]) == lit[j]`, as `libraries/http1` does) proves.
5. `let d: &[u8] = &data[0..n];` is refused (E0212); pass the slice directly.

## Decisions for the owner

- None blocking. `next_item` assumes the caller has checked
  `first_invisible(value) == value.len()` (actix refuses the whole header
  otherwise); its result on such values is still memory-safe and defined.
