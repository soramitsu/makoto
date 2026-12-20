# serde_json for Makoto 0.2: working notes

Status: library complete and checked; see "Status" at the end (kept current).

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

Kasumi computes the canonical form of a document as
`serde_json::from_slice::<Value>` followed by
`serde_json::to_writer(CanonicalJsonValue(&value))`. The workspace enables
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
     (`"-0".parse::<i64>() == Ok(0)`). Integers outside those ranges keep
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
- Numbers: `u64_value`, `i64_value`, `u128_value`, `i128_value` (exact;
  `ERR_RANGE` outside the type, `ERR_FLOAT` for a fraction or exponent, `-0`
  reads as 0), `is_integer` (the predicate that rejects floats and
  exponents), `number_text` (the decimal text span). Nothing converts to a
  float.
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
K=/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu
/opt/homebrew/bin/python3.12 -I conformance/compare.py --kamotsu $K --backend native
/opt/homebrew/bin/python3.12 -I conformance/compare.py --kamotsu $K --backend interpreter
/opt/homebrew/bin/python3.12 -I conformance/compare.py --kamotsu $K --backend native \
    --skip-build --random 5000 --seed 1
```

The interpreter stops a run after 10^7 execution steps, so the script feeds
it batches and reports any record that alone exceeds the limit as skipped
(covered by the native run).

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
- No `f64` conversion anywhere.

## Owner decisions wanted

- Repeated keys: refused in the canonical form (Kasumi's `decode_exact` and
  typed serde structs refuse them too, `Value` keeps the last). Confirm.
- Receipt profile numbers: refused unless integer within `±(2^53 − 1)`,
  slightly stricter than the Rust writer for inputs no typed receipt can
  produce. Confirm.

## Status

- `json_scan`, `json_read`, `json_canon`, `json_write`: written, checked
  with nothing open, examples pass in the interpreter and agree natively.
- `$K --package libraries/serde_json check` (from the makoto root):
  `check passed: 168 functions, 3 spec functions, 0 lemmas, 126 examples`,
  2363 obligations replayed.
- `$K --package . test --native`: 126 of 126 interpreter examples pass, 126
  agree natively, no example reports "differs".
- Conformance, native: 7575 records agree (1259 documents: 806 accepted,
  453 refused; 11 exact-object cases; 10 Rust known answers), plus two
  5000-document random runs (seeds 1 and 2: 47165 records each) agree.
- Conformance, interpreter: 7563 records agree and 12 were skipped because
  each alone exceeds the reference interpreter's 10^7-step limit (the dump and canonical operations on the
  70 000-byte string (5 records), the dump and both canonical profiles on
  the two 500-member objects (6), and the Kasumi canonical operation on 127
  nested objects (1), identified by rerunning those documents alone; all 12
  agree natively). The run takes about 45 minutes on the shared
  machine, mostly proof replay and the shared witness-cache lock per batch.
- Python's default `json.loads` accepts 15 corpus documents that the
  library refuses: 3 NaN/Infinity, 5 lone surrogates, 7 deeper than 127.
