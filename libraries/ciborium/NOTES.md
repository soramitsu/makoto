# ciborium (Makoto): notes

Strict, bounded CBOR for the WebAuthn port. It replaces two decoders: the one that
`niue-core/operator-gateway/src/webauthn.rs` carries inline (`decode_item`), and the
`ciborium` 0.2.2 crate as `niue-fi-core/backend/src/auth.rs` uses it. It has one module,
`cbor`, allocates nothing and works over caller buffers.

## Status

Done for this lane. On 2026-12-18 the package checks with nothing open, its native tests
agree with the interpreter, and the conformance comparison shows no mismatches. The
commands and results are under "Verification".

## API (module `cbor`)

Types:
- `Error`: Truncated, Reserved, Indefinite, Unsupported, NonCanonical, Depth, Items, Utf8,
  Duplicate, Trailing, Limits, Missing, Type, Space.
- `Limits { max_depth, max_items, canonical }`, `Head { major, info, arg, body }`,
  `Item { major, info, arg, start, body, end }`, `Span { start, end }`.
- Constants: `DEPTH_CAP = 64`, `ITEMS_CAP = 2^32`, `MAJOR_*`.
- Spec functions: `head_width`, `info_width`, `be_value`, `arg_value`, `head_ok`,
  `tail_shaped`, `shaped`.

Decoding:
- `head(data, at, end, canonical) -> Result<Head, Error>` reads one initial byte and its
  argument. It is accepted exactly when the spec predicate `head_ok` holds.
- `item(data, at, end, lim) -> Result<Item, Error>` validates the complete item that starts
  at `at`. This is a prefix decode: bytes after the item are not examined.
- `exact(data, start, end, lim)` is `item`, but the item must use up `[start, end)`;
  otherwise `Trailing`.
- `child(data, parent, index, lim)` returns the `index`-th child of an array or map (map
  children alternate key, value).
- `get_int(data, map, key, lim)` and `get_text(data, map, key, lim)` look a key up in a map,
  by integer value or by text content.
- Accessors:
  - `uint`, `integer` (i128), `is_int`;
  - `bytes`, `text` (payload spans);
  - `boolean`, `is_null`, `text_is`;
  - `equal` (structural equality of two items).

Encoding writes shortest form only. Each function writes at `out[at..]` and returns the end:
- `put_head`;
- `put_int`;
- `put_string` (text must be UTF-8);
- `put_simple` (false, true, null).

## Accepted subset and rules

- Accepted: major types 0..5 and the simple values 20, 21 and 22.
  - Tags (major 6), floats, `undefined` and every other simple value are `Unsupported`.
  - Additional information 28..30 is `Reserved`.
  - Additional information 31 (indefinite lengths and the break byte) is `Indefinite`.
- Text must be well-formed UTF-8: no overlong forms, no surrogates, nothing above U+10FFFF.
- Depth:
  - The outermost item is at level 0. An item at level `d` is allowed when
    `d <= max_depth`, as the gateway's `ensure!(depth <= MAX_CBOR_DEPTH)` does.
  - A non-empty container at `max_depth` is therefore refused.
  - `max_depth` above `DEPTH_CAP` (64) is `Limits`.
- Entries:
  - Each array's element count, and each map's pair count, is at most `max_items`. This is
    checked before any child is read.
  - `max_items` above `ITEMS_CAP` (2^32) is `Limits`. The cap lets the decoder count a
    map's children without overflow.
- `canonical`: every argument must be in its shortest form (RFC 8949 §4.2.1 preferred
  serialization of lengths and integers). Without it any width is accepted, as the gateway
  does.
- Duplicate map keys are refused. Keys compare by decoded value, so without `canonical`,
  `0x01` and `0x18 0x01` are the same key, as with the gateway's `map_get`.
- The duplicate check compares every pair of keys in a map, so its cost grows with the
  square of the pair count, which `max_items` bounds. It steps over the values once per
  block of 64 keys. Before 2026-12-31 it stepped over all earlier values for each key, so
  one large value ahead of many small entries was read again for every one of them, at each
  nesting level. A 42,301-byte attestation object took 0.95 s of CPU under the webauthn
  backend policy, and now takes 0.02 s.
  The pairs themselves remain quadratic: with `max_items` at 100,000, a map of 10,000
  entries in 40,003 bytes takes 2.8 s of CPU in the self-hosted build (4.6 s before), so
  keep `max_items` near the 64 and 256 that webauthn sets.
- Error order: `item` validates well-formedness and the bounds over the whole item first,
  then checks every map in it for duplicate keys. `exact` then checks for trailing bytes.
  An item with both a duplicate key and a later malformation therefore reports the
  malformation. The gateway refuses both with one error, so its decisions are the same.
- Every failure is an `Error` value. The decoder never reads outside `data[at..end)`, and
  `end > data.len()` is refused.

## Gaps against the Rust code

- Gateway `decode_item`: the accept set is the same. That is depth 8 and 64 entries,
  non-canonical lengths accepted, UTF-8, duplicates compared by value, and no tags, floats
  or indefinite lengths, in exact and prefix variants. The gateway builds a value tree;
  this library validates in place and returns positions.
- Backend `ciborium` 0.2.2 (`from_reader`): the crate is lenient, and this library
  deliberately is not.
  - The crate accepts tags; bignum tags 2 and 3 of up to 16 bytes become integers.
  - It accepts half, single and double floats, `undefined` (read as null), indefinite-length
    strings, arrays and maps, and non-canonical lengths.
  - It keeps duplicate map keys, and the backend's lookups then take the first.
  - It has a 256-level recursion limit and no entry bound, and `from_reader` ignores
    trailing bytes.
  - The webauthn library uses this strict decoder for the backend policy too, with depth 16
    and 256 entries (owner decision below).
- There is no value tree, no `serde`, and no floats or tags in the encoder.

## What is proved

`kamotsu check` proves every obligation natively (makoto-linear/4). Nothing is assumed:
no `assume`, `axiom` or lemma.

Memory and arithmetic safety, everywhere:
- Every index lies inside its buffer, and no arithmetic overflows.
- Every loop terminates. `walk` recurses with the measure `max_depth - depth`.

`head`:
- Accepted exactly when `head_ok`.
- `major`, `info`, `arg` and `body` are exactly as RFC 8949 defines them (`arg_value`,
  `info_width`).
- `canonical` refuses every non-shortest argument.
- Information below 24 is accepted, and 28..31 is refused.

`item`:
- On success the item lies inside the window: `end <= data.len()`, `it.start == at < it.end <= end`.
- Its head is the head at `at`.
- `shaped(it, lim)` holds:
  - the head is at least one byte;
  - a string ends exactly `arg` bytes after its head;
  - integers and simple values end at their head;
  - a container has at most `max_items` entries;
  - there is no tag, and only simple values 20 to 22.
- `max_depth > DEPTH_CAP`, `max_items > ITEMS_CAP`, a tag head, and information 28..31 are
  each refused.
- This is the totality contract: every input gives `Ok` or an `Error`, and nothing is read
  outside `data[at..end)`.

`exact`: on success the item covers exactly `[start, end)`, with the same head and shape
facts as `item`.

`child`, `get_int`, `get_text`:
- The result lies inside the parent's span and inside the buffer, and is `shaped`.
- The wrong major type is refused, and so is an array index past the end.

Accessors: `uint`, `bytes`, `text`, `boolean` and `is_null` are exact. `is_int` is exact.
`text_is` and `equal` are sound in the direction that their results imply.

Encoder:
- The output length never changes.
- `put_head` writes exactly `head_width(arg)` bytes and succeeds whenever 9 bytes are free
  and `major <= 7`.
- `put_int` and `put_string` stay inside `out`.
- `put_simple` refuses anything but 20..22.

Examples: 41 `example`s, at least one positive and one negative for every `pub fn`. The
positive ones also run natively.

Dropped contracts (weaker than first written):
- `put_string` states `at + s.len() < n <= out.len()`, not the exact length. The exact
  form failed with "no bounded linear refutation".
- The byte-exact output of the encoder is covered by the conformance re-encoding instead.

## Conformance

[model](conformance/model) is an independent decoder and encoder written in Makoto from
RFC 8949 and the gateway's rules. [reference](conformance/reference) uses it to write
the inputs and the lines that the [driver](conformance/src/main.mkt) must print.
[compare.sh](conformance/compare.sh) compares them exactly:
- decision and refusal reason;
- end position;
- decoded value, read back through `child`;
- re-encoding through `put_*`;
- map lookups through `get_text` and `get_int`.

Each input is run under 4 modes (canonical, exact, prefix) and 5 limit pairs
((8,64), (16,256), (2,3), (0,64), (64,1000)).

The gateway's known answers also run once under its own limits.

The script also times one map with its large value in the first entry and in the last,
and fails if the first order costs more than 4 times the second. The ratio was 11.6 for
the check before 2026-12-31 and is 1.0 to 1.1 now. With the self-hosted compiler
(2027-01-01) the old check has 6.7 in the ordinary and 19.0 in the checked build, and the
present one 1.0 and 1.2.

```sh
sh libraries/ciborium/conformance/compare.sh    # from the repository root
```

`BIN` names the directory of the [self-hosted tools](../../toolchain/README.md) and
`SANITIZE=1` adds AddressSanitizer and UndefinedBehaviorSanitizer. The script builds the
driver with and without the companion contracts. It pins the SHA-256 digests of all
records and lines, which are those of the Python reference that this one replaced
(`reference.py` and `compare.py` in this directory at revision `81332960b`, seed
20261218, Python 3.12).

| Corpus | Inputs | Records | Accepted | Mismatches |
| --- | --- | --- | --- | --- |
| RFC 8949 Appendix A (values in the subset) | 37 | 740 | 704 | 0 |
| Appendix A outside the subset (floats, tags, indefinite, simple values) | 44 | 880 | 0 | 0 |
| Gateway known answers (test 7 of `webauthn.rs`) | 9 | 180 | 46 | 0 |
| Malformed | 862 | 17240 | 3850 | 0 |
| Maps of 63 to 256 pairs, with and without one repeated key | 58 | 1160 | 36 | 0 |
| Truncated prefixes | 212 | 4240 | 20 | 0 |
| Random | 4000 | 80000 | 70282 | 0 |
| Random mutated | 4000 | 80000 | 25185 | 0 |
| Gateway known answers under the gateway's limits | 9 | 9 | 2 | 0 |
| Total | 9231 | 184449 | | 0 |

## Verification

    K=target/head-d5d61bd/kamotsu
    $K --package libraries/ciborium check
        Makotoc  proof replay accepted all 740 obligations (makoto-linear/4)
        Kamotsu  check passed: 41 functions, 7 spec functions, 0 lemmas, 41 examples
    $K --package libraries/ciborium test --native
        Interpreter  41 of 41 tests and examples passed
        Native  41 agree with the interpreter, 0 disagree, 0 not run natively

## Checker limits met (makoto-linear/4, kamotsu head-d5d61bd)

How a failing obligation reads:
- When the context of a return is large, the reason given for an open obligation is often
  not the real cause. "unsupported logic function application", "unsupported record or
  enum expression" and "no bounded linear refutation" all appeared at `return Err(e)`
  statements whose goal is trivially true.
- In `walk` the same return passed at about 90 hypotheses and failed at about 100 (see
  `explain`).
- The cures were all reductions:
  - move code into helpers with short contracts (`leaf_end`, `child_head`, `build`);
  - write guards as single comparisons rather than `a || b` / `a && b`;
  - avoid nested loops (`walk` counts children with one `while`);
  - avoid calls between the loop head and a return (duplicate keys moved to the
    `distinct` pass).

Constructs to avoid:
- `?` inserts `From::from`, and the postcondition at that return fails with "unsupported
  logic function application". Use an explicit `match` and `return Err(e)`.
- `Ok(v) => Ok(v)` fails, and so does a struct literal as a match-arm tail. Pass on the
  callee's `Result` variable itself (`let r = f(..); r`). Build results as
  `let x: T = T { .. }; Ok(x)`.
- `unwrap_spec(result).field` with a struct payload, and spec `if` inside such a clause,
  give "unsupported conditional expression". State postconditions as
  `match result { Ok(x) => ..., Err(_) => true }`.
- A long postcondition at a struct-building return fails where the same facts split into
  several `ensures` clauses pass.
- Shape facts that are needed at a return are cheapest as runtime re-checks just before it
  (`build`), because they cannot fail.
- Nested `while` loops whose outer measure relies on the inner loop's progress fail
  termination with "native proof limit: number of branches" (`print_hex` in the driver).
  Use one loop.
- Examples are proved from the contract. A negative example must be excluded by the
  contract, and `== None` does not count as one.

Language limits:
- In 0.2, `let s: &[u8] = &buf[a..b];` is refused (E0212, local reference bindings). Pass
  the slice expression straight into the call.
- `for i in 0..32` gives `i` the type i32; bind the bound to a `usize` first.

## Owner decisions

- Backend CBOR strictness and limits: the backend now refuses tags, floats, indefinite
  lengths and duplicate keys, and bounds depth at 16 and entries at 256. Real
  authenticators emit CTAP2 canonical CBOR, which is inside this subset.
