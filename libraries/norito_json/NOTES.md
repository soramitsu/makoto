# norito_json: notes

A Makoto 0.2 validator that is to accept exactly the JSON texts that Rust's
`norito::json::validate_json` accepts.

Status, 2026-12-23: **written and checked; ready to wire once the coordinator has
re-run the checks** under "Evidence". It decides exactly the grammar in
`njson_validate.spec.mkt` (proved). That this grammar is the Rust's rests on a reading
of the Rust and on a comparison with a second implementation, not on a run of the Rust.

## What is here

| Package, module | What it holds |
|---|---|
| `norito_json`, `njson_lex` | whitespace, strings with escapes and UTF-8, literals: the grammar as spec functions, and readers that return exactly their values |
| `njson_number` | number grammar and range |
| `njson_keys` | the order of decoded keys, and whether a list of keys holds two equal ones |
| `njson_validate` | the grammar of a document (`accepts`), and the validator |
| `njson_fault` | which error Rust gives, and where |
| `norito_json_message` in `message/`, `njson_message` | the texts: `Display`, `Debug`, `format_err_debug` |

`message/` is a package of its own because the escapes in the `Debug` of a duplicate
key need the Unicode tables of `serde_urlencoded`, and with them `url`,
`language_tags` and the Niue locale package. A service that only accepts or refuses
should not carry those.

The modules that were here before 12-23 are replaced. Their contracts did not say
what was accepted, they gave no error, and above 1,024 keys they looked for equal
keys by rescanning the object, which is quadratic in what a client sends. No
package depended on them.

### What the contracts say

- `accepts(text, root_depth)` in `njson_validate.spec.mkt` is the grammar, one spec
  function per production. It is written from the Rust's rule and does not mention
  the implementation.
- `decide(text, root_depth)` returns `ok` and `memory`. Unless `memory` is set,
  `ok` holds **exactly** when `accepts` does. `memory` means that an allocation
  failed; nothing is then known about the text and `ok` is false.
- `validate(text)` and `validate_at_depth(text, root_depth)` are `decide(..).ok`.
  Their contract is one-sided (`true` only for accepted text), because an
  allocation can fail. Use `decide` where the other direction matters.
- `explain(text, root_depth)` returns the first error as a class, an offset and one
  number. Proved: there is an error exactly when the text is refused. **Not proved**:
  that it is the error Rust gives. That rests on the conformance run.
- Every loop and recursion has a `decreases`. Recursion goes one level for each open
  container and stops after 33.

### How long it takes

Reading is linear in the text for each level of nesting at worst, so at most 33
times the text. Equal keys: up to 24 keys of one object are compared pair by pair.
Above that an order is sorted (heap sort, about k log k comparisons) and then
checked: that neighbours rise strictly and that every key occurs in the order. The
proof uses only the check, so nothing is assumed about the sort. The pair-by-pair
comparison is left for the case that the order cannot be used. By reading, that is
only when memory for it runs out; this is not proved, and it would cost time and not
correctness.

Measured with the built driver (checked build, processor time, 12-23): 1,048,576 bytes
with 108,649 keys take about 0.12 s for one validation, 262,144 bytes with 27,177 keys
about 0.02 s.

## Which Rust

Target: Iroha `8ad73c5c974e609edd93109c140121a3a1d8a8a2` (the pin in
niue-payments `rust-sibling-pins.env`), crate `crates/norito`. The port started
against `db4e1e461d8eb75c1c3254fb69379a3214be5a95`.

**The code changed between the two; what it accepts did not.** Read in full on
12-23 with `git diff db4e1e46 8ad73c5c -- crates/norito/src` (the crate is under
`crates/`; the path `norito/src` gives an empty diff because it does not exist).
What `validate_json` reaches:

| Piece | Change | Effect on accept set or first error |
|---|---|---|
| `validate_json_at_depth`, `finish_document` | root depth 0 is now refused inside `preflight_value`; the end check moved to a helper | none: same message, still first; same `TrailingCharacters` |
| `skip_value_at_depth` (the walk) | rewritten; number and literal reading moved to `parse_primitive`; `BTreeSet::insert` became `replace` | none: a key is still recorded after its value and the whitespace behind it, and the duplicate's name is the decoded key |
| `preflight.rs` `Scanner::run` | eight frame states became two container kinds; whitespace is skipped before `start_value` instead of inside it | none: the depth error carries no position, every other error keeps its offset |
| number grammar | `parse_number` and `parse_number_value` became `json/number.rs` `scan` and `parse` | none: same offsets; `-` integers parse as `i64` instead of `u64` plus a compare, same range |
| strings | `skip_string_bounded` became `skip_string_body` | none for text that passed the preflight, and the preflight's own string scan did not change |
| `Error`, its `Display` texts and derived `Debug`, `pos_from_offset`, `ensure_json_value_depth`, `tightest_limits`, `plain_string_prefix`, `MAX_VALUE_NESTING_DEPTH` (32) | identical text in both revisions | none |

So there is no difference to state as a predicate: one grammar predicate serves
both revisions, and a consumer verified against `db4e1e46` can be pointed at
`8ad73c5c` for this function without a change of meaning. This is a reading of
two sources, not a run of either: no Rust is built in this programme. It says
nothing about other Norito JSON functions, several of which did change.

## The rule, as read at 8ad73c5c

`crates/norito/src/lib.rs`: `validate_json` 1880, `validate_json_at_depth` 1890,
`ensure_json_value_depth` 1895, `finish_document` 3204, `skip_value_at_depth`
3882, `Error` 723, `pos_from_offset` 1102. `json/preflight.rs`: `Scanner`.
`json/number.rs`: `scan`, `parse`.

Order of the decision; the first failure is the error:

1. `root_depth == 0`: `Message("JSON root depth must be at least 1")`.
2. Leading whitespace (space, tab, LF, CR), then the **preflight** over the whole
   root value: the lexical grammar and the depth.
3. The **walk** over the same value: number range and duplicate keys.
4. Trailing whitespace, then `TrailingCharacters` if a byte is left.

- Depth: every value counts, scalars included. The root is at `root_depth` and
  nothing may stand deeper than 33. An empty container at depth 33 is accepted.
  The depth is checked before the byte is looked at, so it wins over an
  unexpected end.
- There is no size limit. Decode budgets do not bind: with no active scope the
  ceiling is `usize::MAX`.
- Strings: a raw byte below 0x20 is refused. Escapes are `" \ / b f n r t` and
  `uXXXX`; a high surrogate needs `\u` and a low one behind it; a low surrogate
  alone is refused. The Rust takes `&str`, so ill-formed UTF-8 is the caller's
  `from_utf8` failure.
- Numbers: no leading zeros. An integer must lie in `i64::MIN ..= u128::MAX`
  (`-0` is accepted). A number with a fraction or exponent must be finite as
  `f64`.
- Duplicate keys compare decoded text, so `{"a":1,"\u0061":2}` is refused. An
  error inside the second value comes before the duplicate.

## The nine Niue call sites

Taken from niue-payments HEAD `f94dff7`. All use root depth 1. Four of these
files changed since `d3111b8` (account, fees, contract_action, allocation), and
`iroha_client.rs` changed; none of the changes touches the call or its bounds.

| Site | Function | Bound before the call | Needs |
|---|---|---|---|
| `niue-core/src/native_browser_account.rs:34` | `inspect` | 1..=4,096 | accept or refuse |
| `native_browser_fees.rs:169` | `parse` | at most 4,096 | accept or refuse |
| `native_browser_contract.rs:64` | `closed` | 1..=262,144 | accept or refuse |
| `native_browser_contract_action.rs:279` | `builder` | 1..=262,144 | accept or refuse |
| `native_browser_routes.rs:124` | `decode` | 1..=262,144 | accept or refuse |
| `native_browser_scope.rs:35` | `ApplicationRoute::parse` | at most 512 | accept or refuse |
| `native_browser_scope.rs:63` | `ExecutionRoutes::parse` | at most 4,096 | accept or refuse |
| `native_browser_allocation.rs:244` | `strict_json` | none here | accept or refuse |
| `niue-fi-core/backend/src/iroha_client.rs:1351` | `fetch_contract_state_entry` | at most 1,048,576 | **error text** |

The first eight discard the error (`map_err(|_| ..)`). The ninth keeps it:
`format_err_debug` (594) writes `"{display}; debug={debug}"`, and
`backend/src/main.rs:3351` sends that text to the client in a 503
`IROHA_QUERY_FAILED`. The same line does it for `std::str::Utf8Error`. The scoped
variant of the same read is not on that path.

## For services

The calls:

**`services/core_native`**, `cnb_route.mkt` `pending_norito_json_validate` (157, called
by `decode`, which `accounts`, `review`, `request`, `prepare`, `signed` and the two
finality routes use). Root depth 1, accept or refuse. In `decode`, behind the length
check, in place of the call at 173:

```
if !njson_validate::validate(&body) {
    return r_invalid();
}
```

It replaces `std::str::from_utf8` and `norito::json::validate_json` of
`niue-core/src/native_browser_routes.rs` 122-124. It also covers the same two steps in
`native_browser_account.rs:34`, `_fees.rs:169`, `_contract.rs:64`,
`_contract_action.rs:279`, `_scope.rs:35` and `:63`, and `_allocation.rs:244`. What
comes after it, the `serde_json` decode, is still the service's. An accepted text is
UTF-8: the grammar admits other bytes than ASCII only inside strings, and there only
as well-formed sequences. An allocation failure answers 400 there; use `decide` and its
`memory` to answer something else.

**`services/torii_adapter`**, `tad_state.mkt`. `norito_json_valid` can become
`njson_validate::validate(&data)`. It then has a contract, and it no longer depends on
serde_json's canonical writer to find equal keys. For the text (its NOTES, item 5,
`pending_iroha_norito_json_error`):

```
let mut text: Vec<u8> = vec_new();
let told = njson_message::format_err_debug(&body, 1, &mut text);
```

It replaces `niue-fi-core/backend/src/iroha_client.rs` 1351-1352, both the
`from_utf8` and the `validate_json` call with their `map_err(format_err_debug)`.
`told` is false for an accepted text and when memory runs out. Needs the package
`norito_json/message`.

**`services/core_fees`**, `fees_route.mkt` `pending_norito_json_message` (103, 132):
**this library cannot fill it alone.** The Rust there is a typed decode,
`norito::json::from_slice::<RetailFeeQuoteRequestV1>` in
`niue-core/src/institutional_fee_api.rs` and `backend/src/retail_fee_api.rs:81`, not
`validate_json`, and most of its messages come from the typed decoder: missing and
unknown fields, wrong types. It needs a port of that decoder.

## Evidence

12-23, frozen compiler `K=makoto/target/head-d5d61bd/kamotsu`, one run at a time under
`nice -n 10`, witness store in `target/xdg-cache`.

| Run | Result |
|---|---|
| `$K --package norito_json check` | passed: 1,805 obligations, 88 functions, 84 spec functions, 47 lemmas, 119 examples |
| `$K --package norito_json/message check` | passed: 4,809 obligations, 275 functions, 109 spec functions, 47 lemmas, 301 examples, all with its dependencies (10 examples are its own) |
| `$K --package norito_json/conformance/driver build` | passed: 4,844 obligations with its dependencies |
| `$K --package norito_json test --native` | 119 agree with the interpreter, 0 disagree, 0 not run; every example that states an outcome observed it (`grep differs`: none) |
| `$K --package norito_json/message test --native` | 303 agree (the 301 examples and 2 tests of the locale package), 0 disagree, 0 not run; `differs`: none |
| `sh libraries/norito_json/conformance/compare.sh` with the self-hosted tools | 15,824 texts of at most 1,000 bytes agree in the plain build and with contracts checked, all 15,899 with the copy without contracts; the report equals `expected.txt` |

No `assume` and no `axiom` in any of the three packages. Core of the library:
`sha256:f3a9495dd68c82e2ed2881fdbb001965f7b54cc14c193c09effdf50c46ef4f3a`.

To repeat it, from `makoto/libraries`, with every compiler command started through the
shared limiter while the coordinator's rule stands
(`makoto/target/services-build/slot/run.sh`):

```
export XDG_CACHE_HOME=$PWD/norito_json/target/xdg-cache
run.sh $K --package norito_json check
run.sh $K --package norito_json test --native
run.sh $K --package norito_json/message check
run.sh $K --package norito_json/message test --native
run.sh $K --package norito_json/conformance/driver build
sh norito_json/conformance/compare.sh
```

### Conformance

```
sh libraries/norito_json/conformance/compare.sh
SANITIZE=1 LONGEST=200 sh libraries/norito_json/conformance/compare.sh
```

The [script](conformance/compare.sh) needs the self-hosted tools and a C11 compiler. `BIN`
selects the tools. `SANITIZE=1` adds AddressSanitizer and UndefinedBehaviorSanitizer to every
build. That can take hours. `LONGEST=N` gives the unchanged library only the texts of at most N
bytes, by default 1,000. Eight programs share these texts. `LONGEST=200` ran sanitized here: 15,192 texts with the unchanged
library and all 15,899 with the copy described below.

15,899 texts, built with a fixed seed (`conformance/reference/src/corpus.mkt`): 4,258
accepted, **0 different decisions, 0 different texts**. A text counts as the same only when
all of `format_err_debug` is, byte for byte: Display, Debug, class, byte, line and column. For
root depth 1 `validate` is run as well.

- By group: number 256, string 328, UTF-8 132, key 99, container 63, literal 37, depth
  176, unexpected 288, short 2,899 (every text of up to three bytes over 14
  characters), mutated 11,195, many keys 426 (objects of 22 to 6,000 keys in random
  order with 0 to 3 repeats).
- All 22 classes of error are reached; the rarest are the trailing comma in an object
  (3 texts), in an array (9) and root depth 0 (10).
- 25 wrong references, each with one false rule, are all reported. The weakest is
  "exponent digits never saturate", which one text shows.
- The references for `8ad73c5c` and `db4e1e46` accept the same texts.

The unchanged library runs the 15,824 texts of at most 1,000 bytes, as is and with contracts
checked. Its contracts read a text again at every byte and nest one call for each, so they
can't run on the other 75, which go up to 660,010 bytes. For the whole corpus the script
builds a copy of the library without `requires`, `ensures`, `invariant`, `assert`, ghost
bindings and proof blocks. The copy of `serde_urlencoded` that the driver links lacks the
language module, which needs a package from another repository. The driver doesn't use it.

[`model.mkt`](conformance/reference/src/model.mkt) is an independent reading of the Rust at
`8ad73c5c`, written from the Rust source and not from the Makoto. **It is a
re-implementation and not the Rust itself**: nothing in this library has been run
against Rust, because no Rust is built in this programme. A misreading of the Rust
that is in both the reference and the grammar would not be found.
[`older.mkt`](conformance/reference/src/older.mkt) is a second reading, of the older revision,
by the agent that worked here before 12-23; only its decisions are compared, not its messages.

Both were ported from Python, `norito_ref.py` and `norito_ref_db4e1e46.py` at revision
`924fb0a69`. The texts and the expected lines are the ones that `cases()` of `corpus.py`
(seed 20261223) and `norito_ref.py` gave there, and the script pins the SHA-256 of both.
It also pins the SHA-256 of a verdict on each number with a point or an exponent. Those
verdicts came from CPython's correctly rounded `float()`, and `older.mkt` must give the same.

The escapes in the `Debug` of a key are compared only for characters that Unicode 15
(Python) and Unicode 17 (Rust 1.99.1) treat alike.

## For the owner

- **An odd rule in Rust's float parser, reproduced.** `core::num::dec2flt` stops
  adding exponent digits once the exponent has reached 65,536, so an exponent of
  655,360 or more is read as a smaller one. It matters only for a number with about as
  many digits as that, whose exponent takes them back: such a number is refused as
  infinite although its value is small. The library does the same, because it is to
  accept exactly what the Rust accepts. Of the nine call sites only
  `iroha_client.rs:1351` (1,048,576 bytes) and `native_browser_allocation.rs:244` (no
  bound at the call) admit a text that long.
- **Which error is reported rests on the comparison with a re-implementation**, not on a
  proof and not on a run of the Rust. Only the text of the one 503
  `IROHA_QUERY_FAILED` depends on it. If a Rust build is ever allowed, running
  the texts of `conformance/reference/src/corpus.mkt` through `validate_json` once would
  close this.
- `services/verify-all.toml` has no entry for `norito_json`, `norito_json/message` or
  the conformance run. That file is not edited from here.
