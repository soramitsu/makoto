# data_encoding: notes

A Makoto 0.2 port of the parts of the Rust `data-encoding` crate (2.11.1, as
locked in niue-payments) that the middleware uses: RFC 4648 base32 with and
without padding (`BASE32`, `BASE32_NOPAD`). New plain directory, untracked.

## Status

Toolchain: `K=/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu`
(frozen). Commands run from `/Users/takemiyamakoto/soramitsudev/makoto`.

| Check | Command | Result |
|---|---|---|
| proofs | `$K --package libraries/data_encoding check` | passed: 857 obligations (makoto-linear/4), 25 functions, 38 spec functions, 15 lemmas, 25 examples |
| native | `$K --package libraries/data_encoding test --native` | 25 agree with the interpreter, 0 disagree, exit 0 |
| conformance | `sh libraries/data_encoding/conformance/compare.sh` | plain build and build with contracts checked: 0 failures (counts below) |

## Used surface (ripgrep over niue-payments `*.rs`)

| Item | Uses | Where | Covered by |
|---|---|---|---|
| `BASE32_NOPAD.encode` | 9 | TOTP secret text (`niue-fi-core/backend/src/auth.rs:2421`), tests, otp selfcheck | `base32::encode(_, false, _)` |
| `BASE32_NOPAD.decode` | 3 | TOTP secret decode (`auth.rs:2445`), otp selfcheck and oracle | `base32::decode_len(_, false)`, `base32::decode_nopad` |
| `HEXLOWER.encode` | 94 (+80 imports) | everywhere | `libraries/hex` `encode(_, _, LetterCase::Lower)` |
| `HEXLOWER.decode` | 6 | `native_browser_http.rs` (core, fi-core), provisioning, a test | `libraries/hex` `first_uppercase` refusal, then `decode` |
| `HEXUPPER.encode` | 3 | `registration.rs:2042`, tests | `libraries/hex` `encode(_, _, LetterCase::Upper)` |

`BASE64.encode`/`decode` in `kasumi_idempotency.rs` is the `base64` crate
(`use base64::{engine::general_purpose::STANDARD as BASE64, ...}`), not
data-encoding; see `libraries/base64`.

Hex is deliberately not duplicated here: `libraries/hex` already provides it
and its notes record the `HEXLOWER` accept set (refuse when
`first_uppercase` finds a letter, then `decode`). The two HEXLOWER decode
call sites map every error to one response, so data-encoding's error
positions are not needed for hex.

## Public API (module `base32`)

* `encode_len(n, pad) -> Option<usize>`: exact encoded length
  (`ceil(8 n / 5)` unpadded, `ceil(n / 5) * 8` padded); `None` past usize.
* `encode(input, pad, output) -> bool`: output must be exactly `encode_len`;
  otherwise `false` and the output is unchanged. Uppercase `A-Z2-7`, `=`
  padding when `pad`.
* `decode_len(n, pad) -> Option<usize>`: data-encoding `decode_len`:
  `floor(5 n / 8)` unpadded (None for n mod 8 in {1, 3, 6}), `n / 8 * 5`
  padded (None unless n mod 8 == 0).
* `decode_nopad(input, output) -> Result<usize, DecodeError>`: BASE32_NOPAD.
* `decode_pad(input, output) -> Result<usize, DecodeError>`: BASE32
  (`decode_mut`), returns the decoded length (padding makes it shorter than
  the slice).
* `DecodeError { Length(pos), Symbol(pos), Trailing(pos), Padding(pos),
  OutputLength }`: data-encoding's kinds and positions; `OutputLength` is
  returned where data-encoding panics (output slice of the wrong length).

Accept sets (both exactly data-encoding's): uppercase alphabet only, no
whitespace or line breaks, non-zero unused bits in the last symbol refused
(`Trailing`, the crate's `check_trailing_bits`), padded input decoded block
by block so concatenated padded blocks (`MY======MY======`) are accepted.
Error order and positions: `Length` first (unpadded at `n - 1`, padded at
`n - n % 8`), then the first bad symbol; for padded input, per block in
order, `Padding` at the first `=` of a run that is not 6, 4, 3 or 1 long,
then `Symbol`, then `Trailing` at the block's last symbol.

## What is proved

* `encode`: the output is exactly `enc_len` long and every byte is the
  RFC 4648 symbol (or `=`) of the input bits (`forall j: output[j] == ...`).
* `decode_nopad`: `Ok` exactly when the input is a valid unpadded text
  (`nopad_valid`: length, alphabet, zero trailing bits) and the output length
  is `floor(5 n / 8)`; on `Ok` every output byte equals the decoded bits
  (`unbyte`); on error the output is unchanged.
* `decode_pad`: `Ok` exactly when every 8-byte block has one of the five
  accepted shapes (`pad_valid`) and the output length is `n / 8 * 5`; the
  returned length is at most the slice length; the output is unchanged on
  error.
* Memory safety, arithmetic safety and termination for everything.

## Dropped or weakened contracts

* `decode_pad`: the decoded byte values and the exact returned length are
  not stated (a two-pass decode over blocks of variable length would need
  quantified facts about earlier blocks that the checker does not carry).
  The conformance harness checks every byte and length instead.
* Error positions (`Length(n - 1)` etc.) are not in the contracts of the
  decoders; the examples pin some and the harness checks all of them against
  a transcription of data-encoding.

## Conformance

`conformance/` is a binary package (`data_encoding_vectors`) that reads
`[mode][len][bytes]` records and prints encodings and decode results. The
[reference](conformance/reference/src/main.mkt) compares it with an RFC 4648
encoder and a line-by-line transcription of data-encoding's
`decode_base_mut` / `decode_pad_mut` / `check_pad` / `check_trail` (exact
results, bytes, error kinds and positions). It also compares that decoder with
a transcription of Python 3.12 `b32decode`. Accept and reject agree except for
the counted deliberate differences: Python ignores non-zero trailing bits,
refuses concatenated padded blocks, and would read `=` where the unpadded
alphabet refuses it.

```sh
sh libraries/data_encoding/conformance/compare.sh
```

The script needs the [self-hosted tools](../../toolchain/README.md) and a C11
compiler. `BIN` selects the tools, by default `target/toolchain`. The script
pins the SHA-256 of the records and of the expected lines. Both digests were
computed with Python 3.12.16 from `corpus`, `expected_encode` and
`expected_decode` of `conformance/compare.py` at revision `924fb0a69`.

`SANITIZE=1` adds AddressSanitizer and UndefinedBehaviorSanitizer to every
build. With `SAMPLE=N` as well, only one more build has them. It reads every
Nth record of each kind, the last and the longest ones, which the shared
[sampler](../conformance/sample/src/main.mkt) chooses. `SAMPLE=10` ran here:
14,501 records, 10,936 of them refusals.

Each run (seed 20261218): 20,256 encode records (every length 0..255 plus
random), 124,602 decode records (valid encodings, single and double
mutations, concatenations, every padding shape, every byte in two
positions). Unpadded accepted/refused 38,401/86,201; padded 34,583/90,019.
Deliberate differences: trailing 11,855, concatenated 1,420, nopad-equals
19,895. Failures 0.

## Missing compared with data-encoding

Every other encoding (base64, base32hex, base2/4/8, custom `Specification`),
`ignore`/`wrap`/`translate` options, case-insensitive decoding, and the
`Vec`/`String` convenience methods (callers size buffers with `encode_len`
/ `decode_len`). `decode_mut`'s partial-write behaviour on error (the output
is left unchanged instead).

## Checker limits hit (head-d5d61bd, makoto-linear/4)

* `native proof limit: number of branches`: eight sequential
  `if val(input[c + k]) == 32 { return Err(Symbol(c + k)); }` checks with a
  postcondition `is_ok(result) ==> syms8(input@, c)` stay open (seven also);
  five pass. Fix: a helper `first4` for the first four symbols.
* `unsupported conditional expression`: a quantified loop invariant whose new
  element comes from an inline `if`-expression or from a call inside an
  `&&` chain. Fix: a helper whose `ensures` is the term-identical expression
  (`val(b)` with `result == value(b)`), compared in a nested `if`.
* Index terms are matched syntactically: code `input[c + 0]` does not match a
  spec `s[c]` in an invariant; write `input[c]`.
* A loop that writes `&mut` slice elements under a condition loses
  `output.len()` facts; the writes moved into a helper (`put_block`) with
  early returns and `ensures output@.len() == old(output)@.len()`.
* Forall facts are usable as premises only as a top-level predicate
  (`all_symbols(s)`), instantiated in a lemma by `if pred(s) { assert ...; }`.

## Decisions for the owner

* Hex stays in `libraries/hex` (no second implementation).
* `OutputLength` is an error value where data-encoding panics.
