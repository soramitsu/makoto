# totp (Makoto): notes

Status: **DONE** on 2026-12-19, pending the coordinator's re-run. `check`
passes with nothing open; native tests agree; the conformance records run
through the jsonwebtoken driver (category M). Taken over on 2026-12-19 from a
lane cut off on 2026-12-18.

Run again on 2026-12-23, sources unchanged (logs `target/runs/base1223-*`):
`check` passed, 1913 obligations, 86 functions, 76 spec functions, 165
examples; `test --native` 179 agree, 0 disagree, 0 not run, 0 `differs`. Conformance
through the jsonwebtoken driver: category M, 992 of 992 match.

## Renames and signature changes

- **2026-12-19 12:52 JST, contracts only, no signature changed.** `hotp`,
  `truncate`, `truncate_tag`, `hotp_with`, `counter_block`, `totp`,
  `totp_with`, `window` and `verify_backend` gained postconditions that state
  their exact value (section "Exact values"); no `requires` changed and no
  clause was removed. New public spec functions: `totp_hotp::counter_bytes`,
  `truncated`, `hotp_value`, `truncated_tag`, `hotp_value_with`,
  `totp_time::totp_value`, `backend_hit`. Developed in
  `target/stage/totp` (check and native tests passed there) and copied into
  `src/` in one step; the live package was checked again right after.

## Commands (run from `libraries/totp`)

`K=/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu`

| What | Command | Last result (2026-12-19) |
|---|---|---|
| check | `XDG_CACHE_HOME=$PWD/target/xdg-cache $K --package . check` | 12:53: passed, 1913 obligations, 86 functions, 76 spec functions, 165 examples (whole closure), nothing open |
| native tests | `XDG_CACHE_HOME=$PWD/target/xdg-cache $K --package . test --native` | 12:51 (staged copy, same files): 179 agree with the interpreter, 0 disagree, 0 not run, no `differs` note (89 are this package's examples, the rest hmac/sha1/sha2/subtle) |
| conformance | `cd ../jsonwebtoken && /opt/homebrew/bin/python3.12 conformance/compare.py --kamotsu $K` | category M of the jsonwebtoken corpus, see `../jsonwebtoken/NOTES.md` (one driver serves both packages) |

## Public API (what the services call)

Everything is pure: no clock, no randomness, no allocation. The caller reads
the clock and decodes the base32 secret (`data_encoding`).

| Rust (niue-fi-core/backend/src/auth.rs) | Makoto |
|---|---|
| `verify_totp(..)` after `Utc::now().timestamp()` and the base32 decoding of the secret | `totp_time::verify_backend(key, counter, has_last, last, code) -> Result<u64, u8>` with `counter = max(now, 0) / 30` (`fi_models::fi_auth::totp_counter`) and `code` from `totp_hotp::parse_code(text, 6)`. `Ok(step)` is the step to store as last used; `Err(NO_MATCH)` refuses |
| `otp::parse_code` (exactly six ASCII digits) | `totp_hotp::parse_code(text, 6)`; anything else is `Err(INVALID_CODE)` |
| `totp_code(secret, step)` (HMAC-SHA-1, dynamic truncation, 6 digits) | `totp_hotp::hotp(key, step, 6)`; text form `totp_hotp::format(code, 6, out)` |
| current code at enrolment and in tests | `totp_time::totp(key, now, 6)` |
| RFC 6238 with SHA-256 / SHA-512 (no service uses them) | `totp_hotp::hotp_with(alg, ..)`, `totp_time::totp_with(alg, ..)` with `SHA1`, `SHA256`, `SHA512` |
| generic RFC 6238 §5.2 look-around (no service uses it) | `totp_time::window(key, counter, before, after, code, digits)` |

No service placeholder is named after this package. The call sites are the
fi_auth TOTP keyring and `fi_models::fi_auth`, whose notes say the MAC
comparisons wait for this library and hmac/sha1.

## Exact values (since 2026-12-19 12:52)

Callers can state and prove exact contracts on top of these; the RFC 4226
appendix D and RFC 6238 appendix B vectors stay examples through the public
calls.

| Spec function | Value |
|---|---|
| `totp_hotp::counter_bytes(counter) -> [u8; 8]` | the RFC 4226 counter block C, big-endian |
| `totp_hotp::truncated(mac: [u8; 20], digits) -> int` | RFC 4226 §5.3 dynamic truncation modulo `pow10(digits)` |
| `totp_hotp::hotp_value(key: Seq<u8>, counter: u64, digits) -> int` | `truncated(hmac_sha1::keyed_mac(key, hmac_sha1::block_digest(key), counter_bytes(counter)@), digits)` |
| `totp_hotp::truncated_tag(mac: Seq<u8>, digits)`, `hotp_value_with(alg, key, counter, digits)` | the same for RFC 6238's HMAC-SHA-256 (`hmac::keyed_mac`) and HMAC-SHA-512 (`hmac_sha512::keyed_mac`); `SHA1` is `hotp_value` |
| `totp_time::totp_value(key, now, digits)` | `hotp_value(key, (now / 30) as u64, digits)` (T0 = 0, X = 30) |
| `totp_time::backend_hit(key, counter, i, has_last, last, code)` | candidate `i` of `verify_backend` is eligible and `hotp_value(key, counter + i - 1, 6) == code` |

| Call | New postcondition |
|---|---|
| `hotp(key, counter, digits)` | `result as int == hotp_value(key@, counter, digits as int)` |
| `truncate(mac, digits)` | `result as int == truncated(mac, digits as int)` |
| `counter_block(counter)` | `result == counter_bytes(counter)` |
| `truncate_tag`, `hotp_with` | `== truncated_tag(mac@, ..)`, `== hotp_value_with(alg, key@, counter, ..)` (and `alg == SHA1 ==> == hotp_value(..)`) |
| `totp(key, now, digits)` | `result as int == totp_value(key@, now, digits as int)` |
| `totp_with(alg, key, now, digits)` | `result as int == hotp_value_with(alg, key@, (now / 30) as u64, digits as int)` |
| `window(..)` | `Ok(s) ==> hotp_value(key@, s, digits) == code` (and `s` within the window, as before) |
| `verify_backend(key, counter, has_last, last, code)` | `Ok(s) ==> hotp_value(key@, s, 6) == code`; `Ok(s)` with `s >= counter` means candidate 0 missed, with `s >= counter + 1` candidate 1 missed (`!backend_hit`); `Err(NO_MATCH) ==>` none of the three is a `backend_hit`. With the old clauses (`s` in `counter - 1 ..= counter + 1`, `s > last` after a success) this is the whole rule: `Ok(s)` is exactly the first eligible step whose code matches |

The prover took the direct statements: no proof was moved to a function
taking the MAC. Two forms it refused on the way, kept here for the record:
the dereference `truncated(*mac, ..)` (E0100 "not supported in 0.1: the
dereference operator"; `truncated(mac, ..)` works), and `unwrap_spec(result)`
inside the antecedent of `verify_backend`'s first-match clauses (open,
"no bounded linear refutation"); the same clauses as disjunctions
(`is_ok(result) ==> unwrap_spec(result) < counter || !backend_hit(..)`) prove.

## For fi_auth and fi_models

What replaces their own HOTP, window and code comparison (both packages
already call the first three):

| Their code | Call | Notes |
|---|---|---|
| `fi_models::fi_otp::totp_code(secret, counter)` (auth.rs `totp_code`) | `totp_hotp::hotp(secret, counter, 6)` | needs `secret.len() <= totp_hotp::MAX_KEY` (1 MiB). Exact value `totp_hotp::hotp_value(secret@, counter, 6)`: `totp_of(secret, counter)` can be restored as that spec function, and `totp_code`'s `ensures result as int == totp_of(secret@, counter)` follows from `hotp`'s contract by substitution |
| the six-digit check and `parse::<u32>()` (`otp::parse_code`) | `totp_hotp::parse_code(text, 6)` | `Ok(v)` only for exactly 6 ASCII digits, `v < 10^6`; anything else `Err(INVALID_CODE)` |
| `otp::truncate(mac)` after their own HMAC-SHA-1 | `totp_hotp::truncate(&mac, 6)` | same formula: `otp::truncated(mac@) == totp_hotp::truncated(mac, 6)` for a 20-byte `mac`. Better: drop the HMAC too and call `hotp` |
| `otp::candidate_allowed` | `totp_time::candidate_allowed` | same contract |
| `fi_models::fi_otp::totp_codes` + `otp::totp_window(counter, has_last, last, codes, submitted)` (auth.rs `verify_totp` after the clock and base32) | `totp_time::verify_backend(key, counter, has_last, last, code)` with `counter = max(now, 0) / 30` (`fi_models::fi_auth::totp_counter`) and `code` from `parse_code(text, 6)` | computes the three codes itself, only for eligible candidates. `Ok(step)`: store `step` as the new last-used counter (`totp_last_used_step`); `Err(NO_MATCH)`: refuse. **The last-used counter**: when `has_last`, every candidate step `<= last` is skipped before any HMAC (a replay of the stored step or an earlier one never matches), a step below 0 is skipped, and `Ok(step)` always has `step > last`. The function only reads `last`; writing the returned step back (the Rust's compare-and-swap on `totp_last_used_step`) stays with the caller. `otp::hit(counter, i, has_last, last, codes[i], submitted)` with `codes[i] = hotp_value(key, counter - 1 + i, 6)` is `totp_time::backend_hit(key, counter, i, has_last, last, submitted)` |
| comparing two codes | `totp_hotp::code_equal(a, b)` | `result == (a == b)`, no branch on the values |
| comparing byte strings (stored code MAC text and the like) | `totp_hotp::text_equal(a, b)` | `subtle::equal`: time depends on the lengths only; contract `result ==> a.len() == b.len()` (the full equality is shown by examples, not stated) |

The keyed MAC of stored e-mail codes (`otp_code_matches`, HMAC-SHA-256 under
the OTP subkey) is not HOTP and stays fi_models' own.

## The window rule the services use (backend `verify_totp`)

`counter = max(now, 0) / 30`. For `i` = 0, 1, 2 the step `counter + i - 1`
is tried. It is skipped when it would be negative (`counter + i == 0`) and,
after an earlier success at `last`, when `step <= last` (replay). The first
match wins and is returned.

- `candidate_allowed` states the skip rule exactly (`<==>`).
- `verify_backend`'s contract: an `Ok` step lies in `counter - 1 ..= counter +
  1`, is later than `last` when `has_last`, and has the code `code`; the
  candidates before it missed; an error is `NO_MATCH` and means all three
  missed (since 12:52; before, the first-match part was shown only by the
  examples and the 400 conformance records against the Python model of
  `verify_totp`, `backend_expected` in `compare.py`, which still run).
- The gateway's own OTP window (fixed, not sliding; FINISH-PROMPT.md) is a
  different rule and not this function.

## Constant time

- `code_equal` compares two `u32` codes with no branch or early exit on their
  values: two 64-bit subtractions and divisions by 2^32 (shifts), one final
  comparison. Its contract is `result == (a == b)`.
- `text_equal` is `subtle::equal`: the time depends on the lengths only.
- `window` and `verify_backend` compare every candidate with `code_equal`,
  where the Rust uses `==`; the results are the same. Like the Rust, they
  return at the first match, so how many HMACs run depends on which step
  matched.
- These are source-level properties. No machine-code check was run on this
  package (p256's `conformance/ct/check.sh` checks p256's secret entry points only).

## Proofs

- `hotp`, `hotp_with`, `totp`, `totp_with`: exactly RFC 4226 / RFC 6238
  over the hmac library (section "Exact values"), result below 10^digits. The RFC 4226 appendix D vectors (counters 0 to 9) and the
  RFC 6238 appendix B vectors at T = 59 for SHA-1, SHA-256 and SHA-512 are
  examples the checker evaluates; every RFC 6238 time is in the corpus.
- `truncate`: exactly RFC 4226 §5.3 (offset from the low four bits of byte
  19, sign bit masked, modulo 10^digits). `truncate_tag` does the same for
  the 32- and 64-byte tags.
- `format`: `digits` ASCII digits; `out` unchanged on refusal.
- `parse_code`: `Ok` only for exactly `digits` ASCII digits, with a value
  below 10^digits; every error is `INVALID_CODE`.
- `window`: an `Ok` step lies in `counter - before ..= counter + after`
  and its code is `code`.
- `verify_backend`: `Ok(s)` is exactly the first eligible candidate whose
  code is `code`; `Err(NO_MATCH)` exactly when there is none.
- Keys are limited to `MAX_KEY` (1 MiB) by precondition (the services'
  secrets are 20 bytes).
- Every public function has at least one positive and one negative example.
- No contract was dropped or weakened during the takeover.

## Differences from the Rust

- Codes are compared with `code_equal` instead of `==`: same result,
  constant time.
- Nothing else: the window, the replay rule, the digit count and the
  truncation are the backend's.

## Takeover log

- Inherited: `totp_hotp` (HOTP with HMAC-SHA-1, truncation, formatting,
  constant-time comparison) and `totp_time` (RFC 6238 step, `totp`, a generic
  look-around `window`). The coordinator's baseline: `check` passes, 1627
  obligations, nothing open (inherited log `target/c2.log`).
- Added on 2026-12-19: SHA-256 and SHA-512 (`hotp_with`, `truncate_tag`,
  `totp_with`), the backend's window (`candidate_allowed`,
  `verify_backend`), `parse_code`, the constants `SHA1`, `SHA256`, `SHA512`,
  `INVALID_CODE`, `NO_MATCH`, the conformance records (in the jsonwebtoken
  driver), these notes.
- First `check` after the additions: two negative examples were not
  refutable by their contracts (rewritten). Second `check`: passed, 1831
  obligations.
- Nothing odd in the inherited files: no network, no installs, no writes
  outside the package.
- 2026-12-19 12:40-12:53, at fi_models' request through the coordinator:
  exact-value contracts (section "Exact values"), developed in
  `target/stage/totp` per AGENTS.md "A library that others link must check
  at every moment". Staged check runs `target/stage/totp/target/runs/s1.log`
  to `s5.log` (s5 passed, 1913 obligations), native `n1.log` (179 agree, 0
  `differs`); landed 12:52:36 (previous sources in `target/pre-exact/`); live
  check `target/runs/live-check-exact.log` passed, 1913 obligations.
