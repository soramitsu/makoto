# jsonwebtoken (Makoto): notes

Status (2026-12-23): everything in `src/` is **DONE**. "Decode's Ok by
construction" (B2, the type-neutral version) **landed on 2026-12-23 at
19:26:45**: the coordinator ran this lane's `target/land_b2.sh` (6 files
replaced, 3 added; the live files are byte-identical to
`target/stage-n/jsonwebtoken`; the previous six are in
`target/backup/pre-b2/`). No compiler was reading the library at that moment.
The coordinator runs the in-place set (check, `test --native`, driver build,
conformance, bypass, `ct_check.py`) with their own witness store; logs:
`makoto/target/services-build/coord/logs/jwt-*.log`. **Until they say it has
ended, do not touch `conformance/target` and start no run in place.** The
last row of the table below has what was done by 19:57; the rest belongs there.

Copies under `target/`: `stage/` is the B2 of 12-19 (three more nominal
types in every consumer; never landed), `stage-n/` the one that landed,
`stage-sj/` the 12-19 one beside the new serde_json. All three are stale now.

Runs of 12-23 (frozen compiler; logs in `target/runs/`; the machine's load
average is 150 to 950, so times say nothing). "Staged serde_json" is
`serde_json/target/work/serde_json`; it landed at 09:42 and the live copy is
byte-identical (`diff -r`), so those results hold for the landed one. p256's
contract landed at 08:35: `base1223-check`, `base1223-test`, `b2-sj-*`,
`n1-check` and `n1-test` used the p256 before it, everything else the new
one.

| Sources | check | test --native | conformance |
|---|---|---|---|
| `src/` before B2, live siblings | `base1223-check`: passed, 10,020 obligations, 560 functions, 120 spec functions, 18 lemmas, 548 examples | `base1223-test`: 571 agree, 0 disagree, 0 not run, 0 `differs` | `base1223-conf`: PASS, 8073 records (4709 through `decode`), every category matches (M, totp, 992 of 992; N 784 of 784); OpenSSL cross-check 1635 agree, 0 disagree, 19 skipped |
| 12-19 B2, staged serde_json | `b2-sj-check`: passed, 12,625 obligations, 714 functions, 137 spec functions, 700 examples | `b2-sj-test`: 723 agree, 0 disagree, 0 not run, 0 `differs` | not run |
| type-neutral B2, staged serde_json | `n1-check`: passed, 12,630 obligations, 714 functions, 138 spec functions, 18 lemmas, 703 examples | `n1-test`: 726 agree, 0 disagree, 0 not run, 0 `differs` | `n1-bypass`: all 17 refusal cases refused as expected, the control and `service_contract` pass, call sites and `decode`'s order as listed. `n1-drv` (driver build): passed, 13,460 obligations; `n1-conf`: PASS, 8073 records, every category matches (M 992 of 992, N 784 of 784); OpenSSL 1637 agree, 0 disagree, 18 skipped (the EC keys are new on every run: a hybrid `06` encoding is a valid key only for an even y, so the one known difference shows in some runs only); `n1-ct`: PASS on the driver built from B2, the tool's self-test passes |
| type-neutral B2, landed serde_json and p256 | `n2-check` (19:04, after the comment reflow): passed, 12,637 obligations, 714 functions, 139 spec functions, 18 lemmas, 703 examples | (`n1-test`) | (`n1-*`) |
| `src/` since 19:26:45 (B2 landed), coordinator's run in place (as read at 19:57) | `jwt-check.log`: passed, 12,637 obligations, 12,142 of them searched afresh in the coordinator's own store, 714 functions, 139 spec functions, 18 lemmas, 703 examples | `jwt-test.log`: 726 agree, 0 disagree, 0 not run, 0 `differs` | `jwt-driver-build.log`: passed, 13,460 obligations, the driver has the same sha256 (`fbc97ecc..`) as the one `n1-conf` ran on; `jwt-compare.log` running since 19:51; bypass and `ct_check.py` not started |

Consumer probes of the type-neutral B2 ran with
`target/consumers/probe2.py` (fi_auth and og_service: `pA.out`, `pB.out`
there; the others: `target/runs/probe-*.log`).

Every compiler run goes through the shared limiter
`makoto/target/services-build/slot/run.sh`, one at a time per lane (AGENTS.md).
`target/serial-land.sh` runs the lines of `target/jobs-land.txt` in order that
way (progress `target/serial-land.out`, logs `target/runs/land-*.log`): the
whole in-place set, should this lane have to run it. The Mac restarted at
11:18; the run it killed (`probe-kv_service.died-1118.log`) was repeated.

Left to do after the coordinator's run has ended: fill in the last row above;
remove `target/stage`, `target/stage-sj`, `target/stage-n` and
`target/consumers/staged/*/store`. The copies of the 12-19 probes were removed
on 12-23; their logs and records are in `target/consumers/old-logs/`, those of
12-23 in `target/consumers/runs2/`.

After `n1-test` one doc comment of the staged `jwt_claims.spec.mkt` was
reflowed (no code); `n2-check` is the check of the staged copy as it is now.

**serde_json's landing moves type 128 in fi_core.** The staged serde_json
has five more nominal types than the live one (11 against 6), all numbered
before `jwt_*`. In fi_core today (`emit-core`, 08:26) type 128 is `enum
pem::Error`; five later it is today's type 123, `struct oneshot::Got`, so
C0712. fi_core's `fic_layout` has only 18 padding enums, tuned to today's
count. 129 there end the problem for good, since the module starts at type
34. The other consumers have 129 padding enums. Told the coordinator at
08:28; `emit-core` with the staged serde_json confirmed it at 08:41 (type 128
= `struct oneshot::Got`). By 09:12 the fi_core lane had 129 enums in
`fic_layout`. This is independent of B2.

**B2 is type-neutral, measured on fi_core** (`emit-core`, type counts): live
jsonwebtoken + staged serde_json 256; type-neutral B2 + staged serde_json 367
with fi_core's 111 new padding enums, so 256 without them.

Consumer probes, type-neutral B2 + staged serde_json, `check`:

| Consumer | Result |
|---|---|
| services/fi_auth | passed, 35,890 obligations |
| services/operator_gateway/service | passed, 34,614 obligations |
| services/fi_core/service | passed, 30,091 obligations (landed serde_json) |
| services/core | passed, 53,901 obligations (landed serde_json) |
| services/kyc_vault/service | passed, 35,234 obligations (landed serde_json) |
| services/operator_gateway/server | passed, 37,246 obligations (landed serde_json) |

These six are every manifest that names `jsonwebtoken`. Not run with B2: any
native test or build of a consumer, and the packages that reach it through one
of these six (services/fi_core, whose `emit-core` alone was run,
kyc_vault/server, and the conformance drivers).

Reference: jsonwebtoken **10.4.0**, features `use_pem` and `aws_lc_rs`
(every service `Cargo.lock` locks 10.4.0 with aws-lc-rs 1.18.2 or 1.19.0 and
aws-lc-sys 0.46.0; the `Cargo.toml` files ask for "10.3"). Source read under
`~/.cargo/registry/src/*/jsonwebtoken-10.4.0` and the aws-lc-rs/aws-lc-sys
sources next to it.

## Renames and signature changes

**Landed 2026-12-23 19:26:45: "Decode's Ok by construction" (B2).** The table
was compared by script with the public items of the sources before and after:
five functions moved, the rest is new, no other signature changed; `Decoded`
gained one private field.

| Before | Since 2026-12-23 19:26:45 |
|---|---|
| `jwt_verify::ed_key_canonical(key)` | `jwt_sig::ed_key_canonical(key)` (moved; signature, contract and examples unchanged) |
| `jwt_verify::verify_eddsa(key, message, signature)` | `jwt_sig::verify_eddsa(..)` (moved, unchanged) |
| `jwt_verify::verify_es256(key, message, signature)` | `jwt_sig::verify_es256(..)` (moved, unchanged) |
| `jwt_verify::verify_rs256(n, e, message, signature)` | `jwt_sig::verify_rs256(..)` (moved, unchanged) |
| `jwt_verify::verify_signature(alg, family, key, exponent, message, signature)` | `jwt_sig::verify_signature(..)` (moved, unchanged) |
| `struct jwt_verify::Decoded`, 15 public fields | the same 15 public fields and a private `sealed: bool`. Reading fields and passing the value are unchanged. A `Decoded { .. }` literal outside `jwt_verify` no longer compiles (E0506, or E0333 with `sealed`) |
| none | new module `jwt_sig`: `struct Verified` (private fields), `verified(alg, family, key, exponent, message, signature) -> Verified`, `refused(code) -> Verified`, `code_of(s) -> u8`, `alg_of(s) -> u8`; spec `verified_code`, `verified_alg`, `verified_family`, `verified_message_len` |
| none | in `jwt_claims`: `struct Passed` (private fields), `passed(data, v, iss, aud, sub, now) -> Passed`, `refused(code) -> Passed`, `code_of(p) -> u8`, `len_of(p) -> usize`, `view_of(p) -> ClaimsView`; spec `passed_code`, `passed_len`, `passed_exp_state`, `passed_exp`, `passed_nbf_state`, `passed_nbf`, `passed_sub_state`, `passed_iss_state`, `passed_aud_state`, `passed_spans`, `passed_required`, `passed_exp_ok`, `passed_nbf_ok`, `passed_aud_ok` |

Unchanged: `jwt_verify::decode`, `decode_header`, `segment`, `position`,
`first_other_family`, `HeaderOnly`, `spans_ok`, `states_ok`, `times_ok`, and
every public item of the other modules.

No consumer has to change: over every `.mkt` file under
`niue-makoto/services` (12-23 at 19:30, `target/` folders left out), none
calls a moved function or writes a `jwt_verify::Decoded` literal, and no
library but this one names jsonwebtoken.
`check` passed on copies of all six packages whose manifest names it. The
nominal type count of a consumer does not change (measured on fi_core), so no
type outside the `jwt_*` modules changes its number.

(The table and the paragraphs above are the text for AGENTS.md.)

Differences from the 12-19 staged copy (`target/stage/`), all to add no
nominal type: `Passed` holds the 15 fields of `ClaimsView` itself, so
`PassedFields` and `fields(p)` are gone and `len_of` and `view_of` replace
them; `check_payload` matches on the result of `segment` directly, so the
private `SegmentStep` is gone; `jwt_header`'s private `Text`, which had the
fields of `Member`, is merged into `Member`. The count: +`Verified` +`Passed`
-`PayloadStep` -`Text` = 0.

Files: `Kamotsu.toml`, `src/jwt_sig.{mkt,spec.mkt}` (new),
`src/jwt_claims.{mkt,spec.mkt}`, `src/jwt_verify.{mkt,spec.mkt}`,
`src/jwt_header.mkt`, `conformance/bypass.py` (new). To undo: remove the
three new files and copy the other six back from `target/backup/pre-b2/`.

**Landed 2026-12-19 about 12:15, contracts only, no signature changed**
(section "Writers leave `out` unchanged on refusal"): `jwt_header::put_string`,
`write_new`, `jwt_encode::signing_input`, `encode_eddsa`, `encode_es256`
gained clauses; none lost one. New public spec functions
`jwt_header::esc_size`, `esc_rest`.

## Commands (run from `libraries/jsonwebtoken`)

`K=/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu`

(Results of 12-19, before B2 landed; those of 12-23 are in the status table
at the top. "The staged copy" is `target/stage/`.)

| What | Command | Last result on `src/` (2026-12-19) | Last result on the staged copy |
|---|---|---|---|
| check | `XDG_CACHE_HOME=$PWD/target/xdg-cache $K --package . check` | 12:37: passed, 10020 obligations, 560 functions, 120 spec functions, 18 lemmas, 548 examples (whole closure), nothing open | 13:25: passed, 10117 obligations, 569 functions, 137 spec functions, 18 lemmas, 570 examples, nothing open |
| native tests | `XDG_CACHE_HOME=$PWD/target/xdg-cache $K --package . test --native` | 13:31: 571 agree with the interpreter, 0 disagree, 0 not run; `grep -c differs` on the log: 0 | 13:29: 593 agree, 0 disagree, 0 not run; `differs`: 0 |
| conformance | `/opt/homebrew/bin/python3.12 conformance/compare.py --kamotsu $K` | 13:32-13:40: PASS, 8073 records (4709 through `decode`), every category matches (N 784 of 784); OpenSSL cross-check 1631 agree, 0 disagree, 18 skipped, 1 known difference; 620 OpenSSL signatures; 449 s on the loaded machine | 13:50-14:00: PASS, 8073 records (4709 through `decode`), every category matches (N 784 of 784); OpenSSL 1628 agree, 0 disagree, 18 skipped, 1 known difference; 578 s |
| bypass tests | `/opt/homebrew/bin/python3.12 -B conformance/bypass.py --kamotsu $K` (`--cache DIR` for another witness store, `--only a,b` for some cases) | (the file landed with B2 on 12-23) | 14:36-14:38 (private copy of the store): all 17 refusal cases refused as expected (16 with exactly one error; `service_contract_pub` with O0913, then O0914 and K0208), the control and `service_contract` pass, the call sites are as listed, `decode`'s order and arguments as expected; 122 s |
| constant time (ES256 signing) | `PYTHONDONTWRITEBYTECODE=1 XDG_CACHE_HOME=$PWD/conformance/target/xdg-cache /opt/homebrew/bin/python3.12 -B ../p256/conformance/ct_check.py --root $PWD/conformance --work $PWD/target/ct-driver` | 13:43-13:46 (after p256 changed `ct_check.py` at 12:50): RESULT: PASS (the r = 0 / s = 0 findings are gone) | 14:17-14:19 (store copied to `target/consumers/ct/xdg-cache`, work `target/consumers/ct/ct-driver-stage`): RESULT: PASS; the report equals the 13:43 report on `src/` line for line once function numbers and addresses are blanked (same 16 functions, instruction, branch and indexed-access counts, frames, declassifications) |

Run each from the package directory (`libraries/jsonwebtoken` for `src/`,
`libraries/jsonwebtoken/target/stage/jsonwebtoken` for the staged copy; the
staged copy finds its dependencies through links in `target/stage/`).

The corpus is regenerated on every run with fresh keys and random mutations,
so the record count is fixed but the number of OpenSSL cross-checks varies
(1241 and 1227 in the two full runs).

`compare.py` builds the driver (`conformance/`, package `jwt_vectors`, which
also links `totp`) with `kamotsu build` and its own cache, so it re-proves
the whole closure from that cache; it needs no network. Test keys are made
locally with `/opt/homebrew/bin/openssl` (4.1.1) under
`conformance/target/corpus`. `--generate-only` builds the corpus and the
OpenSSL cross-check without the driver.

## Public API that replaces the service placeholders

The library never allocates; every function writes into caller buffers. A
decoded header goes to `header_buf` and the claims JSON to `payload_buf`; the
caller deserializes its own claims type from `payload_buf[0..payload_len]`.
Expected `iss`/`aud` sets are raw UTF-8 names separated by NUL bytes.

| Placeholder | Rust | Makoto |
|---|---|---|
| core `pending_jwt` | `DecodingKey::from_ed_pem`; `decode::<JwtClaims>` under `Validation::new(EdDSA)`, leeway 0, `validate_nbf`, issuer and audience, required {sub, iss, aud, nbf, exp} (+ `dataspace_id`, `roles`, `authz_revision`, `iat`, which the crate ignores) | `jwt_key::ed_public_pem(pem, &mut key)`; `jwt_verify::decode(token, hb, pb, FAMILY_ED, &key, &[], &[EDDSA], v, iss, aud, &[], now)` with `v = jwt_claims::new_validation()` and `leeway: 0, validate_nbf: true, has_iss, has_aud, require_sub/iss/aud/nbf/exp: true`; then the caller's `deny_unknown_fields` parse of `pb[0..payload_len]` |
| operator_gateway `pending_jsonwebtoken_load_key_pair` (today `server/src/main.mkt` `pending_jsonwebtoken_load_keys`) | `EncodingKey::from_ed_pem` (PKCS#8) and `DecodingKey::from_ed_pem` (SPKI), then the encode/decode probe | `jwt_key::ed_private_pem(pem, &mut seed)` and `jwt_key::ed_public_pem(pem, &mut key)`; probe = `jwt_encode::encode_eddsa` then `jwt_verify::decode` as below |
| operator_gateway `pending_jsonwebtoken_sign_session` | `encode(&Header::new(EdDSA), &claims, key)` | `jwt_encode::encode_eddsa(&[], false, claims_json, &seed, out)` (claims JSON from `gw_codec::append_claims`, which must equal `serde_json::to_vec`) |
| operator_gateway `pending_jsonwebtoken_decode_claims` | `decode::<OperatorClaims>` under `Validation::new(EdDSA)`, leeway 0, `validate_nbf`, issuer and audience | `jwt_verify::decode(.., FAMILY_ED, &key, &[], &[EDDSA], v, ..)` as for core |
| fi_core `pending_jsonwebtoken` (user, workload and OAuth tokens) | `decode` with EdDSA keys (sessions, workload tokens), RS256/ES256 keys from Google/Apple JWKS; `encode` for sessions; `EncodingKey::from_ec_pem` + `encode(ES256)` for the Apple client secret | `jwt_verify::decode`; `jwt_verify::decode_header` (kid), `jwt_jwk::jwks_check`, `jwk_with_kid`, `member_is` (kty), `member_base64` (n, e), `ec_point` (x, y → SEC1) for the JWKS keys; `jwt_encode::encode_eddsa`; `jwt_key::ec_private_pem` + `jwt_encode::encode_es256(b"<kid>", true, ..)`; device-proof `jkt` (device_proof.rs `validate_device_proof_jwk`, RFC 7638 over crv/kty/x/y): `jwt_jwk::ec_thumbprint` |
| fi_auth `pending_token_library` / `pending_token_library_verify` | `decode_jwt_claims` (2988), `verify_google_id_token` (3177), `verify_apple_id_token` (3225) | as fi_core's OAuth path: `decode_header` → `jwks_check` → `jwk_with_kid` → `member_base64`/`ec_point` → `decode(.., FAMILY_RSA, n, e, &[RS256], ..)` or `decode(.., FAMILY_EC, point, &[], &[ES256], ..)`; Google: `has_iss` with both issuers, `has_aud` with the client ids |
| fi_bank `pending_token(purpose)` | `b"session"`: fi_auth's authenticator (auth.rs 2988-3033 and the registry); `b"retail-limit-policy"`: `issue_core_request` (workload_auth.rs 387-415) | section "For services: the calls that replace the placeholders" |

Placeholder names: the three operator-gateway names of the brief are in the
gateway's inherited `target/main.inherited.mkt`; its current
`server/src/main.mkt` has only `pending_jsonwebtoken_load_keys`, and the
session encode/decode logic moved to `gw_session`/`gw_codec`. The other four
names are in the tree as listed (fi_auth has `pending_token_library_verify`
in `fia_tokens`; fi_bank `pending_token` in `fib_pending`).

`DecodingKey::from_ed_der` / `EncodingKey::from_ed_der` appear only in the
operator gateway's tests (main.rs 728-739): the raw 32 key bytes go straight
to `decode` as `key`; signing takes the seed, so a PKCS#8 DER key needs its
seed taken out by the caller (no DER loader is provided).

Other public pieces: `jwt_claims::check_claims` (the claim checks alone, on
an already verified payload), `jwt_claims::claims_view` + `validate` (the
same in two steps), `jwt_alg::from_name`/`name`/`family`, `jwt_jwk::crate_jwk_ok`
(the crate's `Jwk` acceptance), `jwt_header::write_new`.

### `decode`

```
pub fn decode(token, header_buf: &mut [u8], payload_buf: &mut [u8], family: u8,
              key: &[u8], exponent: &[u8], allowed: &[u8], v: Validation,
              iss: &[u8], aud: &[u8], sub: &[u8], now: u64) -> Result<Decoded, u8>
```

`family` and `key`/`exponent` are the `DecodingKey` (Ed: 32 key bytes; EC:
SEC1 point; RSA: modulus and exponent); `allowed` is `validation.algorithms`
as `jwt_alg` codes. The error is the crate's `ErrorKind` as a `jwt_alg` code
(table in `jwt_alg.spec.mkt`), plus `BUFFER` (a caller buffer too small),
`UNSUPPORTED` (an algorithm other than EdDSA, ES256, RS256 that passed the
allow-list and key-family checks) and `INVALID_KEY`.

Proved on `Ok(d)`: `allowed[d.allowed_index] == d.alg`; `d.alg` is in the
key's family and so is every allowed algorithm; `d.alg` is EdDSA, ES256 or
RS256; the allow-list is not empty; `d.header_len <= header_buf.len()`,
`d.payload_len <= payload_buf.len()`; `spans_ok(d)` (typ and kid spans inside
the header JSON); `states_ok(d, v)` (required claims `PARSED`, validated
`exp`/`nbf` not `FAILED`, a `PARSED` `aud` under `validate_aud` had an
expected audience); `times_ok(d, v, now)` (the exp/nbf windows with the
crate's wrapping clock sums); both buffers keep their length.

Not stated by any contract: that `Ok` means the
signature verified, and that the `iss`, `aud` (membership) and `sub` checks
passed. `check_signature` states the algorithm, family and message length of
an accepted signature, and the verifiers state lengths, the canonical Ed key, the family and the algorithm, not the
cryptographic verdict (which comes from ed25519_dalek, p256 and rsa);
`validate`'s contract gives the outcome lists for the comparisons (section
"Required claims and expected values") but not membership itself.

Both hold by construction since B2 landed (12-23), next section.

## Decode's Ok by construction (landed 2026-12-23 19:26:45)

- `jwt_sig::Verified` and `jwt_claims::Passed` are decision records with
  private fields, so no other module can build one, change a field or read
  one directly (E0333). `Verified` is built only in `jwt_sig::verified`
  (code `OK` only when `verify_signature` returned true; the record carries
  the algorithm, family and message length) and `jwt_sig::refused` (code
  never `OK`, by its contract). `Passed` is built only in `jwt_claims::accept`
  (code `OK` only when `validate` returned `OK`; the record carries the
  claims length and the accepted states and values), called only by
  `jwt_claims::passed` after parsing and viewing, and `jwt_claims::refused`
  (never `OK`). `code_of`, `len_of` and `view_of` read a `Passed`; `view_of`
  returns an ordinary `ClaimsView`, which anyone may build and which proves
  nothing by itself.
- `Decoded` has a private field `sealed`, so it is built only in
  `jwt_verify`, and there only in `assemble`, which takes a `Verified` and a
  `Passed` by value and requires both codes `OK` and its scalars equal to
  the witnesses' fields. `assemble` is called only by `decoded_result`,
  which takes the same two witnesses and reads the algorithm and the claim
  fields out of them; `decoded_result` is called only by `decode`, after
  `check_signature` (which calls `jwt_sig::verified` on
  `token[0..payload_end]` and the decoded signature segment) and
  `check_payload` (which calls `jwt_claims::passed` on the decoded payload)
  returned code `OK`. So no path returns `Ok(Decoded)` without the
  signature having verified and `validate` (required claims, times, `sub`,
  `iss`, `aud`) having accepted the claims, and the checker checks the
  preconditions that say so.
- `conformance/bypass.py` tests it: 17 compile-fail packages
  (`target/bypass/<case>`) try to build a `Verified`, a `Passed`, a
  `Decoded` with and without `sealed`, change a witness's code, read a
  private field, and call `decoded_result`, `assemble`, `jwt_claims::accept`
  and `check_signature` from outside; then what a hostile consumer would
  try next: its own decode look-alike that calls `jwt_sig::verified`, skips
  the claims and hands on a struct named `Decoded` with the same fields, as
  a return value and as an argument (E0500: a different type); a `Verified`
  from one token with a `Passed` from another (E0332: only `jwt_verify`'s
  private functions take both, nothing in the witnesses compares the
  tokens); struct patterns reading `sealed` or a witness's `code` (E0333);
  and a public service function taking a `Decoded` (O0913, the example
  policy). Each must fail with that error and, but for the last, nothing
  else. A control package using the public API honestly
  must pass `check`. Then it enumerates the struct literals of the three
  records and the callers of `assemble`, `decoded_result`,
  `jwt_sig::verified`, `jwt_claims::passed`, `accept`, `check_signature`,
  `check_payload` in the package and requires exactly the list above, and
  that `decode` refuses on each code before calling `decoded_result`.
  Runtime bypasses (unsigned and `none` tokens, algorithm confusion, a
  signature from another key, a changed payload, a stripped signature, a
  valid signature with failing claims) are corpus categories B, C, D, F
  and G and are unchanged.
- What it does not cover: a caller can still change the public fields of
  its own `Decoded` copy; the witnesses tie the record to the signature
  check and the claim decision, not to the token bytes (that `decode` passes
  the same token to both steps is visible in its eleven lines, not
  checked).

## For services: the calls that replace the placeholders (2026-12-23)

Rust lines are niue-payments HEAD of 12-23 under `niue-fi-core/backend/src/`
unless a path is given. `auth.rs`, `workload_auth.rs` and `apple_signin.rs`
there, the gateway and the vault have not changed since `d3111b8`; the
changes to the two `main.rs` files touch no token code. Every call below
exists in `src/`; none of them changed when B2 landed.
The two signing calls are compiled in `target/stage-n/snippets`: `check`
passes; its one successful-signature example is over the interpreter's limit
of 10,000,000 steps, so the token bytes rest on the conformance corpus.
Service lanes wire them; this lane edits no service.

Rules for all of them:

- The library allocates nothing. `header_buf` and `payload_buf` must hold the
  decoded segments (3/4 of the segment's length); a short buffer is `BUFFER`,
  a refusal. After `Ok(d)` the claims JSON is `payload_buf[0..d.payload_len]`.
- `iss` and `aud` take the expected values as raw UTF-8, NUL-separated when
  there are several. `has_iss` / `has_aud` mean "a value is expected",
  `require_*` mean "must be present". They are separate on purpose (section
  "Required claims and expected values"). Do not add a `require_*` the Rust
  does not have.
- `now` is Unix seconds from the caller's clock. The crate reads its own.
- `decode` checks the registered claims only. The Rust's claims type is
  deserialized by the caller from the payload; a failure there has the same
  answer as a `decode` error.
- Seeds and scalars from `jwt_key` belong to the caller: wipe them with
  `zeroize::bytes` on every path, as `fia_keys` does.

### fi_auth: `pending_token_library_verify`, `pending_token_library`

The verification is already wired. `pending_token_library_verify`
(`fia_tokens`) has no caller left, and `pending_token_library` is only named
in a comment of `fia_tokens.spec.mkt`; both can go. What each call does:

| Rust | Call | Key | Checks | Errors to answers |
|---|---|---|---|---|
| `decode_jwt_claims` 2988-3033 | `fia_jwt::verify_session` → `jwt_verify::decode(token, hb, pb, FAMILY_ED, &key, b"", &[EDDSA], v, issuer, audience, b"", now)`; wired in `fia_http::auth_from_request` | the 32 bytes `jwt_key::ed_public_pem` gave at start-up | `new_validation()` with `validate_nbf`; leeway 60; required {exp}, plus iss when an issuer is configured and aud when an audience is | header not `Bearer`/`DPoP` + one token (2995-3004): 401 `UNAUTHORIZED` "Authorization header must use Bearer or DPoP", before the library. Any `Err`, or a claims type that does not deserialize (3029-3031): 401 `UNAUTHORIZED` "invalid JWT". 3021-3027 ("invalid JWT key config: ..") cannot happen once start-up has parsed the key |
| `validate_eddsa_jwt_key_pair` 108-126 | `fia_keys::validate_eddsa_jwt_key_pair` → `ed_public_pem`, `ed_private_pem`, `encode_eddsa(b"", false, {"exp":4102444800}, ..)`, `decode` | both PEMs | `new_validation()` | start-up ends with one of the four messages of 113, 115, 121, 123, in that order |
| `verify_google_id_token` 3177-3220 | `fia_jwt::verify_oauth(false, ..)` → `decode_header`, `jwks_check`, `jwk_with_kid`, `member_is`, `member_base64` (n, e), `decode(.., FAMILY_RSA, n, e, &[RS256], v, "https://accounts.google.com\0accounts.google.com", client_ids, b"", now)` | the JWKS key with the token's kid: kty RSA, alg RS256, use sig | required {exp} only; issuer and audience expected, not required; no nbf; leeway 60 | every error: 401 `UNAUTHORIZED` "invalid google token" (4912-4917). The step messages are never sent |
| `verify_apple_id_token` 3225-3277 | `fia_jwt::verify_oauth(true, ..)` → as Google, or `ec_point` and `decode(.., FAMILY_EC, point, b"", &[ES256], ..)` | RS256 with an RSA key, or ES256 with a P-256 key; use sig | as Google, with `https://appleid.apple.com` and the one client id | every error: 401 `UNAUTHORIZED` "invalid apple token" (apple_signin.rs 320-326) |
| `build_apple_client_secret` 3279-3309 | `fia_keys::build_apple_client_secret` → `ec_private_pem`, `encode_es256(key_id, true, claims, &scalar, out)` | the `.p8` PEM | none (signing) | at sign-in, every error: 503 `APPLE_AUTH_NOT_CONFIGURED` "apple sign-in unavailable" (apple_signin.rs 286-292); at token revocation, `RevocationError::NotConfigured` (497-498) |

Still missing in fi_auth (nothing in its `src/` calls `encode_eddsa` for it):
**issuing** the session token. `issue_access_token_with_binding` (main.rs
2070-2135) and `issue_retail_token` (main.rs 2137-2174):

```
let mut seed: [u8; 32] = [0u8; 32];
let k: u8 = jwt_key::ed_private_pem(&signing_pem, &mut seed);
// k != jwt_alg::OK: wipe seed; 500 JWT_SIGNING_FAILED "invalid Ed25519 JWT signing key" (3039-3040, main.rs 2116-2118)
let signed: Result<usize, u8> = jwt_encode::encode_eddsa(b"", false, &claims, &seed, &mut out);
let _z = zeroize::bytes(&mut seed);
// Err(_): 500 JWT_SIGNING_FAILED "failed to sign access token" (main.rs 2119-2125)
```

`claims` is the JSON `serde_json::to_vec` writes, in struct order:
`sub, dataspace_id, roles, iat, nbf, exp`, then `iss`, `aud`, `device_id`,
`client_app`, `cnf` (`{"jkt":..}`), each left out when `None` (main.rs
2043-2060). The retail token is the same up to `aud`, with
`"roles":["RETAIL_USER"]` (auth.rs 482-493). `iat == nbf`, `exp = iat +
auth_token_ttl_seconds`. `out` needs `124 + ceil(4 * claims.len() / 3)`
bytes: 36 for the header, 86 for the signature, two dots. The role refusals
(401 `ROLE_REQUIRED`, 403 `ROLE_OUTSIDE_FI`, main.rs 2076-2089) come first.
Ed25519 is deterministic, so the token equals the Rust one byte for byte.

### fi_core: `pending_jsonwebtoken` (`service/src/fic_service.mkt`)

- `user_auth_gate` (used by every user route): `auth_from_request` in Rust
  is auth.rs 3359-3433. Call `fia_http::auth_from_request(state, d, now_ms)`
  and return its refusal; do not call `jwt_verify` a second time. The gate
  then waits only on `pending_fi_auth` (registry, device proof) and Kasumi.
- `audit_ingest` (route 24): `fic_workload::verify(auth, &key, issuer,
  audience, &binding, now, &mut hb, &mut pb)` already does all of
  `AuditWorkloadVerifier::verify` (workload_auth.rs 149-230) on the library:
  `decode_header` (alg EdDSA, typ `JWT`), then `decode` with leeway 5,
  `validate_nbf`, required {sub, iss, aud, nbf, exp}, then the exact claims,
  lifetime, jti and request binding. The key is `jwt_key::ed_public_pem` of
  `KYC_AUDIT_WORKLOAD_PUBLIC_KEY_PATH` at start-up; a failure there ends
  start-up with the message of 139-141. Any result but `W_OK`: 401
  `UNAUTHORIZED` "invalid KYC audit workload authorization" (main.rs
  4780-4792). The handler answers first, in this order: no
  Authorization header, 401 `UNAUTHORIZED` "KYC audit workload authorization
  is required" (4717-4723); the 400s for the other workload headers,
  including the two UUIDv4 checks (4734-4768). So 154-158 of `verify` cannot
  fail there. The gate then waits only on Kasumi.

### fi_bank: `pending_token(purpose)` (`fib_pending`)

- `b"session"` (`fib_routes::authenticated`, `fib_pending::route_ready`):
  not a call to this library. It is fi_auth's authenticator, which checks the
  token as above and then the user registry; fi_bank's NOTES say the same.
  An earlier version of this file mapped it to auth.rs 122. That was wrong:
  122 is the start-up key probe.
- `b"retail-limit-policy"` (only in an example today) is issuing the Core
  workload token, `issue_retail_limit_policy` → `issue_core_request`
  (workload_auth.rs 317-324, 387-415):
  `jwt_encode::encode_eddsa(b"ndb", true, &claims, &seed, &mut out)`. The kid
  is the FI name; the header is `{"typ":"JWT","alg":"EdDSA","kid":"ndb"}`.
  `claims` in struct order: `sub, iss, aud, scope, iat, nbf, exp, jti,
  request_sha256`, with sub = iss = `niue-fi-core-ndb`, `iat == nbf`, `exp =
  iat + 300`, a fresh UUIDv4 jti and the lower-case hex binding. The seed is
  `jwt_key::ed_private_pem` of `NIUE_CORE_POLICY_WORKLOAD_PRIVATE_KEY_PATH`
  at start-up (307-309). `Err(_)` is "could not sign Core policy workload
  token", which the caller answers as its policy-unavailable response with
  `core_policy_workload_token_signing_failed` (niue_requests.rs 371-378).
  The KAGEMUSHA enrollment and time-anchor tokens (326-385) are the same
  call with another aud, scope and binding.

### Already on the library

`services/core`, `operator_gateway/{server,service}` and
`kyc_vault/{server,service}`. The vault expects iss and aud without requiring
them, as its Rust does (auth.rs 93-101): an owner decision, below.

### Signing ES256: what the service must check

`encode_es256` (the Apple client secret) is the only secret-dependent path
that reaches p256, and clang inlines differently in every program, so a check
on another binary proves nothing for this one. Today no route reaches it:
fi_auth's routes 45-47 are not written. `fi_auth/conformance/client` does
reach it (op 52). When a route signs, the lane that builds the binary runs,
from `libraries/p256`,

```
PYTHONDONTWRITEBYTECODE=1 XDG_CACHE_HOME=<store> /opt/homebrew/bin/python3.12 -B conformance/ct_check.py \
    --root <package of the binary> --work <that package>/target/ct --self-test --only sign_core,sig_half_is_zero
```

and needs `RESULT: PASS` and `SELF-TEST: PASS` (the rule of AGENTS.md, p256
entry). `--root` must be the package with the `main` that signs. If the
report says of `p256::sign_rfc6979_entry` "not in this program" or "not
called by this program", the wrong program was checked.
Run it again after any change to p256, jsonwebtoken, the compiler or the C
flags. The comment in `fia_keys.spec.mkt` that the checker fails on such
programs is out of date: p256 fixed it on 12-19 at 12:50.

## For services: stating "Ok means the signature verified"

Since B2 landed (2026-12-23 19:26:45), "`decode` returned `Ok(d)`, so the signature
verified and the claims passed" is a fact about the **type**
`jwt_verify::Decoded`, not a predicate: a `Decoded` exists only on
`decode`'s `Ok` path, and the logic has no model of the Ed25519, ECDSA or
RSA verdict, so no spec function says "verified" and a service should not
invent one. A service states it by naming the type: a function (or a field
of its own record) that takes a `jwt_verify::Decoded` where it means "a token
that verified", with the claim facts `decode` proves as preconditions,
through the public spec functions `jwt_verify::states_ok(d, v)`,
`times_ok(d, v, now)` and `spans_ok(d)`:

```
/// `d` comes from jwt_verify::decode under `v` at `now` (a Decoded exists only on its Ok path).
fn authorize(d: jwt_verify::Decoded, v: Validation, now: u64) -> u8
    requires jwt_verify::states_ok(d, v) && jwt_verify::times_ok(d, v, now) && jwt_verify::spans_ok(d)
```

`bypass.py` case `service_contract` checks exactly this shape (a caller that
matches `Ok(d)` from `decode` proves the precondition). Keep such a function
private: as a `pub fn` it is refused by the example policy (O0913, O0914),
because an example needs a `Decoded` value and only `jwt_verify` can write
one (case `service_contract_pub`); a public entry point takes the token
bytes and calls `decode` itself. Not covered, so no service may claim it:
a service can change the public fields of its own `Decoded` copy (the type
then still says "came from a verified token", the edited fields no longer
say what that token held); the witnesses tie a `Decoded` to the two
decisions, not to the token bytes, so "the claims and the signature came
from the same token" rests on the eleven lines of `decode` (both calls take
`&token` and the header's segment bounds; `bypass.py` checks that text, the
checker does not); a `Decoded` says nothing about which key or `Validation`
was used beyond `d.alg`, `d.allowed_index` and the predicates above; and
copying the fields into a service's own struct drops the type and with it
the guarantee (case `lookalike_decode`: E0500).

Tying the witnesses to the token bytes (not built): `Verified` would hold
`sha2::digest` of the signing input (`token[0..payload_end]`) and `Passed`
the digest of the payload segment it decoded (so `passed` takes the segment
too); `assemble` would take `token` and the two bounds, hash both ranges
and require equality, with contracts such as `verified_input(s) ==
sha2::finished(sha2::appended(sha2::initial(), message@))` stated through
sha2's exact spec of `digest` (sha2 is already a dependency). Cost (an
estimate, nothing was built): four SHA-256 passes over at most the token's
length per `decode` (two when the witnesses are made, two in `assemble`),
small next to the signature check itself; a 32-byte field in each of the
two records, which are passed by value; a few hundred more obligations at a
guess; and the signatures of `assemble`, `decoded_result` and `passed`
change (private or new functions; no consumer calls them; one more module
is not needed, so type numbering moves only by what the new fields add).
What it buys is equality
of digests, so the tie is as strong as SHA-256 collision resistance, not a
logical identity; the language has no ghost state that would give the
latter.

## Consumer probes of the staged copy (2026-12-19 14:14-15:15)

(History: the 12-19 copy, `target/stage/`, which never landed. The
type-neutral version proposed at the end of this section was built and landed
on 12-23; its probes are in the status section. Since 12-19
core, fi_auth, kyc_vault and operator_gateway have gained 129 padding enums
each, and fi_core on 12-23, so none of the consumers below depends on the
exact type count.)

How: `target/consumers/probe.py` (scratch) lays out, per consumer, the
directory shape of `niue-makoto/services/pinned-run.py` (libraries at the
committed tip of `fix/native-check`, else HEAD, by read-only `git archive`;
plain directories and niue-payments packages copied from their working
trees) with `makoto/libraries/jsonwebtoken` replaced by a copy of
`target/stage/jsonwebtoken`; no manifest edited, the consumer's own relative
path lands on the copy. Each run used a private copy of the consumer's own
witness store, the frozen compiler, and the world file of its NOTES (fi_core
and fi_core/service: tokio's; `verify-all.toml` still names
`fi_core/conformance/world.json`, which no longer exists). "Live pair" =
the same layout with jsonwebtoken swapped back to `src/` (`--from-layout`),
so the two runs differ in jsonwebtoken alone. Records of every source
revision and digest: `target/consumers/<variant>/<name>/record.txt` (since 12-23 `target/consumers/old-logs/<name>/` for most of them); logs
beside them.

| Consumer | `check` (staged) | `test --native` / `build`, frozen compiler, staged | Same with `src/` (live pair) | Core type 128, staged → live |
|---|---|---|---|---|
| services/fi_auth | passed, 32,634 obligations | C0712 (interpreter 2655 of 2655) | C0712 (2633 of 2633) | `language_tags::Tag {bool, usize×3}` → `locale::Best {bool, u16, u64}` |
| services/core | passed, 28,526 | passes: 2071 agree, 0 disagree, 177 not run, 0 `differs` | not run (passes staged) | not a struct (it builds) |
| services/operator_gateway/service | passed, 32,073 | C0712 (2357 of 2357) | C0712 (2335 of 2335) | `jwt_verify::SegmentStep {u8, usize}` (staged's own) → `kasumi_grpc::Timeout {u32, u8}` |
| services/operator_gateway/server | passed, 34,720 | passes: 2359 agree, 0 disagree, 193 not run; 3 `differs` (tokio `deadline` 5, 7; `tn_call` 3) | not run | not a struct (it builds) |
| services/kyc_vault/service | passed, 32,694 | passes: 2259 agree, 0, 198 not run; 4 `differs` (`deadline` 5, 7; `getrandom` 5, 7) | not run | not a struct (it builds) |
| services/kyc_vault/server | passed, 32,681 | passes: 2256 agree, 0, 198 not run; same 4 `differs` | not run | not a struct (it builds) |
| services/fi_core | passed, 27,591 | **C0712** (2114 of 2114) | **passes**: 1915 agree, 0, 177 not run, 0 `differs` | `oneshot::Woken {bool, bool, u64}` → not a struct (it builds) |
| services/fi_core/service | passed, 27,571 | C0712 (2114 of 2114) | C0712 (2092 of 2092) | `socket::NetError {u8, i64}` → a struct of shape `{u64}` (C shape, not named) |
| kyc_vault/conformance/http (driver) | (in build) 32,725 | `build` passes | not run | — |
| operator_gateway/conformance/http (driver) | (in build) 32,126 | `build` passes | not run | — |
| fi_core/conformance/server (`fic_server_drive`) | (in build) 27,585 | **C0712** | **`build` passes** (27,488) | `{u8, u8, u64}` (C shape) → not a struct |
| fi_core/conformance/workload (`fic_workload_drive`) | (in build) 27,622 | **C0712** | **`build` passes** (27,525) | `{u8, u8, u64}` (C shape) → not a struct |
| services/fi_auth/next | refused by the example policy: 16 errors, all for 8 public functions of its own new module `fia_access` without examples (O0913/O0914), then K0208; none names jsonwebtoken | not run | not run | — |

Not affected (no path to jsonwebtoken): the operator_gateway and kyc_vault
root libraries, `fi_auth/next/dto`, and every library under
`makoto/libraries` (no `Kamotsu.toml` there names jsonwebtoken except its
own and its conformance driver's). Obligation counts with `src/` are 97
lower in every live pair, the difference of jsonwebtoken's own counts
(10,117 against 10,020). The `differs` notes are the same in both runs and
none is in jsonwebtoken.

Type numbering, read from `makotoc emit-core --pretty` of the same layouts
(the clang message's struct shape matched each time; the C code stores
`i64` fields as `uint64_t`): nominal types are numbered over the
dependencies' modules in alphabetical order of module name, then the root
package's own modules, then generic instances. So:

- A padding module in the consumer's root cannot move a type 128 that lies
  in a dependency. Tried: operator_gateway/service with 129 enums in a root
  module listed first: still C0712, type 128 moved one place, onto
  `jwt_verify::HeaderStep`; fi_core/service the same way: still C0712.
  fi_auth already carries such a module (`fia_layout`), whose enums are
  types 242 to 370 in the staged program.
- A padding package as a dependency, whose one module (`aa_jwtprobe_pad`,
  129 fieldless enums) sorts before every other module, makes types 0 to
  128 enums whatever the rest holds. With it, on the frozen compiler and
  the staged copy: fi_auth 2478 agree, 0 disagree, 177 not run;
  operator_gateway/service 2168, 0, 193 (3 `differs`, as above); fi_core
  1937, 0, 177; fi_core/service 1937, 0, 177. fi_auth and the gateway's
  service build their native tests with the fix-only compiler today; this
  would put them back on the frozen one. fi_cases' `aa_fcs_pad` is such a
  package already.
- fi_auth with the fix-only compiler `services-build/bin-s128` (its NOTES'
  compiler for native tests) and the staged copy: 2478 agree, 0 disagree,
  177 not run.

Proposal for landing (built and landed on 12-23): make the change type-neutral, so that no
consumer's numbering moves at all, whatever its closure: `SegmentStep`
becomes `Result<usize, u8>` (generic instances are numbered after every
nominal type), `PassedFields` goes (`Passed` keeps a `ClaimsView`, an
existing type, plus code and length; `jwt_claims::view_of(p) -> ClaimsView`
and `len_of(p) -> usize` replace `fields`), and `jwt_header`'s private
`Member` and `Text`, which have the same three fields, become one struct.
Net: +3 −3. Every `jwt_*` type is a struct, so reordering within that range
changes nothing either. Cost: about an hour on this machine (check, native
tests, conformance, bypass, then these probes again). The lasting fix for
every future library change is the padding package in each consumer (their
lanes) or the compiler fix (owner).

## Validation semantics reproduced (validation.rs 10.4.0)

Order: required claims (only exp, nbf, sub, iss, aud count; each must be
`Parsed`) → if `validate_exp || validate_nbf`: exp `FAILED` → `INVALID_EXP_FORMAT`,
nbf `FAILED` → `INVALID_NBF_FORMAT`, `exp < reject` → `INVALID_TOKEN`,
`exp - reject < now - leeway` → `EXPIRED_SIGNATURE`, `nbf > now + leeway` →
`IMMATURE_SIGNATURE` → sub mismatch → iss mismatch → `!validate_aud` → OK →
`aud` `PARSED` without an expected audience → `INVALID_AUDIENCE` → aud
mismatch. `Validation::new`: required {exp}, leeway 60, `validate_exp`, not
`validate_nbf`, `validate_aud`.

**The vault issue, reproduced on purpose.** An `iss` or `aud` that is present
but not a string or an array of strings is `FAILED`, and a `FAILED` (or
absent) `iss`/`aud` passes unless it is in `required_spec_claims`:
`claim_matches` returns true for any state other than `PARSED`. The vault
(kyc-vault auth.rs 93-101) sets issuer and audience without requiring them,
so `{"aud":7}` or `{"iss":{"a":"niue"}}` passes there. Corpus records
"aud number passes", "iss object passes" and "vault shape" pin this. The
backend's `decode_jwt_claims` requires `iss`/`aud` when it sets them and is
not affected.

Claims are read the way serde_json 1.0 with `arbitrary_precision` (the
services' feature set) deserializes `ClaimsForValidation`: `exp`/`nbf` are
`PARSED` only for a non-negative integer that fits u64; fractions,
exponents, negatives, strings, booleans and empty containers are `FAILED`; a
non-empty array or object makes the whole deserialization fail (`JSON`).
`sub` accepts strings; a number or boolean is `FAILED`; any array or object
is `JSON`. A repeated registered member is `JSON`. The sequence form (a
five-element array) is accepted as serde does.

## Required claims and expected values (coordinator request A)

A claim is required only when it is in `required_spec_claims` (default:
`exp` alone): `Validation.require_*`. The expected values are separate:
`has_iss`/`iss`, `has_aud`/`aud`, `has_sub`/`sub` (and `validate_aud`).
With an expected issuer or audience set, an **absent** `iss`/`aud` passes,
a present and wrong one fails (`INVALID_ISSUER`/`INVALID_AUDIENCE`), and
another JSON type is treated exactly as the crate treats it: `FAILED`, which
passes unless the claim is required (the vault finding, kept on purpose).

What the contracts state (`jwt_claims::claim_matches`, `decide`,
`validate`): an absent or `FAILED` claim never fails its own comparison,
only through the required set (`MISSING_REQUIRED_CLAIM`); with nothing
earlier failing, the result is `OK`, `INVALID_SUBJECT`, `INVALID_ISSUER` or
`INVALID_AUDIENCE`; `INVALID_SUBJECT` implies `has_sub` and `sub` `PARSED`,
`INVALID_ISSUER` implies `has_iss` and `iss` `PARSED`, `INVALID_AUDIENCE`
implies `validate_aud` and `aud` `PARSED`; no present checked claim gives
`OK`; a `PARSED` `aud` with no expected audience under `validate_aud` gives
`INVALID_AUDIENCE`; a `PARSED` `iss` against an empty expected set gives
`INVALID_ISSUER`. Which values match is shown by the examples and the
corpus, not by the contracts.

Corpus category N (784 records, each through the claims operation and
through `decode` with an EdDSA token) crosses absent, present-and-right,
present-and-wrong and every other JSON type for `aud`, `iss`, `sub`, `exp`
and `nbf` with the claim in and out of the required set and with and
without an expected value (and `validate_aud`, `validate_exp`,
`validate_nbf` on and off). The model's table, identical to the driver's
(`python3.12 conformance/compare.py --matrix-table`):

`iss` (expected value `svc` where one is set):

| value | not required, none expected | not required, expected | required, none expected | required, expected |
|---|---|---|---|---|
| absent | pass | pass | MISSING | MISSING |
| right | pass | pass | pass | pass |
| right in array | pass | pass | pass | pass |
| wrong | pass | INV_ISS | pass | INV_ISS |
| wrong array | pass | INV_ISS | pass | INV_ISS |
| empty array | pass | INV_ISS | pass | INV_ISS |
| null | pass | pass | MISSING | MISSING |
| number | pass | pass | MISSING | MISSING |
| bool | pass | pass | MISSING | MISSING |
| object | pass | pass | MISSING | MISSING |
| float | pass | pass | MISSING | MISSING |
| array of number | pass | pass | MISSING | MISSING |

`aud` (expected value `svc` where one is set):

| value | not req, none expected, validate_aud on | not req, none expected, validate_aud off | not req, expected, validate_aud on | not req, expected, validate_aud off | req, none expected, validate_aud on | req, none expected, validate_aud off | req, expected, validate_aud on | req, expected, validate_aud off |
|---|---|---|---|---|---|---|---|---|
| absent | pass | pass | pass | pass | MISSING | MISSING | MISSING | MISSING |
| right | INV_AUD | pass | pass | pass | INV_AUD | pass | pass | pass |
| right in array | INV_AUD | pass | pass | pass | INV_AUD | pass | pass | pass |
| wrong | INV_AUD | pass | INV_AUD | pass | INV_AUD | pass | INV_AUD | pass |
| wrong array | INV_AUD | pass | INV_AUD | pass | INV_AUD | pass | INV_AUD | pass |
| empty array | INV_AUD | pass | INV_AUD | pass | INV_AUD | pass | INV_AUD | pass |
| null | pass | pass | pass | pass | MISSING | MISSING | MISSING | MISSING |
| number | pass | pass | pass | pass | MISSING | MISSING | MISSING | MISSING |
| bool | pass | pass | pass | pass | MISSING | MISSING | MISSING | MISSING |
| object | pass | pass | pass | pass | MISSING | MISSING | MISSING | MISSING |
| float | pass | pass | pass | pass | MISSING | MISSING | MISSING | MISSING |
| array of number | pass | pass | pass | pass | MISSING | MISSING | MISSING | MISSING |

`sub` (expected value `svc` where one is set):

| value | not required, none expected | not required, expected | required, none expected | required, expected |
|---|---|---|---|---|
| absent | pass | pass | MISSING | MISSING |
| right | pass | pass | pass | pass |
| wrong | pass | INV_SUB | pass | INV_SUB |
| null | pass | pass | MISSING | MISSING |
| number | pass | pass | MISSING | MISSING |
| bool | pass | pass | MISSING | MISSING |
| float | pass | pass | MISSING | MISSING |
| object | JSON | JSON | JSON | JSON |
| empty array | JSON | JSON | JSON | JSON |
| array | JSON | JSON | JSON | JSON |

`exp` (expected value `svc` where one is set):

| value | not req, exp on, nbf on | not req, exp on, nbf off | not req, exp off, nbf on | not req, exp off, nbf off | req, exp on, nbf on | req, exp on, nbf off | req, exp off, nbf on | req, exp off, nbf off |
|---|---|---|---|---|---|---|---|---|
| absent | pass | pass | pass | pass | MISSING | MISSING | MISSING | MISSING |
| right | pass | pass | pass | pass | pass | pass | pass | pass |
| at leeway | pass | pass | pass | pass | pass | pass | pass | pass |
| expired | EXPIRED | EXPIRED | pass | pass | EXPIRED | EXPIRED | pass | pass |
| null | EXP_FORMAT | EXP_FORMAT | pass | pass | MISSING | MISSING | MISSING | MISSING |
| string | EXP_FORMAT | EXP_FORMAT | pass | pass | MISSING | MISSING | MISSING | MISSING |
| float | EXP_FORMAT | EXP_FORMAT | pass | pass | MISSING | MISSING | MISSING | MISSING |
| negative | EXP_FORMAT | EXP_FORMAT | pass | pass | MISSING | MISSING | MISSING | MISSING |
| bool | EXP_FORMAT | EXP_FORMAT | pass | pass | MISSING | MISSING | MISSING | MISSING |
| 2^64 | EXP_FORMAT | EXP_FORMAT | pass | pass | MISSING | MISSING | MISSING | MISSING |
| empty array | EXP_FORMAT | EXP_FORMAT | pass | pass | MISSING | MISSING | MISSING | MISSING |
| empty object | EXP_FORMAT | EXP_FORMAT | pass | pass | MISSING | MISSING | MISSING | MISSING |
| array | JSON | JSON | JSON | JSON | JSON | JSON | JSON | JSON |

`nbf` (expected value `svc` where one is set):

| value | not req, exp on, nbf on | not req, exp on, nbf off | not req, exp off, nbf on | not req, exp off, nbf off | req, exp on, nbf on | req, exp on, nbf off | req, exp off, nbf on | req, exp off, nbf off |
|---|---|---|---|---|---|---|---|---|
| absent | pass | pass | pass | pass | MISSING | MISSING | MISSING | MISSING |
| right | pass | pass | pass | pass | pass | pass | pass | pass |
| at leeway | pass | pass | pass | pass | pass | pass | pass | pass |
| immature | IMMATURE | pass | IMMATURE | pass | IMMATURE | pass | IMMATURE | pass |
| null | NBF_FORMAT | pass | NBF_FORMAT | pass | MISSING | MISSING | MISSING | MISSING |
| string | NBF_FORMAT | pass | NBF_FORMAT | pass | MISSING | MISSING | MISSING | MISSING |
| float | NBF_FORMAT | pass | NBF_FORMAT | pass | MISSING | MISSING | MISSING | MISSING |
| negative | NBF_FORMAT | pass | NBF_FORMAT | pass | MISSING | MISSING | MISSING | MISSING |
| bool | NBF_FORMAT | pass | NBF_FORMAT | pass | MISSING | MISSING | MISSING | MISSING |
| 2^64 | NBF_FORMAT | pass | NBF_FORMAT | pass | MISSING | MISSING | MISSING | MISSING |
| empty array | NBF_FORMAT | pass | NBF_FORMAT | pass | MISSING | MISSING | MISSING | MISSING |
| empty object | NBF_FORMAT | pass | NBF_FORMAT | pass | MISSING | MISSING | MISSING | MISSING |
| array | JSON | JSON | JSON | JSON | JSON | JSON | JSON | JSON |

The four services that use the crate pin the same version and get the same
behaviour: niue-core, operator-gateway, the fi-core backend and kyc-vault
all lock jsonwebtoken 10.4.0 and serde_json 1.0.151 (the vendored Kasumi
fork); all four link kasumi-client, whose workspace enables serde_json's
`arbitrary_precision`, so claims parse the same way in all four. They differ
only in aws-lc-rs (1.18.2 in core and the backend, 1.19.0 in the gateway and
the vault) and kyc-vault's crate features (`aws_lc_rs` without `use_pem`),
neither of which touches validation.

## Writers leave `out` unchanged on refusal (coordinator request B1, landed)

Every writer that takes `out` and refuses for size now checks the whole
size before its first write, and its contract says so:

- `jwt_header::put_string`: `result == 0 ==> out unchanged`, and on success
  the exact end `at + 2 + esc_rest(text, 0, text.len())`. The inherited code
  left the opening quote in `out[at]` when the text did not fit (native-test
  note `jwt_header::@example23`, `put_string([0u8; 3] => [0u8; 3], 0,
  b"ab") == 0`: the code left 34 in `out[0]`).
- `jwt_header::write_new`: `is_err(result) ==> out unchanged`.
- `jwt_encode::signing_input`, `encode_eddsa`: `is_err(result) ==> out
  unchanged`. `encode_es256`: the same except after a late `INVALID_KEY`
  (p256 declining to sign a valid scalar, probability about 2^-256), where
  nothing is promised.
- Scratch buffers where nothing is promised after a refusal, now said in
  each contract's comment: `jwt_jwk::member_base64` (`out`), `ec_point`
  (`out`), `jwt_verify::segment` (`out`), `decode_header` (`header_buf`),
  `decode` (`header_buf`, `payload_buf`). The key loaders and
  `ec_thumbprint` already promised `out` unchanged.
- `grep -c differs` on the native-test log: 0 (13:31; it had been 1).

## Differences from Rust (all deliberate; none is reachable with the services' own keys and tokens unless stated)

1. **Ed25519 small-order keys and R points are refused.** AWS-LC
   `ED25519_verify` accepts them (cofactorless, R compared as bytes); the port
   refuses a non-canonical key (`ed_key_canonical`, as AWS-LC does) and then
   uses ed25519_dalek's strict verification, which also refuses small-order
   A and R. A forger cannot use this; an honest signer never produces it.
2. **ES256 signatures are deterministic** (RFC 6979 with p256 0.13's nonce,
   which derives k from the unreduced digest). AWS-LC draws a random nonce.
   Both verify everywhere. The corpus now pins exact tokens, including a
   signing input whose SHA-256 is ≥ n (`L encode ES256 digest>=n`, claims
   `{"sub":"digest-at-least-n","nonce":"0000758d4361"}`, found by a brute-force
   search, `target/dgn/search.c`); for that digest strict RFC 6979 and p256
   0.13 derive different k, and the port matches p256 0.13.
3. **SEC1 hybrid EC points (0x06/0x07) are refused** by `p256::sec1_shape`;
   AWS-LC and OpenSSL accept them when the parity bit matches. The services'
   only EC decoding key is `from_ec_components`, always 0x04, so this is not
   reachable. `compare.py` records it as a known difference.
4. **RSA keys are capped at 4096 bits** (the rsa library); aws-lc-rs accepts
   2048 to 8192. Google's keys are 2048.
5. **Only EdDSA, ES256 and RS256** verify. Another algorithm that passes the
   allow-list and key-family checks fails with `UNSUPPORTED` before its
   signature is decoded (the crate would verify it).
6. **Caller buffers.** A header, payload or signature larger than its buffer
   is `BUFFER`; the crate has no limit. A well-formed signature longer than
   512 bytes is `INVALID_SIGNATURE`, as the crate's verifier would answer.
7. **The caller's claims type `T`** is deserialized by the caller after
   `decode`; the crate deserializes `T` before `ClaimsForValidation`, so when
   both fail the crate reports `T`'s error. Same accept/refuse decision.
8. **An empty string inside an expected `iss`/`aud` set** cannot be expressed
   in the NUL-separated encoding. No service configures one.
9. **The JWKS body cap** (`MAX_JWKS_BYTES`, 262144) is in `jwks_check`'s
   contract but the conformance wire format (16-bit lengths) cannot exercise
   it.

## Contracts changed during the takeover (nothing weakened in meaning)

- Records were flattened (scalar fields only): the checker does not follow a
  record nested in a record through `Result`.
- `ed_key_canonical`: the single equation `result == !(32-term conjunction)`
  hit "one-layer recursive equations"; it is now the two implications
  `BIG ==> !result` and `!result ==> BIG`, which say the same.
- `decode`'s claim clauses are stated on the returned states through the
  spec predicates `spans_ok`, `states_ok`, `times_ok` (same conditions as the
  former 8 clauses; folding them was needed for the negative example, see
  below). The family clause uses `jwt_alg::in_family(alg, family)` instead of
  `family_of(alg) == family` (equivalent, and it also says the family is 1
  to 4). New clause: `is_ok(result) ==> allowed.len() > 0`.
- `decode` is staged (`read_header`, `check_alg`, `check_signature`,
  `check_payload`, `decoded_result`); the internal stages return records with
  a `code` field instead of `Result`, and the last stage receives the facts
  as preconditions. Re-checks (`header_shape` in `read_header`,
  `make_view` in the claim views) keep proofs local; they return `JSON`. They
  repeat conditions the earlier steps already established, but that they
  never fire is not itself a proved statement.
- `jwt_claims::times` and `decide` gained the field-level time clauses that
  `validate` needed.
- One wrong inherited example was fixed: `check_times` with `exp` `FAILED`
  and `exp` required returns `MISSING_REQUIRED_CLAIM`, not
  `INVALID_EXP_FORMAT` (the example now leaves `exp` unrequired).

## Conformance corpus (8073 records)

Expected lines come from `conformance/jwt_ref.py` (an independent Python
model of decoding.rs/validation.rs/aws-lc) and Python `hmac`/`hashlib`;
OpenSSL 4.1.1 makes every key and the corpus signatures (579 per run; the
ES256 encode records are the RFC 6979 model's) and independently re-checks
the verdict of every record that reaches signature verification with a key
OpenSSL can load (18 or 19 are skipped per run). It uses `pkeyutl -verify`,
never `dgst -verify`: `dgst` reads at most the key size of the signature file
and so accepts a signature with trailing bytes.

| Category | Records | Content |
|---|---:|---|
| A | 242 | about 35 claim cases (expired, at leeway, exp of every JSON type, nbf, aud/iss match and miss, vault shapes, sequence form, duplicates, reject window) signed by each key (Ed25519, P-256, RSA 2048/3072/4096), plus wrong keys |
| B | 1633 | algorithm attacks: `none`/`None`/empty, wrong algorithm, unsupported names, object/array/number `alg`, escaped names, 11 allow-lists, unsigned and empty signatures, HMAC confusion keyed with the public key, cross-family keys |
| C | 1097 | every prefix of an Ed25519, ES256 and RS256 token, and random single-byte deletions |
| D | 783 | per segment: suffixes (`=`, `==`, `===`, `A`, space, newline, NUL, `+`, `/`, `%3D`), every last character (non-canonical base64), foreign characters, standard padded base64; extra dots |
| E | 252 | header documents: duplicate keys, extras, nesting depth, bytes |
| F | 353 | signature mutations: every byte, Ed25519 S ≥ L / non-canonical / small order, ECDSA r/s ranges and high s, DER instead of raw, RSA sig = n, n-1, leading zero, stripped, key forms |
| G | 1814 | a grid of payloads (odd numbers, escaped keys, sequence forms, trailing garbage, u64 limits) × 16 `Validation`s (leeway 0 and u64::MAX, required sets, iss/aud/sub, reject window) at three clock readings, and each payload through `decode` |
| H | 15 | oversized payloads and headers, nesting depth 126 to 300, signatures of 513 to 2000 bytes |
| I | 5 | `decode_header` kids |
| J | 47 | JWKS (count limits, kid rules with Rust's Unicode `trim`, duplicates, padding, short/long coordinates) and RFC 7638 thumbprints |
| K | 15 | PEM key forms |
| L | 41 | EdDSA tokens byte for byte; ES256 tokens byte for byte against the RFC 6979 model, verified by the model and OpenSSL; the RFC 6979 A.2.5 key and the digest ≥ n input |
| M | 992 | totp: RFC 4226 (10) and RFC 6238 (18, SHA-1/256/512) vectors, 400 random HOTP (all three hashes, keys of 0 to 200 bytes, counters up to 2^64 - 1), 150 windows, 400 backend `verify_totp`, 14 `parse_code` |
| N | 784 | the claim matrix of section "Required claims and expected values": every value of `aud`, `iss`, `sub`, `exp`, `nbf` × required × expected value (× `validate_aud` / `validate_exp` / `validate_nbf`), each through the claims operation and through `decode` |

The RFC 6979 model in `jwt_ref.py` reproduces RFC 6979 A.2.5 (P-256,
SHA-256, "sample") and agrees with `p256/conformance/p256_ref.py` on random
and ≥ n digests (checked once on 2026-12-19, not part of the run).

## Constant time

The port signs ES256 (`encode_es256` → `p256::sign_sha256`), so p256's
machine-code check (`ct_check.py`, AGENTS.md p256 entry) was run on roots of
this package.

- **Driver root, 2026-12-19 13:43-13:46, after p256 changed `ct_check.py`
  at 12:50: RESULT: PASS** (`target/runs/ct4-live.log`, report in
  `target/ct-driver/`). p256 now keeps the r = 0 / s = 0 test out of line as
  the declassifier `p256::sig_half_is_zero` and allows no branch by name;
  the two branches are reported "public by p256::sig_half_is_zero", five
  more in `sign_rfc6979_core` "public by p256::secret_valid". Entries,
  scrub frame and stack depth pass as before (work 4896 bytes below the
  entry, scrub 16640). The rest of this section is the earlier FAIL, kept
  for the record.

- **Library root** (`--root .`): not applicable. ct_check's library mode is
  for p256 only; for any other library the emitted C has no exported
  function, so no p256 entry is reachable ("not called by this program") and
  it ends with `scrub_stack not out of line`, RESULT FAIL. Log
  `target/runs/ct1.log`.
- **Driver root** (`--root conformance`, a program that calls
  `encode_es256`): RESULT FAIL (`target/runs/ct3.log`, report in
  `target/ct-driver/report.txt`).
  - Passed: `sign_rfc6979_entry` is out of line with the call-self-then-scrub
    pattern (7 levels); `scrub_stack` has its 2048-byte frame and volatile
    loop; the work reaches 4896 bytes below the entry against a 16640-byte
    scrub; 13 of the 14 functions reachable from the entry pass the taint
    analysis (`sc_mul`, `sc_invert_mont`, `load_be`, `fe_mul`, `fe_sqr`,
    `pt_add`, `pt_double`, `secret_valid`, `hmac::authenticate`,
    `sha2::finalize`, `sha2::compress`, `scrub_stack`, the entry).
  - Failed: `p256::sign_rfc6979_core` has two secret branches, `cbz x8` and
    `cbz x12`, both to the same exit (`mov w0, #0`, then the wipes). From the
    disassembly they are `sign_core`'s `is_zero_limbs(r)` (after the masked
    `reduce_once(x, N)`) and `is_zero_limbs(s)` (right after the `sc_mul`
    call). Those are the two branches p256 allows (`ALLOWED_BRANCHES`:
    r = 0 or s = 0, halves of the published signature). The tool keys that
    allowance by the out-of-line function name `p256::sign_core`; in this
    binary clang inlined `sign_core` into `sign_rfc6979_core` (the object has
    no `sign_core` symbol), so the allowance does not apply. For comparison,
    p256's own `sign_only` and `conformance` roots (its reports in
    `p256/target/ct`, 11:37-11:38, read only) keep `sign_core` out of line
    and pass with the same two branches marked "allowed". Here `pt_add`,
    `sc_mul` and `sc_invert_mont` stay out of line (they also serve the
    verification path) and `sign_core` is inlined instead; that this is why
    clang chose differently is a guess, not checked.
  - So, within the tool's model, the signing path of this binary has no
    secret-dependent branch, address or division other than the r = 0 and
    s = 0 tests. The tool itself still says FAIL; the fix is in p256 (see
    "Requests to other lanes"). Everything p256/NOTES.md lists as not covered
    (x86-64/Linux, DIT, registers, timing tests) is not covered here either.
- The services will inline differently again: each service binary that signs
  ES256 (fi_core, for the Apple client secret) has to run the check on itself.

## Checker limits met (makoto-linear/4, kamotsu head-d5d61bd)

Reproductions of the record and size limits are in `target/probe2` and
`target/probe3` (scratch); the other rows are from the check logs in
`target/runs`.

| Shape | Reason reported | What proved instead |
|---|---|---|
| a record nested in a record, inside a `Result` payload | unsupported record or enum expression | flat records |
| a spec fn written as an if-chain (`family_of`) under a quantifier | number of branches | a one-formula spec fn (`in_family`) |
| `result == !(32-term conjunction)` | one-layer recursive equations | two implications |
| a function returning `Ok(15-field record)` built from fields of two other records that came out of `Result`s | one-layer recursive equations | a constructor whose preconditions are the facts |
| late `Err` returns after many field reads of a record taken out of a `Result` | unsupported record or enum expression | stage functions returning a record with a status field |
| `unwrap_spec(result)` in an implication's antecedent with wrapping sums | number of branches | the condition moved to a disjunction in the consequent |
| a negative example against a contract with about 29 `unwrap_spec(result)` uses | unsupported record or enum expression (each half of the contract alone passes) | spec predicates over the whole record |
| 9 obligations of the inherited `jwt_header`, `jwt_jwk`, `jwt_verify` and `pem` (logs `base-check`, `check2`) | unsupported conditional expression | gone after the rewrites of those functions; the exact shape was not isolated |
| `!= Err(X)` negative examples | unsupported logic function application | `!= Ok(..)` examples |
| `Result<W, u8>` where `W` has private fields and the contracts use spec accessors (`passed_len(unwrap_spec(result))`) | unsupported record or enum expression; number of branches | decision records with a `code` field returned directly (staged `Verified`, `Passed`) |
| a ten-conjunct spec predicate over a witness, unfolded at a call site to discharge a precondition (staged `passed_ok`) | no bounded linear refutation (also for a lemma with a `{}` body) | four smaller predicates (`passed_required`, `passed_exp_ok`, `passed_nbf_ok`, `passed_aud_ok`) |
| `result != Err(0)` in an ensures on `Result<record, u8>` | unsupported logic function application | dropped (shown by examples) |
| a recursive spec fn with `decreases text.len() - j` | K0207 "unsupported recursive measure" | an explicit end parameter: `esc_rest(text, j, n)`, `decreases n - j` |
| that spec fn's first branch `if j < 0 || j >= n || ..` | "original interval has no proven nonnegative length" | `if j >= n { 0 } else if .. ` |
| `write_new` copying through `put` (returns 0 when the copy does not fit) after its own size check | its exact-length and unchanged-on-refusal clauses stayed open (`unsupported conditional expression`, `unsupported nested quantifier`); the cause was not isolated | `put_fit` with `requires at + src.len() <= out.len()` and an exact `ensures` |

## Owner decisions

- Keep the vault's unchecked `iss`/`aud` types (reproduced) or make the vault
  require them? The library reproduces the crate; the fix belongs in the
  vault's `Validation` (`set_required_spec_claims`).
- Ed25519 small-order refusal and hybrid-point refusal: stricter than the
  Rust; recommended to keep.
- RSA above 4096 bits: refused; needs the rsa library if ever wanted.

## Requests to other lanes

- **p256** (`conformance/ct_check.py`), resolved: the r = 0 / s = 0
  allowance did not apply when clang inlined `sign_core`. p256's 12:50
  `ct_check.py` (declassifier `sig_half_is_zero` out of line) passes on this
  package's driver root (13:46).
- **fi_core** (through the coordinator), out of date since 12-23 (B2
  landed type-neutral, and `fic_layout` has 129 enums): with the jsonwebtoken
  staged on 12-19, `test --native` of `services/fi_core` and `build` of
  `conformance/server` and `conformance/workload` stop at C0712 on the
  frozen compiler (they pass with `src/`). A dependency padding package
  whose module sorts first (like fi_cases' `aa_fcs_pad`) fixes the first
  (tried in scratch: 1937 agree, 0 disagree); the drivers were not tried.
- **fi_auth, operator_gateway** (through the coordinator): the same
  padding package put their native tests back on the frozen compiler in
  scratch (fi_auth 2478 agree, the gateway's service 2168 agree, 0
  disagree each); a padding module in the root cannot, because the root's
  types are numbered after every dependency's.
- **tools** (`verify-all.toml`, entry `fi_core.test`): names
  `niue-makoto/services/fi_core/conformance/world.json`, which fi_core
  removed; its NOTES use tokio's world file.
- **compiler**: E0500 for two same-named structs of different modules
  prints "expected `Decoded`, found `Decoded`"; qualified names would say
  which is which.

p256 changed at 10:48, 11:28 (DER only) and 11:59 (`p256.mkt`), and
`ct_check.py` at 12:50; serde_json changed at 11:56 and 12:32. Every result
in the commands table was produced after those times.

## Takeover log

- 2026-12-19 09:50: baseline `check` on the inherited sources: FAILED after
  540 s, 79 open (7 in pem, since fixed by the pem lane). The inherited logs
  `target/c3.log`/`c4.log` (5657 s and 5323 s runs that ended after the
  cut-off) showed 92 and 70 open on an older state.
- Rewrites: `jwt_compact`, `jwt_header` (flat `Header`, `put_string`,
  `write_new`), `jwt_claims` (flat views, staged readers), `jwt_jwk`
  (`jwks_check`, `member_base64`), `jwt_verify` (staged `decode`), the
  driver's new ops (header, backend TOTP, `parse_code`), `compare.py` (new:
  the inherited driver named a `compare.py` that did not exist), additions to
  `jwt_ref.py` (y ≥ p refused, strict small-order flag, RFC 6979).
- Checks (logs in `target/runs`, open obligations): baseline 79 → check2
  118 (after the first rewrites) → check3 72 → check4 12 → check5 to check9
  (staging `decode`) → check10 passed (9362 obligations)
  → check11 passed after p256's 11:28 edit (9788).
- Conformance: the first full run found the driver did not compile (an array
  of 65536 bytes, two `&mut` calls inside `if` conditions); fixed; then PASS.
  The OpenSSL cross-check first showed 3 disagreements: two were `openssl
  dgst` ignoring trailing signature bytes (switched to `pkeyutl`), one the
  hybrid point (difference 3).
- Odd in the inherited files: `conformance/src/main.mkt` had never been
  compiled; nothing reached the network, installed, deleted or touched git.
- 2026-12-19 11:50-12:00 (coordinator request A): contract clauses on the
  three outcomes; category N; service versions checked (section "Required
  claims and expected values"). check12 passed (9864 obligations); conf4
  PASS, N 784 of 784.
- 2026-12-19 12:00-12:20 (request B1): writers checked before the first
  write (`put_string`, `write_new`, `signing_input`, the encoders); logs
  `check13` to `check15` (check15 passed, 10799 obligations with the
  dependencies of that moment), native4 found one wrong new example
  (`put_string([7u8; 5] ..)` fits; replaced by `[7u8; 4]` and a positive
  `[7u8; 5]` example).
- 2026-12-19 12:20-12:34 (request B2): the witness change was first written
  in `src/` (check16 to check18, not passing). At 12:34, on reading the
  12:30 rule in AGENTS.md, it was moved to `target/stage/jsonwebtoken` and
  `src/` restored from `target/pre-witness/` (12:35); check19-live passed at
  12:37. Between about 12:20 and 12:35 `src/` did not check: a consumer
  check in that window would have failed on jsonwebtoken.
- 2026-12-19 12:40-12:53: totp exact-value contracts for fi_models (see
  `../totp/NOTES.md`).
- 2026-12-19 13:00-13:35: the witness change finished in the staged copy:
  `Result` witnesses did not prove (staged check18), decision records did
  after splitting the claim predicate (check19 to check22; check22 passed,
  10117 obligations); bypass runs `bypass1` to `bypass6` (the runner's own
  bugs: absolute dependency paths, return types counted as literals, the
  control's missing examples and `alloc` capability); bypass6 all as
  expected; native5 593 agree, 0 `differs`.
- 2026-12-19 14:10-15:15 (coordinator: make the landing safe, nothing
  live changed except this file): consumer probes (`target/consumers/`,
  section "Consumer probes of the staged copy"); `ct_check.py` on the
  staged driver (PASS, report identical to `src/`'s up to numbering);
  `bypass.py` gained six refusal cases (look-alike decode twice, mixed
  tokens, two private-field patterns, the public service function) and
  one passing case (the private service function), a `--cache` and an
  `--only` option, and checks `decode`'s call arguments; bypass7 to
  bypass9, all as expected. Section "For services" written. Finding: the
  staged copy as it stands moves consumers' type numbering by three and
  breaks fi_core's native build and two of its drivers on the frozen
  compiler; a type-neutral version is proposed, not built.
- 2026-12-23 (new lane agent): baseline of both libraries; B2 rebuilt
  type-neutral in `target/stage-n`; checked against the new serde_json and
  p256; six consumers probed; section "For services: the calls that replace
  the placeholders"; landed 19:26:45 by the coordinator with
  `target/land_b2.sh`, who also runs the in-place set.
