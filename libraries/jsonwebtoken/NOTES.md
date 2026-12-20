# jsonwebtoken (Makoto): notes

Status (2026-12-19 15:15 JST): **DONE** for everything in `src/`, pending
the coordinator's re-run; one change is **staged, not landed**: "Decode's Ok
by construction", which moves public functions and seals `Decoded` (section
"Renames and signature changes"). It passes check, native tests,
conformance, the bypass tests and the machine-code check in
`target/stage/jsonwebtoken`, **but must not land as it stands**: it adds
three Core types, and with it fi_core's native tests and two of its drivers
stop at C0712 on the frozen compiler (section "Consumer probes of the
staged copy", which also proposes a type-neutral version). p256's
machine-code check on the ES256 signing driver passes. Taken over on
2026-12-19 from a lane cut off on 2026-12-18 at about 23:15.

Reference: jsonwebtoken **10.4.0**, features `use_pem` and `aws_lc_rs`
(every service `Cargo.lock` locks 10.4.0 with aws-lc-rs 1.18.2 or 1.19.0 and
aws-lc-sys 0.46.0; the `Cargo.toml` files ask for "10.3"). Source read under
`~/.cargo/registry/src/*/jsonwebtoken-10.4.0` and the aws-lc-rs/aws-lc-sys
sources next to it.

## Renames and signature changes

**Staged 2026-12-19 13:00-13:35 in `target/stage/jsonwebtoken`, not landed
(waiting for the coordinator to warn consumers).**

| Old (in `src/` now) | New (staged) |
|---|---|
| `jwt_verify::ed_key_canonical(key: &[u8]) -> bool` | `jwt_sig::ed_key_canonical(key: &[u8]) -> bool` (moved; signature, contract and examples unchanged) |
| `jwt_verify::verify_eddsa(key, message, signature: &[u8]) -> bool` | `jwt_sig::verify_eddsa(..)` (moved, unchanged) |
| `jwt_verify::verify_es256(key, message, signature: &[u8]) -> bool` | `jwt_sig::verify_es256(..)` (moved, unchanged) |
| `jwt_verify::verify_rs256(n, e, message, signature: &[u8]) -> bool` | `jwt_sig::verify_rs256(..)` (moved, unchanged) |
| `jwt_verify::verify_signature(alg: u8, family: u8, key, exponent, message, signature: &[u8]) -> bool` | `jwt_sig::verify_signature(..)` (moved, unchanged) |
| `pub struct jwt_verify::Decoded { 15 pub fields }` | the same 15 pub fields plus a private `sealed: bool`. Reading the fields is unchanged; a `Decoded { .. }` literal outside `jwt_verify` no longer compiles (E0333 with `sealed`, E0506 without) |
| — | new module `jwt_sig` (in `modules` before `jwt_verify`): `pub struct Verified` (private fields), `verified(alg, family, key, exponent, message, signature) -> Verified`, `refused(code: u8) -> Verified`, `code_of(s) -> u8`, `alg_of(s) -> u8`, spec `verified_code`, `verified_alg`, `verified_family`, `verified_message_len` |
| — | in `jwt_claims`: `pub struct Passed` (private fields), `passed(data, v, iss, aud, sub, now) -> Passed`, `refused(code: u8) -> Passed`, `code_of(p) -> u8`, `fields(p) -> PassedFields`, `pub struct PassedFields` (pub fields), spec `passed_code`, `passed_len`, `passed_exp_state`, `passed_exp`, `passed_nbf_state`, `passed_nbf`, `passed_sub_state`, `passed_iss_state`, `passed_aud_state`, `passed_required`, `passed_exp_ok`, `passed_nbf_ok`, `passed_aud_ok` |

Unchanged: `jwt_verify::decode` (signature and contract; its doc comment
gained two sentences), `decode_header`, `segment`, `position`,
`first_other_family`, `HeaderOnly`, every other module's public API.
Consumers: at 12:45 no service package under `niue-makoto/services` and no
other library calls a moved function or builds a `Decoded`; the conformance
driver calls only `decode` and `decode_header`.

Landing, in one step from `libraries/jsonwebtoken` (the staged `src/` holds
every source file; those not listed above are identical to `src/`):

```
cp target/stage/jsonwebtoken/Kamotsu.toml Kamotsu.toml && cp target/stage/jsonwebtoken/src/*.mkt src/ && cp target/stage/jsonwebtoken/conformance/bypass.py conformance/bypass.py
```

then the check below. To undo: `rm src/jwt_sig.mkt src/jwt_sig.spec.mkt`
and copy back `target/pre-witness/{Kamotsu.toml,jwt_verify.mkt,jwt_verify.spec.mkt,jwt_claims.mkt,jwt_claims.spec.mkt}`
(the sources as they are in `src/` now).

**Not to be landed as staged (consumer probes, 2026-12-19 14:14-15:15):**
the staged copy has three more Core types than `src/` (`jwt_sig::Verified`,
`jwt_claims::Passed`, `jwt_claims::PassedFields`; `SegmentStep` replaces
`PayloadStep`), so every consumer's type numbering past `jwt_*` moves by
three, and `fi_core`, whose native tests build on the frozen compiler with
`src/`, stops at C0712 with the staged copy (section "Consumer probes of
the staged copy"). A type-neutral version (the same design with no net new
type) is proposed there; it is not built.

**Landed 2026-12-19 about 12:15, contracts only, no signature changed**
(section "Writers leave `out` unchanged on refusal"): `jwt_header::put_string`,
`write_new`, `jwt_encode::signing_input`, `encode_eddsa`, `encode_es256`
gained clauses; none lost one. New public spec functions
`jwt_header::esc_size`, `esc_rest`.

## Commands (run from `libraries/jsonwebtoken`)

`K=/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu`

| What | Command | Last result on `src/` (2026-12-19) | Last result on the staged copy |
|---|---|---|---|
| check | `XDG_CACHE_HOME=$PWD/target/xdg-cache $K --package . check` | 12:37: passed, 10020 obligations, 560 functions, 120 spec functions, 18 lemmas, 548 examples (whole closure), nothing open | 13:25: passed, 10117 obligations, 569 functions, 137 spec functions, 18 lemmas, 570 examples, nothing open |
| native tests | `XDG_CACHE_HOME=$PWD/target/xdg-cache $K --package . test --native` | 13:31: 571 agree with the interpreter, 0 disagree, 0 not run; `grep -c differs` on the log: 0 | 13:29: 593 agree, 0 disagree, 0 not run; `differs`: 0 |
| conformance | `/opt/homebrew/bin/python3.12 conformance/compare.py --kamotsu $K` | 13:32-13:40: PASS, 8073 records (4709 through `decode`), every category matches (N 784 of 784); OpenSSL cross-check 1631 agree, 0 disagree, 18 skipped, 1 known difference; 620 OpenSSL signatures; 449 s on the loaded machine | 13:50-14:00: PASS, 8073 records (4709 through `decode`), every category matches (N 784 of 784); OpenSSL 1628 agree, 0 disagree, 18 skipped, 1 known difference; 578 s |
| bypass tests | `/opt/homebrew/bin/python3.12 -B conformance/bypass.py --kamotsu $K` (`--cache DIR` for another witness store, `--only a,b` for some cases) | (the file lands with the change) | 14:36-14:38 (private copy of the store): all 17 refusal cases refused as expected (16 with exactly one error; `service_contract_pub` with O0913, then O0914 and K0208), the control and `service_contract` pass, the call sites are as listed, `decode`'s order and arguments as expected; 122 s |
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
| fi_bank `pending_token(purpose)` | session token: `decode::<Value>` under `Validation::new(EdDSA)` (backend auth.rs 122) | `jwt_verify::decode(.., FAMILY_ED, &key, &[], &[EDDSA], jwt_claims::new_validation(), &[], &[], &[], now)` |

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

In `src/` (landed), not stated by any contract: that `Ok` means the
signature verified, and that the `iss`, `aud` (membership) and `sub` checks
passed. `check_signature` states only its result codes and the verifiers
state lengths, the canonical Ed key, the family and the algorithm, not the
cryptographic verdict (which comes from ed25519_dalek, p256 and rsa);
`validate`'s contract gives the outcome lists for the comparisons (section
"Required claims and expected values") but not membership itself.

The staged change makes both true by construction, section "Decode's Ok by
construction".

## Decode's Ok by construction (staged, not landed)

- `jwt_sig::Verified` and `jwt_claims::Passed` are decision records with
  private fields, so no other module can build one, change a field or read
  one directly (E0333). `Verified` is built only in `jwt_sig::verified`
  (code `OK` only when `verify_signature` returned true; the record carries
  the algorithm, family and message length) and `jwt_sig::refused` (code
  never `OK`, by its contract). `Passed` is built only in `jwt_claims::accept`
  (code `OK` only when `validate` returned `OK`; the record carries the
  claims length and the accepted states and values), called only by
  `jwt_claims::passed` after parsing and viewing, and `jwt_claims::refused`
  (never `OK`).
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

## For services: stating "Ok means the signature verified" (staged change)

Once the staged change lands, "`decode` returned `Ok(d)`, so the signature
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
revision and digest: `target/consumers/<variant>/<name>/record.txt`; logs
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

Proposal for landing (not built): make the change type-neutral, so that no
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
- **fi_core** (through the coordinator): with the staged jsonwebtoken as
  it stands, `test --native` of `services/fi_core` and `build` of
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
