# webauthn (Makoto): notes

This package is the parsing and policy half of WebAuthn for the Niue Pay port. It covers:
- authenticator data and COSE credential keys;
- attestation objects;
- ceremony flags and the signature counter;
- the signed message;
- the clientDataJSON member checks.

Two parts are left to the caller:
- Signature verification belongs to another lane. The caller computes
  `verify_es256(public key, signed message, signature)` or `verify_ed25519(..)` and passes
  the verdict to `verify_assertion`.
- The JSON parse of clientDataJSON. `check_client_data` takes the spans of member values
  that are already unescaped.

The CBOR comes from `../ciborium` (module `cbor`). The package allocates nothing.

It replaces two Rust verifiers, and they differ:
- gateway: `niue-core/operator-gateway/src/webauthn.rs` (operator security keys);
- backend: `niue-fi-core/backend/src/auth.rs` (FI Core passkeys, with `ciborium` 0.2.2).

Every point where they differ is a field of `Policy` or `ClientPolicy`. Four constructors
build the exact configurations:
- `gateway_policy()`;
- `backend_policy(require_uv, allow_es256, allow_ed25519)`;
- `gateway_client_policy()`;
- `backend_client_policy()`.

Nothing is merged silently.

## Status

Done for this lane. On 2026-12-18 the package checks with nothing open, its native tests
agree with the interpreter, and the conformance comparison has no decision mismatches and
no reason differences. The commands and results are under "Verification".

## API

Module `webauthn`:
- Types:
  - `Error`: Cbor, Attestation, TooShort, AttestedFlag, CredentialId, CoseKey, Algorithm,
    Extensions, Trailing, RpIdHash, UserPresence, UserVerification, Backup, Signature,
    Counter, Space.
  - `Policy` (fields below).
  - `AuthData { flags, sign_count, attested, aaguid, id_start, key_start, key_end, end }`.
    The credential id is `[id_start, key_start)`, the COSE key `[key_start, key_end)` and
    the extensions `[key_end, end)`.
  - `CoseKey { alg, x_start, x_end, y_start, y_end }`.
  - `Attestation { fmt_start, fmt_end, statement_start, statement_end, auth_start, auth_end }`.
  - `Registration { flags, sign_count, id_start, id_end, alg, x_start, x_end, y_start, y_end }`.
- Constants: `FLAG_*`, `ALG_ES256`, `ALG_EDDSA`.
- Spec functions: `flags_accepted`, `attested_flag`, `counter_accepted`, `be32`.
- `gateway_policy()`, `backend_policy(..)`.
- `flags_ok(flags, p)` is exact. `check_flags(flags, p) -> Result<u8, Error>` is exact and
  gives the reason. `counter_ok(stored, count, zero_exempt)` is exact.
- `rp_id_hash_ok(data, start, end, expected)`.
- `auth_data(data, start, end, registration, p) -> Result<AuthData, Error>`. For a
  registration it also decodes the COSE key, as both verifiers do inside their parse.
- `cose_key(data, start, end, p) -> Result<CoseKey, Error>`: ES256 (P-256 `x`, `y`) or
  EdDSA (Ed25519 `x`).
- `public_key(data, k, out)` writes the bytes a verifier takes: `0x04 ‖ x ‖ y`, or `x`.
- `stored_key_ok(alg, key)` is the gateway's `CredentialKey::from_stored` shape rule.
- `attestation(data, start, end, p) -> Result<Attestation, Error>`.
- `signed_message(data, start, end, client_hash, out)` writes authData ‖
  SHA-256(clientDataJSON). The caller supplies the hash.
- `verify_registration(data, start, end, rp_id_hash, credential_id, p)`. With
  `p.flags_first` the order is: attestation object, at least 55 bytes, rpIdHash, flags,
  authData parse with the COSE key, credential id. Otherwise the flags are checked after
  the parse.
- `verify_assertion(data, start, end, rp_id_hash, signature_valid, stored_count, p)`. The
  order is: authData, rpIdHash, flags, the caller's signature verdict, counter. It returns
  the new counter.

Module `client_data`:
- `ClientError` (Type, Challenge, Origin, CrossOrigin, TopOrigin).
- `ClientPolicy`.
- `ClientFields { kind, challenge, origin, cross_origin, top_origin }`.
- `CROSS_*`, `TYPE_CREATE`, `TYPE_GET`; spec function `b64_len`.
- `gateway_client_policy()`, `backend_client_policy()`.
- `span_is(cd, span, expected)`.
- `b64url_is(cd, span, raw)`: the span is the unpadded base64url of `raw`, which is the
  gateway's canonical `decode_b64url` rule.
- `check_client_data(cd, fields, registration, challenge, origin, p)`.
- `transport_ok(t)`, `attachment_ok(present, value)`.

## The two verifiers' accept rules

### Gateway (`webauthn.rs`)

Registration:
- Credential fields:
  - `type == "public-key"`;
  - `authenticatorAttachment` absent or `cross-platform`;
  - `id` is canonical unpadded base64url.
- clientData:
  - `type == "webauthn.create"`;
  - the challenge is canonical base64url and decodes to the expected bytes;
  - `origin` equals the relying party's origin byte for byte;
  - `crossOrigin` is absent or `false`, and `topOrigin` is absent.
- Attestation object:
  - strict exact CBOR decode: depth 8, 64 entries, non-canonical lengths accepted;
  - a map of exactly 3 entries: `fmt` text, `attStmt` a map, `authData` bytes;
  - `fmt == "none"` requires an empty statement.
- authData (`parse_authenticator_data`):
  - at least 37 bytes;
  - AT is set exactly when attested data is expected;
  - then at least 18 more bytes;
  - a credential id length of 1..=1023 that lies inside the data;
  - the COSE key, a strict CBOR prefix, decoded with `parse_cose_key`;
  - ED set requires a strict CBOR map to follow;
  - no trailing bytes.
- Then `check_ceremony_flags`: rpIdHash equal, UP, UV, and neither BE nor BS.
- Then:
  - the attested credential id equals `id`;
  - transports are in {usb, nfc, ble, smart-card, hybrid}, deduplicated.

COSE key:
- A map with labels 1, 3 and -1 present.
- Accepted forms:
  - kty 2, alg -7, crv 1, with exactly 5 entries, and -2 and -3 byte strings of 32 bytes;
  - kty 1, alg -8, crv 6, with exactly 4 entries, and -2 a 32-byte string.
- Anything else is refused.
- Keys compare by CBOR value, so a non-canonical `0x18 0x01` label is label 1.

Stored keys: ES256 needs 65 bytes starting with 0x04, and EdDSA needs 32 bytes.

Assertion:
- authData with AT clear, under the same ED and trailing rules.
- Flags as above.
- `userHandle`, if present, is canonical base64url.
- The signature is over authData ‖ SHA-256(clientData).
- The counter is accepted iff `(stored == 0 && new == 0) || new > stored`.

### Backend (`auth.rs`)

Registration:
- clientData:
  - `type == "webauthn.create"`;
  - `challenge` is a string, used as the key of the challenge store (so it must be the
    issued string);
  - `origin` is a string whose URL origin is one of the configured origins
    (`origin_allowed`);
  - there are no crossOrigin or topOrigin checks.
- Attestation object:
  - read with `ciborium::from_reader`, which ignores trailing bytes;
  - the top level is a map;
  - the first entry whose key is the text `authData` must be bytes;
  - `fmt` and `attStmt` are ignored.
- authData (`parse_webauthn_auth_data_registration`):
  - at least 55 bytes;
  - rpIdHash (401), UP, UV only when `webauthn_require_uv`, AT set;
  - a credential id length of 0..=65535 inside the data;
  - the COSE key, a `ciborium` prefix (everything after it ignored, ED ignored), decoded
    with `parse_webauthn_cose_key`;
  - no BE/BS checks.
- Then the credential id equals `rawId`.

COSE key:
- A map. kty, alg and crv are integers (first matching entry). x is bytes of any length.
- (2, -7, 1) needs y bytes of any length and ES256 allowed, giving `04 ‖ x ‖ y`.
- (1, -8, 6) needs Ed25519 allowed, giving `x`.
- Anything else is refused. Extra members are allowed.

Assertion:
- At least 37 bytes, rpIdHash, UP, and UV when required.
- AT, ED and trailing bytes are not checked.
- Signature: ES256 DER via `p256`, Ed25519 via `verify_strict`.
- The counter is refused iff `stored != 0 && new != 0 && new <= stored`. A zero is always
  accepted, and stored.

### Policy fields

`Policy`:
- `require_uv`;
- `refuse_backup`;
- `check_attested_flag`;
- `min_credential_id` and `max_credential_id`;
- `strict_tail` (ED map, then end of data);
- `cose_exact`;
- `allow_es256` and `allow_ed25519`;
- `attestation_exact`;
- `counter_zero_exempt`;
- `flags_first` (the backend's registration order);
- `cbor` (decoder limits: gateway depth 8 and 64 entries; backend 16 and 256).

`ClientPolicy`: `challenge_b64`, `origin_exact`, `check_cross_origin`, `check_top_origin`.

## Deviations and gaps against the Rust code

- Backend CBOR: the backend's attestation object and COSE key are decoded with the strict
  `ciborium` (Makoto) subset at depth 16 and 256 entries, not with the lenient crate. Tags,
  floats, `undefined`, indefinite lengths and duplicate keys are refused where the crate
  accepted them (owner decision below).
- Backend origin: `origin_allowed` (URL parse and origin tuple against the configured
  list) is not implemented here. With `origin_exact == false` the member only has to be
  present, and the caller must apply the origin rule.
- The caller's jobs:
  - the JSON parse of clientDataJSON;
  - base64url decoding of the credential fields;
  - `type == "public-key"`, `userHandle`, transport deduplication;
  - the challenge store.
- Reasons are the library's own `Error` values. Mapping them to the Rust messages and HTTP
  statuses (for example the backend's 401 for an rpIdHash mismatch) is the caller's job.
  The order of checks follows each verifier, so the first failing check is the one the
  Rust code would report.
- A registration decodes the COSE key twice:
  - once inside `auth_data`, in the verifiers' order;
  - once in `verify_registration`, to return it.
  Keys are under 100 bytes.
- Result types are flat, with scalar fields only. Nested spans in results and a
  `Vec`-returning `signed_message_vec` were written first. Their postconditions did not
  prove ("unsupported record or enum expression"), so they were replaced. The vector form
  was dropped: use `signed_message` with a caller buffer.

## What is proved

`kamotsu check` proves every obligation natively (makoto-linear/4). Nothing is assumed:
no `assume`, `axiom` or lemma.

Everywhere:
- Memory and arithmetic safety, and loop termination.
- Every function is total. Every failure is an `Error` value.

Flag policy (exact):
- `flags_ok(flags, p) == flags_accepted(flags, p)`.
- `check_flags` returns `Ok(flags)` iff `flags_accepted`.
- `counter_ok == counter_accepted` for both counter rules.

`auth_data`:
- On success:
  - `end <= data.len()`;
  - the window is at least 37 bytes, and `start + 37 <= a.end <= end`;
  - `a.end == end` under `strict_tail`.
- `flags` is byte 32 and `sign_count` is `be32` of bytes 33..37.
- `attested == registration`. AT is set for a registration, and clear for an assertion
  under `check_attested_flag`.
- The parts are ordered:
  `aaguid == start + 37 <= id_start <= key_start <= key_end <= end`.
- With attested data:
  - `id_start == start + 55`;
  - a non-empty key;
  - the id length lies within the policy bounds.
- Without it, the parts are empty at `start + 37`.
- Inputs shorter than 37 bytes are refused.

`cose_key`:
- On success `alg` is -7 or -8 and allowed by the policy.
- `start < x_start <= x_end <= end`, and the same holds for y. y is empty for EdDSA.
- Under `cose_exact` the coordinates are 32 bytes.

`public_key`:
- The output length is unchanged.
- The result length is `x` for EdDSA, and `1 + x + y` for ES256.
- Any other `alg` is refused.

`stored_key_ok` is exact.

`attestation`: on success `start < auth_start <= auth_end <= end <= data.len()`.

`signed_message`: on success the output starts with `data[start..end)` followed by the 32
hash bytes, element by element, and the length is `end - start + 32`.

`verify_registration`:
- On success:
  - `flags_accepted(flags, p)` and AT set;
  - `id_start <= id_end <= data.len()`, and the id length equals `credential_id.len()`;
  - `alg` is -7 or -8.
- An rpIdHash that is not 32 bytes is refused.

`verify_assertion`:
- On success:
  - `signature_valid`;
  - the window is at least 37 bytes;
  - `flags_accepted(byte 32, p)`;
  - the count is `be32` of bytes 33..37;
  - `counter_accepted(stored, count, p.counter_zero_exempt)`.
- `!signature_valid` is refused, and so is an rpIdHash that is not 32 bytes.

`client_data`:
- `span_is`: a true result implies the span lies in `cd` and equals `expected` byte for
  byte; a length mismatch implies false.
- `b64url_is`: a true result implies the span length is `b64_len(raw.len())`.
- `check_client_data`: on success `type`, `challenge` and `origin` are present, and
  `crossOrigin` and `topOrigin` follow the policy. A missing `type` is refused.
- `transport_ok` and `attachment_ok`: the length facts.

Examples: 44 `example`s (29 in `webauthn`, 15 in `client_data`), at least one positive and
one negative for every `pub fn`. 85 examples run in the test, counting ciborium's 41. The
known answers include a backend registration (flags 0x45, Ed25519, `verify_registration`)
and a gateway assertion.

## Conformance

```sh
sh libraries/webauthn/conformance/compare.sh    # from the repository root
```

`BIN` names the directory of the [self-hosted tools](../../toolchain/README.md) and
`SANITIZE=1` adds AddressSanitizer and UndefinedBehaviorSanitizer.

The [reference](conformance/reference/src/rules.mkt) implements both verifiers from the Rust
code and shares nothing with the library. It decodes CBOR with the
[model](../ciborium/conformance/model/src/cbor_model.mkt) that the ciborium comparison uses.
[compare.sh](conformance/compare.sh) builds the [driver](conformance/src/main.mkt) with and
without the companion contracts and compares every line: decisions, outputs and refusal
reasons. The digests in the script are those of the Python reference that this one replaced
(`reference.py` and `compare.py` in this directory at revision `924fb0a69`, seed 20261218,
`--count 3000`).

Known answers come from two sources:
- Every vector of the 8 unit tests in `webauthn.rs`, with the expected outcomes written
  down from the Rust assertions. Test 7, the strict CBOR test, runs in the ciborium harness.
- The backend's WebAuthn vectors from `main_tests.rs`.

The reference fails if it disagrees with one of these 63 answers. Of the 51,262 records it
accepts 12,924. (The Python script printed 12,977 for the same answers, because it also
counted 53 signed messages whose hexadecimal form begins with 1.)

Records by group:

| Group | Records |
| --- | --- |
| Gateway known answers (`gw`) | 46 |
| Backend known answers (`be`) | 17 |
| corpus-registration (gateway and 4 backend policies) | 15000 |
| corpus-assertion | 15000 |
| auth-data positions | 12000 |
| flags (every byte under each policy) | 1280 |
| counter | 216 |
| stored keys | 252 |
| client | 1500 |
| transport | 15 |
| attachment | 6 |
| b64url | 5180 |
| signed-message | 750 |

The frozen Rust compiler's build matched all of them on 2026-12-18. It also matched a second
corpus of 100,692 records (seed 7, `--count 6000`). `compare.sh` runs only the default corpus
above, not that second one.

## Verification

    K=target/head-d5d61bd/kamotsu
    $K --package libraries/webauthn check
        Kamotsu  check passed: 90 functions, 12 spec functions, 0 lemmas, 85 examples
    $K --package libraries/webauthn test --native
        Interpreter  85 of 85 tests and examples passed
        Native  85 agree with the interpreter, 0 disagree, 0 not run natively

## Checker limits met

See `../ciborium/NOTES.md` for the general ones. Specific to this package:
- `for i in 0..32` gives `i` the type i32 (E0503 against `usize`). Bind the bound to a
  `usize` first.
- Names imported in a module's `.spec.mkt` are in scope in its `.mkt`. Importing them again
  is E0331.
- A spec function `(flags / mask) % 2` with a variable divisor leaves a division-by-zero
  well-formedness obligation. Write the flags with constant divisors (`flags_accepted`,
  `attested_flag`).
- `result == (... && forall ..)`, an equivalence with a quantifier, fails with "unsupported
  nested quantifier". `result ==> ..` proves (`span_is`, `rp_id_hash_ok`).
- These all failed with "unsupported record or enum expression" or "no bounded linear
  refutation":
  - results whose struct fields are structs (`Span`);
  - examples comparing such results;
  - a postcondition over a `Vec` built with `vec_extend_from_slice`.
  Flat scalar fields prove.
- A function with several `Result`-valued calls and compound guards failed at its final
  return, although the facts were all present (`members`, `accept`, `verify_assertion`).
  These helped:
  - split postconditions into several clauses;
  - pass scalars rather than whole structs;
  - re-check bounds at runtime just before the return;
  - move the tail into a helper with a precondition (`counted`, `plain`, `attested`,
    `eddsa`, `es256`, `with_y`).
- `let s: &[u8] = &buf[a..b];` is refused in 0.2 (E0212). The driver passes slice
  expressions straight to calls.

## Owner decisions

- Backend CBOR strictness and limits (depth 16, 256 entries); see above.
- The backend's origin comparison stays with the caller.
- Error reasons are the library's own enumeration, and the caller maps them to the Rust
  messages and statuses.
