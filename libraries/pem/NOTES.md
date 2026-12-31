# pem

Strict PEM (RFC 7468) with a private strict base64 codec, a minimal strict DER
TLV reader, and the key structures the Niue services load: Ed25519 SPKI and
PKCS#8 (RFC 8410), P-256 SPKI (RFC 5480), PKCS#8 and SEC1 `ECPrivateKey`
(RFC 5915). Makoto 0.2, `makoto-linear/4`, no capabilities, allocation-free:
raw key bytes go into caller buffers. One dependency, `../zeroize` (ready
list), used to wipe the private-key DER buffers.

## Status

Frozen toolchain `K=/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu`.
Each command is one line, run from anywhere:

| Check | Command | Result (2026-12-19) |
| --- | --- | --- |
| proofs | `cd /Users/takemiyamakoto/soramitsudev/makoto/libraries/pem && XDG_CACHE_HOME=$PWD/target/xdg-cache /Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu --package . check` | passed: 1027 obligations, 0 open; 44 functions, 4 spec functions, 0 lemmas, 36 examples (33 pem + 3 zeroize) |
| native tests | `cd /Users/takemiyamakoto/soramitsudev/makoto/libraries/pem && XDG_CACHE_HOME=$PWD/target/xdg-cache /Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu --package . test --native` | 36 of 36 pass in the interpreter; 36 agree natively, 0 disagree |
| conformance (below) | `compare.py` of revision `924fb0a69` with the frozen build | 451,712 records (141,959 accepted), 51 keys from `openssl genpkey`, 0 mismatches; short scalars: 15 keys (3 genpkey keys with a zero top byte, found in 667 keys; 12 chosen), 166,376 records, 856 checks against OpenSSL or the p256 0.13 rule (532 accepted), 0 disagree |
| conformance (below), self-hosted compiler | `sh libraries/pem/conformance/compare.sh [LIBRARIES]` from the repository root, 2027-01-01 | `build` and `build-checked`: 451,712 records (141,962 accepted) with 24 keys of each kind, 0 mismatches; 36 examples. The retired `compare.py` gave the same records and answers for the same keys. With the sanitizers and 4 keys of each kind: 282,872 records, 0 mismatches |
| machine code (F3) | `sh libraries/pem/conformance/check_branches.sh [LIBRARIES]` from the repository root | see "Secret handling" |

The harness build (`--package conformance build`) proves 1166 obligations
(library, zeroize and harness). The check counts include zeroize's one function
and three examples, because a package is checked with its closure. Record
counts are fixed by the seed; the accepted counts and the number of genpkey
keys searched vary a little from run to run because the OpenSSL keys are new
each time.

## Review fixes (REVIEW/crypto/REPORT.md, 2026-12-19)

- **F2 closed.** P-256 `privateKey` OCTET STRINGs of 24 to 32 bytes are
  accepted and left-padded with zeros into the 32-byte `scalar` output, exactly
  the rule of p256 0.13: elliptic-curve 0.13.8 `SecretKey::from_slice`
  (`secret_key.rs:161-172`, `MIN_SIZE = 24` at line 90) takes 32 bytes as they
  are and 24..31 bytes zero-padded, refuses every other length (so a 33-byte
  value is refused even when its first byte is zero, and a zero-padded 24..31
  value is accepted), and `from_bytes` (144-152) then requires `1..n-1`. sec1
  0.7.3 (`private_key.rs:96-117`) puts no length limit of its own on the OCTET
  STRING. The review's reproduction now prints "0 of 2 short-scalar keys
  accepted by openssl and refused by libraries/pem"
  (`cd ../REVIEW/crypto && python3.12 -B pem_short_scalar.py --driver ../../pem/conformance/target/debug/pem_vectors`).
  The minimum DER lengths in the contracts follow: `p256_private` refuses DER
  under 59 bytes (was 67), `p256_sec1` under 31 (was 39). Signatures are
  unchanged; these two `ensures` clauses are weaker than before.
- **F3 closed.** On the private-key path the base64 character values, the
  scalar range check and the key copies are free of branches on secret data
  (checked in machine code, below), the DER buffers of the `*_pem` wrappers
  are wiped on every path, and "Secret handling" says what is and is not
  constant time.
- Work done by the first agent on the lane (cut off 2026-12-18 23:15) and kept:
  the 24..32 rule in `ec_private_key`/`ec_output`, branch-free `b64_value`,
  `b64_char` and borrow-chain `scalar_in_range`, the zeroize dependency. It
  left `check` failing with 7 open obligations (the brief said 8; my baseline
  run showed 7) and the conformance reference at the old 32-byte rule. This
  agent restructured the code until it proved, updated the reference, added
  the short-scalar corpus, the examples, the machine-code check and these notes.

## Used surface in niue-payments

`rg -n 'from_ed_pem|from_ec_pem|from_pkcs8_der|BEGIN PUBLIC KEY|BEGIN PRIVATE KEY|exact_ed25519'`
over `niue-core`, `niue-core/operator-gateway`, `niue-fi-core/backend`,
`niue-fi-core/kyc-vault`:

| Rust | Where | Ported as |
| --- | --- | --- |
| `exact_ed25519_public_key_bytes` (strip `-----BEGIN PUBLIC KEY-----\n`, `\n-----END PUBLIC KEY-----\n`, STANDARD base64, canonical re-encode, 44-byte DER with the fixed SPKI prefix) | `core/src/workload_auth.rs:339`, `core/src/native_browser_allocation.rs:348`, `backend/src/workload_auth.rs:512` | `ed25519_public_pem` (accepts exactly the same texts: a 44-byte DER is one 60-character base64 line) |
| `exact_ed25519_private_key_pem` (same for `PRIVATE KEY`, 48-byte PKCS#8 v1) | `kyc-vault/src/workload_auth.rs:127`, `backend/src/workload_auth.rs:524` | `ed25519_private_pem` with `result == Ok(0)` (v1). `Ok(32)` is a PKCS#8 v2 key, which the exact check refuses: callers that mirror it must require `Ok(0)` |
| jsonwebtoken `DecodingKey::from_ed_pem` / `EncodingKey::from_ed_pem` | `core/src/main.rs:196`, `operator-gateway/src/config.rs:166-167`, `kyc-vault/src/auth.rs:62`, `kyc-vault/src/config.rs:519`, `backend/src/workload_auth.rs:307` | `ed25519_public_pem`, `ed25519_private_pem` |
| jsonwebtoken `EncodingKey::from_ec_pem` (Apple ES256 client secret; Apple `.p8` keys are PKCS#8 `PRIVATE KEY`) | `backend/src/auth.rs:3306` | `p256_private_pem` |
| p256 `SigningKey::from_pkcs8_der` (kagemusha custody keys) | `core/src/kagemusha_issuer/custody.rs:159`, `core/src/kagemusha_time_anchor/custody.rs:137` | `p256_private` |

jsonwebtoken is built with `aws_lc_rs` in all four services (their
`Cargo.toml`), so the Apple key goes through aws-lc, not p256; see the
differences below.

Added because the assignment asks for them, with no service caller today:
`p256_public`/`p256_public_pem` (only a kyc-vault test constant is a P-256
SPKI PEM), `p256_sec1`/`p256_sec1_pem`, `encode`, `encoded_len`, `read_tlv`.

Left out: PEM headers (`Proc-Type`, RFC 1421), CRLF line ends, multiple PEM
blocks in one text, PKCS#1 RSA keys, certificates, encrypted PKCS#8,
compressed P-256 points, PKCS#8 v2 for EC keys, explicit curve parameters.

## Public API (`src/pem.spec.mkt`)

| Function | What it does | Contract (proved) |
| --- | --- | --- |
| `decode(text, label, out) -> Result<usize, Error>` | strict PEM to DER | `Ok(n)`: `1 <= n <= out.len()`, `n <= text.len()`; `Err`: `out` unchanged; a text shorter than the two delimiter lines is refused |
| `encoded_len(label_len, der_len) -> usize` | length `encode` writes | `== pem_len` when encodable, else 0 |
| `encode(label, der, out) -> Result<usize, Error>` | DER to PEM, 64-character lines | `Ok(n)`: encodable and `n == pem_len(...) <= out.len()`; `Err`: unchanged; empty DER refused |
| `read_tlv(der, at, limit) -> Tlv` | one DER element | `at < start <= end <= limit`; tag is `der[at]` and not a multi-byte tag; short form gives `start == at + 2`; failure is `NO_TLV` |
| `ed25519_public(der, out)` | 32 key bytes from SPKI | `Ok(32)` only for a 44-byte DER with the fixed prefix (and then always), key bytes are `der[12..44]`, rest of `out` unchanged |
| `ed25519_private(der, seed, public)` | seed (and the v2 public key) from PKCS#8 | `Ok(0)` only for the 48-byte v1 layout (and then always), `Ok(32)` only for the 83-byte v2 layout with `[1]` public key; seed is `der[16..48]`; buffers unchanged on `Err` |
| `p256_public(der, out)` | 65-byte uncompressed point from SPKI | `Ok(65)` only for 91 bytes with the fixed prefix (and then always) |
| `p256_private(der, scalar, public)` | PKCS#8 v1 P-256 key | `Ok(0)` (no public key) or `Ok(65)`; `scalar[32..]` and `public[n..]` unchanged; buffers unchanged on `Err`; DER under 59 bytes refused |
| `p256_sec1(der, scalar, public)` | SEC1 `ECPrivateKey` | as above; DER under 31 bytes refused |
| `*_pem` wrappers | `decode` with the matching label into a 256-byte buffer, then the DER function; the private-key ones wipe the buffer | as the DER function, plus minimum text lengths |

Strict profile: LF line ends only, each base64 line 64 characters except a
final line of 1 to 64, canonical padded base64 (`=` only at the end, zero pad
bits), the expected label on both delimiter lines (label characters per
RFC 7468 `label`), no headers, nothing before `-----BEGIN` and exactly one LF
after the `-----END` line. DER: definite lengths in minimal form (1 to 4 length
bytes), single-byte tags, no trailing bytes at any level, exact algorithm
identifiers (Ed25519 OID with absent parameters; `id-ecPublicKey` with
`prime256v1`), version 0 (PKCS#8 v1) or 1 (Ed25519 PKCS#8 v2, SEC1), a P-256
`privateKey` of 24 to 32 bytes (left-padded to 32) whose value is in `1..n-1`,
an optional `[0]` that must be `prime256v1`, an optional `[1]` BIT STRING with
no unused bits holding `04 || X || Y`.

### What is proved, and what is only tested

Proved: memory and arithmetic safety everywhere, the contracts above, every
example (including a 24-byte scalar padded to 32 through `p256_private` and
`p256_sec1`, and the refusal of 23- and 33-byte scalars). Only tested
(differential run): that `decode` is the exact inverse of `encode`, that the
base64 codec equals Python's, that the raw key bytes equal `openssl pkey
-text`, the short-scalar rule against the p256 0.13 transcription, and the
precise error code of each refusal.

The contracts of `p256_private`, `p256_sec1` and the `*_pem` wrappers do not
state where the scalar and public key come from in the DER (the positions vary
with the optional fields and the scalar length); the conformance run checks
them against OpenSSL.

## Secret handling (what is and is not constant time)

"Constant time" here means: for private-key texts and DER that are accepted,
no conditional branch and no memory index depends on a secret byte; branch
outcomes and addresses are a function of the input length and of the
positions of structure bytes, which are public (the length of a key file is
visible anyway).

Constant time in that sense, checked in machine code on arm64 and x86_64
([check_branches.sh](conformance/check_branches.sh) compiles the C of the
self-hosted compiler with the release flags `-O3 -fwrapv ...` and the system
clang, each function out of line with its callees inlined. It lists every
conditional branch. It fails if `b64_value` has one, or if `b64_char` has one
besides the check of its contract (`v <= 63`), which every sextet passes. The numbers
below are from the C of the frozen `makotoc`, read by hand on 2026-12-19:
`b64_value`, `b64_char`, `scalar_in_range`, `body` and `write_body` on both
targets; `copy`, `copy_into` and `ec_output` on arm64 only, through a scan
for compares on registers loaded from memory, whose hits were all index
clamps, `public.len()` and the `ok`/`has_public` flags; the x86_64 copy loops
were only counted):

- `b64_value` (character to sextet) and `b64_char` (sextet to character):
  0 conditional branches on both targets. Classes come from wrapped-difference
  masks; clang vectorises the five range tests (SIMD on both targets).
- `write_body` (writes every decoded byte, with `sextet` and `b64_value`
  inlined): its 21 (arm64) / 28 (x86_64) branches compare only positions and
  bounds (`3q < n`, line offsets, index clamps), never a character value.
- `scalar_in_range` (the scalar against n): a borrow chain from the least
  significant byte and an OR of all bytes, no early exit. Its 5 (arm64) /
  11 (x86_64) branches are on `len`, the loop counters and the proved-in-bounds
  index clamp; the borrow and the OR compile to `cset`/`seta`/`setne`.
  The one branch on its answer is the accept/refuse decision.
- `copy`, `copy_into`, `zero_prefix`, `ec_output` (the scalar and public point
  into the caller's buffers): branches only on lengths, counters, index clamps,
  pointer overlap and the public `ok`/`has_public` flags.

The self-hosted C has more branches, because it checks contracts and loop invariants
when it runs: `scalar_in_range` has 21 on arm64 and 18 on x86_64. In that C the
conditions of `scalar_in_range`, `copy_into` and `zero_prefix` depend on positions,
lengths and counters, or compare untouched bytes of the destination with their earlier
values. `copy` also compares each byte it copied with its source. The two are equal for
every key, so the outcome is fixed. This was read in the C on 2027-01-01. The branches in the
machine code were only counted. `body`, `write_body` and `ec_output` were not read again.

Branches that look at secret characters but whose outcome is fixed for every
accepted text: `body` (the line and padding scan) compares each character with
10 (LF) and 61 (`=`) and tests one "not in the alphabet" bit computed
branch-free by `b64_value`; in an accepted text LFs and `=` sit at positions
fixed by the length and every other character is in the alphabet, so the
outcomes do not depend on the key. The CR test (13) runs only on the error
path, and the canonical-padding test reads the low bits of the last data
character, which are zero in every accepted text. A text that is refused stops
early, so the time to refuse reveals the position of the first fault; that
says nothing about an accepted key.

Not constant time, by design or not covered:

- The DER structure is parsed with early exits (`read_tlv`, `prefix`,
  `match_at`, tag and version tests). These read only tag, length, version and
  algorithm bytes and the public point, never the scalar or seed; their
  outcomes are public for a well-formed key. The scalar's length (24..32) is
  public by construction: it is in the DER length bytes.
- Refusal paths: an invalid text or DER exits at its first fault.
- Not checked in machine code: `body`'s full instruction stream beyond the
  branches above (read on both targets, but no dudect-style timing was
  measured: the load average was 180+), the public-key functions and
  `decode` itself (public data), and anything the C compiler might do after
  inlining these functions into a caller other than the ones checked. The
  check used the system clang, not the hashed release toolchain.
- Ed25519 private keys need no comparison: the seed is copied, never tested.

Wiping:

- `ed25519_private_pem`, `p256_private_pem` and `p256_sec1_pem` decode into a
  256-byte stack buffer and wipe all of it with `zeroize::bytes` (a volatile
  store loop, `mk_os_wipe`) before every return: after the DER function on
  success and on its failure, and also when decoding fails (the buffer is
  then still all zeros, because `decode_into` changes nothing on error, but it
  is wiped anyway so no path relies on that).
- The DER functions (`p256_private`, `p256_sec1`, `ed25519_private`) make no
  copy of their own: they write the key only into the caller's buffers, and
  only on success (proved: buffers unchanged on `Err`).
- Not wiped: the caller's text and DER inputs and output buffers (the caller
  owns them; wipe them with `zeroize::bytes` after use), and values the
  compiler keeps in registers or spills to the stack (the decoded sextets in
  `write_body`, the scalar bytes in `scalar_in_range`). Makoto cannot name
  those; Rust's `zeroize` has the same limit. `decode` (public keys) does not
  wipe its caller-supplied `out`.

## Conformance

```sh
sh libraries/pem/conformance/compare.sh [LIBRARIES [KEYS]]    # from the repository root
```

`LIBRARIES` is a directory with the pinned `zeroize`, by default this checkout's
`libraries`. `KEYS` is the number of keys of each kind (24). `BIN` names the
directory of the [self-hosted tools](../../toolchain/README.md) and `OPENSSL` the
`openssl` program (4.1.1 so far). `SANITIZE=1` adds AddressSanitizer and
UndefinedBehaviorSanitizer.

[compare.sh](conformance/compare.sh) builds the [driver](conformance/src/main.mkt) with
and without the companion contracts and compares every line, including error codes, with
a [reference](conformance/reference/src/main.mkt) that shares nothing with the library.
OpenSSL stays an independent peer:

- The script has the `openssl` command make new keys on every run, in a temporary
  directory that it removes: Ed25519, and P-256 as PKCS#8, as SEC1 with and without the
  point, and as SPKI. No key is stored here.
- The raw bytes come from `openssl pkey -text` and the texts from OpenSSL's writer. The
  reference must build the same DER and the same text.
- `openssl pkey` must read the same key from the encodings that the reference builds
  itself (version 2 Ed25519, PKCS#8 without the point or with the curve twice).
- A text is accepted by `decode` exactly if decoding and encoding it again gives the
  same text.

Corpus: valid keys at many buffer capacities, DER
mutations (lengths in non-minimal, indefinite and overlong forms, wrong OIDs
and look-alike algorithms, versions, trailing bytes, truncation, scalar 0 and
`n`), PEM mutations (CRLF, missing/extra LF, wrong or mismatched labels,
headers, long/short lines, bad padding, non-canonical pad bits, whitespace),
random encode/decode round trips, the `encoded_len` grid, random `read_tlv`.

Short scalars (F2), checked with OpenSSL's numbers:

- Keys: (a) keys from `openssl genpkey` whose scalar happens to start with a
  zero byte (about 1 in 256; the run generates keys until it has 3, at most 6,000,
  and prints how many it needed); (b) 12 scalars chosen with 1 to 10 leading zero bytes, for
  which OpenSSL computes the public point and writes SEC1 and PKCS#8, DER and
  PEM. OpenSSL's own 32-byte encodings must equal the ones built here.
- Forms: every `privateKey` length the scalar allows, 24..32 (accepted), plus
  the lengths p256 0.13 refuses (under 24 bytes when the scalar has 9 or 10
  zero bytes; 33 and 34 bytes with extra leading zeros), each as SEC1 and
  PKCS#8, with and without the point, DER and PEM, and at buffer capacities
  31, 32 and 40 for one length per key. `openssl pkey` must read the same
  scalar and point from every form.
- Expected answers: for accepted lengths, the scalar and point OpenSSL
  printed, laid out as the harness prints them; for the rest, a refusal. The
  same holds for 18 edge values, with the verdict of p256 0.13's
  `SecretKey::from_slice` and `from_bytes` written beside each (all-zero, 1, all-0xff at 24, 31, 32 bytes, n-1, n, 23 and 33 bytes, empty).
- DER and PEM mutations of every short form go through the ordinary comparison.
- OpenSSL 4.1 reads every length (and `pkey -text` even prints a zero or `n`
  scalar), so it is not an oracle for refusals; the run counts the encodings
  OpenSSL reads and p256 0.13 refuses.

Deliberate differences from the Rust crates:

- jsonwebtoken `from_ed_pem`/`from_ec_pem` use the lenient `pem` 3.0 crate
  (CRLF, surrounding text and headers tolerated, any line length). This port
  refuses all of that. The services' own exact checks already refuse it for
  Ed25519 workload keys; for the Apple ES256 key a PEM with CRLF or text
  around it would now be refused (owner decision below).
- Scalar length on the Apple ES256 path: jsonwebtoken uses aws-lc
  (`aws-lc-sys` 0.47.0 `crypto/ec_extra/ec_asn1.c:97-100`, "accept any length",
  `BN_bin2bn`), as OpenSSL does. This port applies p256 0.13's 24..32 rule to
  both callers, so a scalar written in under 24 bytes (a random key has 9
  leading zero bytes with probability 2^-72) or in 33 or more bytes with
  leading zeros is refused where aws-lc would read it. For the kagemusha
  custody keys (p256 0.13) the rule is the same.
- p256 0.13 does not look at the SEC1 `[0]` parameters (`secret_key.rs:351`,
  "TODO(tarcieri): validate `sec1_private_key.params`?"); this port refuses a
  `[0]` that is not `prime256v1` (aws-lc refuses a mismatch too).
- p256 `from_pkcs8_der` also checks that the public key, when present, matches
  the scalar, and that the point is on the curve. Neither is done here (no
  field arithmetic in this library); the signature library that consumes the
  key must do it. In particular a `privateKey` truncated to 24..31 bytes from a
  scalar whose top bytes were not zero gives a different scalar, which p256
  refuses only through that public-key check.

## Checker and compiler limits met (with minimal reproductions)

Items 1 to 7 were reproduced in a scratch package under `pem/target/exp`
(since removed) by the first agent. Items 8 and 9 were met in this library on
2026-12-19 and are reproduced by the inherited code shape described (the
baseline log is not kept; the shapes are small enough to restate).

1. `Result` postconditions: `unwrap_spec(result)` in an implication
   antecedent is not refuted at returns of other values.
   `ensures is_ok(result) && unwrap_spec(result) == 0 ==> P` stays open at a
   `return Ok(32)`. Work-around: state facts in consequents
   (`is_ok(result) ==> unwrap_spec(result) == 0 || unwrap_spec(result) == 32`)
   and split cases on inputs (`der.len() == 48`).
2. `forall |i in unwrap_spec(result)..n|` fails ("unsupported nested
   quantifier") when the payload comes from a struct field premise; works with
   a literal payload (`Ok(0)`, `Ok(65)`).
3. In large functions even `is_ok(result) ==> ...` clauses failed at `Err`
   returns ("unsupported conditional expression"). Work-around used throughout:
   a private helper returning a `#[derive(Copy)]` struct (`Done { ok, error, n }`)
   with contracts over its fields, and a thin public wrapper
   `let d = helper(...); if !d.ok { return Err(d.error); } Ok(d.n)`.
4. A helper returning a struct built by another function (`return ec_fail(e)`)
   needs `ensures !result.ok` on that function: calls are modular.
5. An index in an `ensures` needs its bound inside the same clause
   (`at as int + 2 <= der.len() && der[at + 1] < 128 ==> ...`).
6. Arrays are limited to 65,535 elements (E0403), and a `&mut` call must be a
   statement or a whole `let`/assignment right-hand side (E0655), so
   `if !read_into(&mut b, n)` must be written `let ok: bool = read_into(...)`.
7. `let d: &[u8] = &data[0..n];` is refused (E0212, local reference bindings);
   pass `&data[0..n]` directly as an argument.
8. A `Result` assigned in a branch and returned afterwards loses its facts:
   `let mut r: Result<usize, Error> = Err(d.error); if d.ok { r = f(...); } r`
   left `is_ok(result) ==> ...` open ("unsupported conditional expression
   [K0207]") and `text.len() < 59 ==> is_err(result)` open ("native proof
   limit: number of branches"). Return early instead:
   `if !d.ok { ...; return Err(d.error); } let r = f(...); ...; r`.
9. A function with about twenty early returns lost the facts of its first
   checks at the final return: `ec_private_key`'s
   `result.ok ==> 24 <= result.scalar_len <= 32 && ...` stayed open with
   "native proof limit: one-layer recursive equations [K0207]" once the
   optional-field parsing followed the scalar checks in the same body.
   Moving the optional fields into a helper (`ec_tail`, returning a small
   `Tail` struct with one `ensures`) proved it.

## Decisions for the owner

- Apple ES256 key: adopting this port makes `APPLE_PRIVATE_KEY_PEM` strict
  (LF only, 64-character lines, nothing around the block). Apple's downloaded
  `.p8` files are in that form; a key pasted with CRLF would be refused.
- Apple ES256 key: scalars outside 24..32 bytes, which aws-lc reads, are
  refused (p256 0.13's rule; see the differences). Accepting any length with
  leading zeros would need a decision on the upper bound.
- Ed25519 PKCS#8 v2 (`Ok(32)`) is accepted by `ed25519_private` because
  ring's `Ed25519KeyPair::generate_pkcs8` writes it (the gateway tests use it); the vault and backend exact checks refuse
  it. Keep the `== Ok(0)` check at those call sites, or decide to accept v2.

## Requests to other lanes

None. Dependants (`jsonwebtoken`, the services) need nothing new: the
signatures are unchanged and `zeroize` is on the ready list. A dependant that
relied on `p256_private` refusing DER under 67 bytes (or `p256_sec1` under 39)
now gets 59 and 31.
