# Independent security review: Makoto crypto and codec libraries

Date: 2026-12-18. Reviewer: an independent agent, working read-only on the libraries.
Scope (under `makoto/libraries/`): p256, rsa, hmac, sha2, subtle, zeroize, getrandom,
base64, hex, pem, data_encoding, uuid.

All probes are under `libraries/REVIEW/crypto/`. Commands assume
`cd /Users/takemiyamakoto/soramitsudev/makoto/libraries/REVIEW/crypto` and
`PY=/opt/homebrew/bin/python3.12`. The Makoto packages use the frozen toolchain
`K=/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu` with their
own witness cache (`XDG_CACHE_HOME=REVIEW/crypto/.xdg-cache`). Nothing was edited
under the libraries or niue-payments. No git commands, no downloads, no `cargo build`.

## Findings

| # | Severity | Library | Where | Finding | Reproduction |
| --- | --- | --- | --- | --- | --- |
| F1 | medium | p256 | `p256/src/p256.mkt:1119-1120, 1126`; claim at `p256/NOTES.md:39, 243-244` | RFC 6979 nonces, and so the signatures, differ from p256 0.13 (the version the services pin) for every digest ≥ n. The notes say they are equal "byte for byte". | `$PY p256_rfc6979_vs_p256_0_13.py --driver p256_probe/target/debug/review_p256_probe` |
| F2 | low | pem | `pem/src/pem.mkt:646` (also `NOTES.md:65`, missing from the list at `NOTES.md:103-113`) | P-256 PKCS#8 and SEC1 private keys whose `privateKey` OCTET STRING is under 32 bytes are refused. p256 0.13 (24 to 31 bytes, padded with zeros) and aws-lc/OpenSSL accept them. The difference is not in the notes' list of differences from the Rust crates. | `$PY pem_short_scalar.py --driver ../../pem/conformance/target/debug/pem_vectors` |
| F3 | low | pem | `pem/src/pem.mkt:123-142` (`b64_value`), `587-614` (`scalar_in_range`), `766-798` (256-byte `der` buffers in the `*_pem` wrappers) | Private-key decoding branches on secret data: on each base64 character of the key text, and in the comparison of the scalar with n. The DER copy of the private key is left on the stack. The notes say nothing about either. AGENTS.md says: "Compare secrets in constant time and document where that is not provided". | `sh asm/check_branches.sh` (section "pem"): `b64_value` has 3 branches on the character class (x86_64), and `scalar_in_range` branches on the secret `decided` flag (both targets) |

No forgery, no bypass, and no wrong verification verdict was found in any library.
The proofs I re-ran (below) all pass.

### F1: p256 RFC 6979 is not p256 0.13's RFC 6979 (medium)

**What the code does.** `rfc6979_core` (p256.mkt:1119-1120) computes
`h1 = reduce_once(load_be(digest), N)` and feeds `int2octets(x) || h1` into
HMAC-DRBG. That is RFC 6979 §3.2 exactly: `bits2octets(H(m))`, reduced mod q.

**What p256 0.13.2 does.** The services use p256 0.13.2: `niue-core` and
`niue-fi-core-api` in both Cargo.lock files. p256 0.14 is pulled in only by the
iroha crates. In p256 0.13.2:
- `SigningKey::sign_prehash` is `ecdsa-0.16.9/src/signing.rs:158-163`:
  `let z = bits2field::<C>(prehash)?;` truncates or pads without reducing, then calls
  `try_sign_prehashed_rfc6979(&z, &[])`.
- That calls `hazmat.rs:96-111`: `rfc6979::generate_k(x, n, z, ad)`.
- In rfc6979 0.4.0 (`lib.rs:65-86`), `generate_k` calls `HmacDrbg::new(x, h, data)`
  with `h` as given.

So for a digest h ≥ n, p256 0.13 seeds the DRBG with h itself, while this port seeds
it with h − n. rfc6979 0.6 (ecdsa 0.17 / p256 0.14) reduces, as this port does.

**Why the authors' tests miss it.** `p256/conformance/p256_ref.py:198` makes the
same choice (`h1 = (digest % N)`). The "rfc6979/nonce-edge" cases for digests n and
ff..ff (compare.py:239-241) therefore compare the port with itself.

**Reproduction.** `$PY p256_rfc6979_vs_p256_0_13.py --driver <driver>`. It works
with the review driver `p256_probe/target/debug/review_p256_probe` or with
`../../p256/conformance/target/debug/p256_conformance`. The key is the RFC 6979
A.2.5 key.
- For digests 0 and n − 1, the port's signature equals the p256 0.13 model.
- For digests n, n + 1, n + 0x1234567 and 2²⁵⁶ − 1, the port's k equals strict RFC
  6979, and its r‖s differs from the p256 0.13 model. Output: "4 of 6 digests give a
  signature that differs from p256 0.13".
- Both signatures in each pair verify.

The p256 0.13 model in `ec_ref.py`, `nonce_rfc6979_crate_0_4`, is the rfc6979 0.4.0
DRBG transcribed from the crate source. It agrees with the strict model for every
digest below n.

**Impact.**
- Not a security bug. Both outputs are valid signatures. The port's nonce for h is
  p256 0.13's nonce for h − n, which has the same z mod n, so it produces the same
  signature. No two different z ever share a k across the two implementations.
- What is false is the documented equivalence: NOTES:39
  "= p256 0.13 `SigningKey::sign_prehash`" and NOTES:243-244 "RFC 6979 signatures
  equal p256 0.13's byte for byte".
- All current call sites hash a message first (CloudKit `sign_headers`, kagemusha
  `try_sign`). For those, a difference needs SHA-256(m) ≥ n, with probability about
  2⁻³². Any caller of `sign_prehashed_rfc6979` or `rfc6979_nonce` with a
  caller-chosen 32-byte prehash will diverge whenever the prehash is ≥ n.
- A golden-vector or cross-implementation test that relies on the notes' claim would
  fail.

**Smallest fix.** Pick one:
- (a) Make the code match the claim. In `rfc6979_core`, copy the digest bytes
  unreduced into `msg[65..97]` (`for i in 0..32 { msg[65 + i] = digest[i]; }`) and
  drop `h1` and `store_be(h1, ...)`. Make the same change in
  `conformance/p256_ref.py:198`. RFC 6979 A.2.5 still passes, because those digests
  are below n.
- (b) Keep strict RFC 6979 and correct NOTES:39 and 243-244 to "strict RFC 6979 (=
  p256 0.14 / rfc6979 0.6); differs from p256 0.13 when the digest ≥ n". Then add
  the 0.4.0 model to the conformance run so that the difference is pinned.

### F2: pem refuses short P-256 private scalars that the Rust crates accept (low)

**What the code does.** `pem.mkt:646` refuses unless the `privateKey` OCTET STRING
is exactly 32 bytes: `if pk.end - pk.start != 32 || !scalar_in_range(...)`. The
notes state the profile ("a 32-byte P-256 scalar", NOTES:65). Their list of
"Deliberate differences from the Rust crates" (NOTES:103-113) does not mention it.

**What the Rust crates do.**
- p256 0.13 `SigningKey::from_pkcs8_der` / `from_sec1_der` reach
  elliptic-curve 0.13.8 `SecretKey::from_slice` (`secret_key.rs:161-172`, called at
  line 349). It left-pads any length from `MIN_SIZE` = 24 to 31 bytes: "Byte slices
  shorter than the field size are handled by zero padding the input".
- `jsonwebtoken::EncodingKey::from_ec_pem`, via aws-lc, and OpenSSL accept them too.

These keys exist because older OpenSSL releases wrote the scalar with `BN_bn2bin` and
dropped leading zero bytes, so about 1 key in 256 came out short. RFC 5915 does
require the fixed length, which is why this is low and not high.

**Affected callers.** The kagemusha custody keys (`p256_private`) and the Apple ES256
key (`p256_private_pem`). Keys that the Rust services load today would be refused
after the port.

**Reproduction.** `$PY pem_short_scalar.py --driver ../../pem/conformance/target/debug/pem_vectors`.
- It builds one key, whose scalar has a zero top byte, as SEC1 and as PKCS#8, each
  with a 32-byte and a 31-byte `privateKey`.
- `openssl pkey` accepts all four and prints the same private scalar.
- `pem::p256_sec1` and `pem::p256_private` return `Ok(65)` for the 32-byte forms and
  `Err(Error::Key)` (driver code 12) for the 31-byte forms.
- Output: "2 of 2 short-scalar keys accepted by openssl and refused by libraries/pem".

**Smallest fix.**
- Either accept 24 to 32 bytes and left-pad into `scalar` (the outputs are
  caller-supplied 32-byte buffers, so the API does not change).
- Or keep the refusal and add it to "Deliberate differences" with an owner decision,
  as was done for CRLF.

### F3: pem private-key decoding is not constant time and does not wipe, undocumented (low)

**Branches on secret data.**
- `b64_value` (pem.mkt:123-142) decides each base64 character of the PEM body with a
  chain of `if` ranges. For `PRIVATE KEY` and `EC PRIVATE KEY` blocks, those
  characters encode the private scalar.
- `scalar_in_range` (587-614) compares the secret scalar with n using
  `if !decided { if x < y ... else if x > y ... }` and `if x != 0`. Both depend on
  secret bytes.
- The branches survive into machine code. Compiled from the release C with the
  release flags (`sh asm/check_branches.sh`, output in `asm/check_branches.out`):
  - `b64_value` on x86_64 has three conditional branches on the character class:
    `jae` after the A–Z, a–z and 0–9 range tests. This is the base64 key-decoding
    leak that Sieck et al. describe ("Util::Lookup", CHES 2021). On arm64 it
    happened to compile to `csel`.
  - `scalar_in_range`, on both targets, branches on `decided`, which is secret
    (arm64: `tst w14; b.eq`). That reveals the position of the first scalar byte
    that differs from n. For the P-256 order (first byte 0xff), that is almost
    always byte 0, so the leak is small but real.

**No wiping.** The `*_pem` wrappers (766-798) decode the whole private key DER into
`let mut der: [u8; 256]` and return without clearing it. `zeroize` exists in the same
tree.

**Why it matters.** AGENTS.md (line 87) says: "Compare secrets in constant time and
document where that is not provided". p256 documents exactly these limits for itself
(NOTES "Constant time", items 1 to 4). pem/NOTES.md says nothing. This is not a
regression from Rust, since the `pem` and `base64` crates are not constant time
either. The rule is about the documentation, and a caller reading pem's notes would
not know.

**Smallest fix.** Add a "Secret handling" paragraph to pem/NOTES.md: base64 and scalar
range checks are variable time; the stack DER copy is not wiped. Optionally:
- replace `scalar_in_range` with the borrow-chain comparison p256 already uses
  (`secret_scalar`);
- wipe `der` with `zeroize` before each return of the `*_pem` wrappers.

## Examined and found sound

### p256
- **Constants.** All 29 constants recomputed from first principles: P, N, R² mod p
  and n, Montgomery one, B in Montgomery form, N_HALF, P − N, P − 2, the square-root
  exponent, N − 2, the CIOS n′, and all 16 G_TABLE entries. 0 wrong.
  (`$PY p256_limbs.py --random 2000 --sample 8`, output in `p256_limbs.out`.)
- **Limb arithmetic.** `fe_mul`, `fe_sqr`, `fe_add`, `fe_sub` and `sc_mul` were
  transcribed mechanically from the source and run on 8878 boundary values below p
  and below n, plus random values: 300,974 evaluations, 0 wrong.
- **Point formulas.** `pt_add` and `pt_double` checked line by line against
  Renes–Costello–Batina Algorithms 4 and 6 (a = −3). Correct.
- **Verification.**
  - r, s ∈ [1, n) is enforced; z is reduced once.
  - The identity is detected through Z = 0.
  - The x(R) ≡ r (mod n) test also covers r + n < p.
  - Wycheproof `ecdsa_secp256r1_sha256_p1363` (local copy in the iroha tree, 210
    vectors) gives 0 mismatches on both the authors' driver (raw and message forms,
    420 checks) and the review driver built from current source (210 checks):
    `$PY wycheproof_p256.py --driver p256_probe/target/debug/review_p256_probe --no-msg`.
- **DER.** Strict X.690 parsing: minimal lengths, non-negative minimal INTEGERs, no
  trailing bytes, sizes 8 to 72.
  - Mutation run: 4,549 cases (2 keys × 4 r/s length shapes, including a 1-byte s
    and s = 0x80; byte sets, inserts, deletes, truncations, trailing data, long-form
    and indefinite lengths, padded or negative INTEGERs, s → n − s, r + n, swapped,
    zero, n, p, 2²⁵⁶). 0 disagreements with an independent strict parser plus
    textbook ECDSA.
  - A random sample of 64 cases was also checked against `openssl pkeyutl -verify`:
    0 differences.
  - `$PY p256_der_fuzz.py --driver p256_probe/target/debug/review_p256_probe --keys 2 --openssl-sample 60`,
    output in `p256_der_fuzz.out`.
- **Public keys.** 164 checks, 0 mismatches (`$PY p256_keys.py --driver ...`,
  output in `p256_keys.out`).
  - Covered: uncompressed and compressed forms (both parities), off-curve, y + p,
    hybrid 06/07, wrong parity, truncated or long encodings, x without a square root,
    x = 0, x = p, x = 2²⁵⁶ − 1, (x, 0), all zeros, identity 00, empty, ±G.
  - For each key, a foreign signature is rejected and the owner's signature
    verifies, in both encodings.
- **Constant time in machine code** (closes part of p256 NOTES "not established" (1)).
  - The release C (`makotoc emit-c --release`) was compiled with the release
    recipe's flags (-O3 -fwrapv ...) for arm64 and x86_64, using the system clang
    rather than the hashed toolchain clang.
  - `mul_ct`, with `lookup` and `select` inlined, has exactly one conditional branch:
    the 64-round loop counter.
  - `lookup` and `select` out of line have none.
  - `pt_add`, `pt_double`, `fe_mul` and `fe_sqr` have none.
  - The masks compile to `cset` on arm64 and to plain ALU code on x86_64. No `cmov`
    or branch depends on a secret.
  - `sh asm/check_branches.sh`.
- **RFC 6979.** For digests below n, the port matches RFC 6979 A.2.5 and the rfc6979
  0.4 model (see F1 for digests ≥ n).

### rsa
- `mont_mul` (CIOS), R² (built by doubling, then six squarings), `neg_inv`,
  `double_mod` and `sub_limbs` were read and checked.
- The EMSA-PKCS1-v1_5 comparison builds the whole expected block and compares all of
  it (`expected_byte` / `first_mismatch`). There is no parser, so neither the
  Bleichenbacher-2006 nor the BERserk shape can pass. The DigestInfo prefix is
  correct.
- **Key policy.** The same as aws-lc `is_public_component_of_rsa_key_good`, which is
  identical in aws-lc-sys 0.46.0 and 0.47.0 (the source diff is empty). Empty or
  zero-led n or e are refused, as aws-lc-rs 1.18.2 and 1.19.0
  `public_component_to_bn` refuse them. Plus the documented 2048 to 4096-bit range.
- **Differential.** `$PY rsa_all_sizes.py --driver ../../rsa/conformance/target/debug/rsa_vectors`,
  output in `rsa_all_sizes.out`: 9,564 records, 0 mismatches. It covers:
  - RSAVP1 against Python `pow` for every modulus bit length from 2040 to 4104;
    exponents 3, 65537, 2³² + 1, 2³³ − 1 and random odd values; signatures 0, 1,
    n − 1 and random;
  - extreme moduli (2^k − 1, 2^(k−1) + 1) at limb and byte boundaries;
  - e = 3 forgery shapes against real OpenSSL 2048 and 3072-bit keys: garbage after
    the digest, garbage in the padding, long-form DigestInfo, missing NULL, short
    digest, block type 2, shifted block, and Bleichenbacher cube roots with 1, 2 and
    8 bytes of 0xff. All rejected; only the correct encoding is accepted.

### hmac, sha2, subtle, zeroize, getrandom
- **Re-proof as 0.1 packages under a 0.2 root.** `linear4_root` (makoto 0.2,
  makoto-linear/4, strict verification) calls every public function of subtle, hex,
  base64, hmac and sha2 with unconstrained slices. The 0.1 packages are re-proved
  under linear/4, so slices are not assumed shorter than 2²⁶.
  - Result: "proof replay accepted all 1983 obligations (makoto-linear/4)".
  - `sh linear4_root/run_check.sh`, output in `linear4_root/check.log`.
- **hmac.** `tags_equal` is constant time in machine code. At -O3 on arm64 and
  x86_64, its only branches depend on the lengths. The byte loop compiles to vector
  `cmeq`/`sub` and a scalar `cinc`, with no early exit. Its functional RFC 2104
  contracts hold.
- **sha2.** Functionally proved against FIPS 180-4; nothing to add.
- **subtle.** `Choice` cannot be forged from outside, because field visibility is
  enforced.
- **zeroize.** `os_wipe` goes through a volatile loop (cgen emit.rs:216).
- **getrandom.** `mk_os_random` (host_io.c:746) uses arc4random_buf on macOS, and on
  Linux a getrandom loop that handles short reads and EINTR and returns −errno.
- No `assume`, `axiom`, `contract_model`, `partial fn` or trusted escape appears in
  any library in scope.

### base64, hex, data_encoding, uuid, pem (structure)
- **base64.** Strict canonical decoding in every profile. It matches jsonwebtoken
  10.4's `URL_SAFE_NO_PAD`, which requires no padding.
- **hex.** Matches hex 0.4 `decode_to_slice`.
- **data_encoding (base32) and uuid.** Read against data-encoding 2.11 and uuid 1.29.
  No discrepancy beyond what the notes list.
- **pem.** Strict PEM framing, minimal DER lengths in `read_tlv`, correct SEC1 and
  PKCS#8 structure checks.
- No unbounded or quadratic loop was found in any library.

### Observations, not findings (already documented)
- The public contracts of the rsa and p256 verifiers do not tie the result to the
  digest. An implementation that accepted every in-range signature would satisfy
  them, so only conformance protects the verdict. Both notes say the arithmetic is
  unproved. My differential runs (above) are additional evidence that the verdicts
  are right.
- p256 signing keeps secrets in stack copies that are never wiped. This is documented
  (NOTES "Constant time" item 3).

## Not examined, or only partly

- No Rust oracle was built, since `cargo build` is forbidden. The p256 0.13 behaviour
  in F1 comes from transcribing the crate source (ecdsa 0.16.9, rfc6979 0.4.0) into
  Python, not from running the crate.
- No Wycheproof DER-ECDSA or RSA sets exist on the machine. DER and RSA edge cases
  were generated (above) and cross-checked against `openssl`.
- **Machine-code timing** was checked only for p256 `mul_ct` and its callees, hmac
  `tags_equal`, and pem `b64_value` / `scalar_in_range`. Each function was compiled
  out of line, so a branch the compiler might add after inlining into a caller is
  not excluded, except for `mul_ct`, which was checked with its callees inlined.
  Not checked: p256 `sc_mul`/`sc_invert_mont`, `fe_invert`, `rfc6979_core`, the
  `secret_scalar` validity check, sha2 compression, and the rest of pem. No
  dudect-style measurement was made: load average was 250 to 520 throughout. My
  compile used the system clang with the recipe's flags, not the hashed release
  toolchain.
- I did not audit the trusted C back end (makoto-cgen) beyond `os_wipe` and
  `mk_os_random`.
- Service call sites in niue-payments were read only as far as needed to identify
  which Rust APIs and versions each library replaces.

## Files in REVIEW/crypto

| Path | Purpose |
| --- | --- |
| `ec_ref.py` | Independent P-256 model: affine and Jacobian verify, two RFC 6979 models (strict, rfc6979 0.4.0), strict X.690 parser |
| `p256_rfc6979_vs_p256_0_13.py`, `.out` | F1 reproduction |
| `pem_short_scalar.py`, `.out` | F2 reproduction |
| `asm/check_branches.sh`, `asm/check_branches.out` | F3 and the machine-code constant-time checks (emits release C, compiles, lists branches); emitted C and assembly kept next to it |
| `wycheproof_p256.out` | Wycheproof run on the review driver |
| `p256_probe/` | Review driver for p256 built from current source (makoto 0.2, linear/4; 2065 obligations accepted); `build.sh`, `build.log` |
| `linear4_root/` | 0.2/linear-4 root calling every public function of subtle, hex, base64, hmac and sha2 unconstrained; `run_check.sh`, `check.log` |
| `wycheproof_p256.py` | Wycheproof P1363 runner (W/M commands) |
| `p256_limbs.py`, `p256_limbs.out` | Constants and limb arithmetic transcription check |
| `p256_der_fuzz.py`, `p256_der_fuzz.out` | DER mutation differential against a strict parser and openssl |
| `p256_keys.py`, `p256_keys.out` | Public key validation differential |
| `rsa_all_sizes.py`, `rsa_all_sizes.out` | RSAVP1 for all sizes from 2040 to 4104 bits, plus PKCS#1 forgery shapes |
