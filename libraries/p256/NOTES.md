# p256: ECDSA over NIST P-256 for Makoto 0.2

Replaces the Rust `p256` 0.13 crate, `ring`'s `ECDSA_P256_*` and the ES256 paths of
`jsonwebtoken` (AWS-LC) in the Niue services. Plain directory, untracked; package
`p256`, one module `p256` (`src/p256.mkt`, contracts and examples in
`src/p256.spec.mkt`).

## Status (2026-12-31)

- **Last source edit: 2026-12-31.** `mul_ct` uses a second table of base point multiples,
  verification uses Jacobian coordinates and signed digits, and `SCRUB_LEVELS` is 11
  ("Performance", "Constant time" and "Secrets in memory"). No contract, signature, spec
  or public function changed. `check` accepts 2517 obligations (144 functions, 70 spec
  functions, 15 lemmas, 104 examples), `test --native` has 116 agree and 0 disagree.
  `ct_check.py` passes on the library (release with `--self-test`, 18 of 18 faults caught,
  and checked), the conformance driver, `sign_only` and `pubkey_only`, and
  `stack_residue.py` passes. `ct_check.py` takes its compiler from the environment
  variable `MAKOTOC` when that is set. The entries below describe the source of
  2026-12-19 and 2026-12-23.

## Status (2026-12-19)

- **Last source edit: 2026-12-19 11:59 JST** (packages that depend on p256 by path:
  re-check after this time). It touched `sign_core`'s region of `src/p256.mkt` only:
  lines 1391–1411 are a new private function `sig_half_is_zero` with its doc comment,
  and lines 1432 and 1439 call it instead of `is_zero_limbs` for the r = 0 and s = 0
  tests ("The r = 0 and s = 0 tests" under "Constant time"). No contract, signature,
  spec or public function changed. `sig_half_is_zero(a, 1)` returns what the call at
  depth 0 returns, `is_zero_limbs(a)`; it has no contract (`sign_core`'s contracts do
  not mention the zero tests), so this rests on reading its eight lines and on the
  re-runs below, not on a proof. Machine code: in the library and in `ct-roots/sign_only`, every function
  but `sign_core` is instruction-for-instruction identical to the build from before
  the edit (48 of 49 and 13 of 14 functions; only `adrp` page values differ), and
  `sign_core` differs only where the two zero tests became calls. Diff base:
  `target/p256.pre-ct.mkt.bak`.
- **Landed by the coordinator on 2026-12-23 at 08:35** (guarded copy; previous file in
  `target/backup/p256.mkt.pre-contract`; coordinator's run afterwards on the frozen compiler:
  check 2467 obligations, 116 of 116 native, no example differing; `ct_check` and the
  generated-code comparison below are the lane's of 12-19, not re-run). What follows is the
  staging entry as written on 12-19.
- **Staged, not landed (2026-12-19 14:30): a contract for `sig_half_is_zero`.** In
  `target/staged/p256/src/p256.mkt` (patch: `target/staged/p256-limbs-zero-contract.patch`):
  a private `spec fn limbs_zero(a: Fe) -> bool { (a[0] | a[1] | a[2] | a[3]) == 0u64 }`
  (lines 171–174), `is_zero_limbs` gains `ensures result == limbs_zero(a)` (176–180) and
  `sig_half_is_zero` gains the same clause (1408), proved by induction on `depth`. So
  it is now proved that the out-of-line wrapper returns what `is_zero_limbs` returns; a
  wrapper that answered `false` always fails `check` (tried in a scratch copy: open
  obligation `sig_half_is_zero#s9.postcondition.1`). The spec is the same bitwise
  expression as the body because the native prover has no bit operations
  (`Makoto.bor` is "unsupported bit operation or shift"): stating it as four limbs
  equal to zero left `is_zero_limbs`'s postcondition open. For the same reason
  `sign_core`'s contract cannot say that a returned signature has r ≠ 0 and s ≠ 0:
  `result ==> !(forall |i in 0..32| out[i] == 0)` (and the same for 32..64) stays
  open ("one-layer recursive equations"), because `store_be` writes
  `(a[i] >> 8j) as% u8` and nothing proved relates those bytes to the limbs. Saying
  it would need the zero tests on the stored bytes instead (a sum like
  `is_zero_bytes`, whose contract gives exactly that direction), which changes
  `sign_core`'s code and ct_check's data rule; not done. Results in the copy, 14:30–14:46:
  check 2467 obligations (137 functions, 70 spec functions, 15 lemmas,
  104 examples), `test --native` 116 of 116 agree, `grep -c differs` 0, `compare.py`
  2404 of 2404, ct_check `--self-test --only sign_core,sig_half_is_zero` PASS on the
  library and on jsonwebtoken's driver built against the copy (copy of jsonwebtoken
  taken 14:29:51). Emitted code: the library's C and object are byte-identical to the
  live package's (`cmp` of the two `release_arm64.o`; all 50 functions, `sign_core`
  573 and `sig_half_is_zero` 21 instruction words); the jsonwebtoken driver built
  against the copy and against the live p256 gives identical C and a byte-identical
  object (90 functions, `sign_rfc6979_core` 2370 words). Only the Core listing changes
  (the spec function, two `ensures`, and spec-function numbers after it). Landing,
  from `libraries/p256`, when the owner gives the moment:
  `[ "$(md5 -q src/p256.mkt)" = 80a90a4d73b31b11af1b1d5a3a614e77 ] && cp target/staged/p256/src/p256.mkt src/p256.mkt`,
  then `check` and `test --native` here, and the packages that use p256 re-check
  (their Core changes, their code does not). On landing, this entry becomes the last
  source edit and the r/s call sites move to lines 1440 and 1447.
- Previous source edit, 2026-12-19 11:28 JST, changed only the DER part: `der_to_raw` and
  `raw_to_der` gained contract clauses (none removed, signatures unchanged), their
  private helpers were rewritten to prove them, `src/p256.proof.mkt` is new, and the
  example of `der_to_raw` that stated a wrong outcome was fixed ("DER contracts and
  examples" below). No secret path was touched: the diff against the copies in
  `target/*.pre-der.*.bak` lies entirely between the `// DER` and `// Signing`
  section markers of `src/p256.mkt`.
- `check` passes with nothing open: 2460 obligations under `makoto-linear/4` with the
  strict `[verification]` table (137 functions, 69 spec functions, 15 lemmas,
  104 examples); 2458 and 136 functions before the 11:59 edit.
  `test --native`: 116 of 116 tests and examples pass and agree natively, and
  `grep -c differs` on its log prints 0 (1 before the fix, for @example21). Re-run
  after the DER change, 11:29–11:32: check, `test --native`, the conformance build
  and `compare.py` (2404 of 2404), `ct_check.py --self-test` (PASS, 12 of 12 mutations
  caught; entry stack depths unchanged), the reviewer's `p256_der_fuzz.py` against the
  rebuilt driver (4549 cases and the openssl sample of 154, 0 disagreements) and a
  `check` of `REVIEW/crypto/p256_probe`, the one caller of `der_to_raw` outside this
  package (passed, 2555 obligations; nothing written in its directory). Re-run after
  the 11:59 edit, 12:12–12:20, and every ct_check shape again with the final
  ct_check.py 12:50–13:04 (jsonwebtoken's driver 12:50–12:53): check,
  `test --native` (116 of 116, 0 disagree, `grep -c differs` 0), the conformance build
  and `compare.py` (2404 of 2404), the reviewer scripts against the rebuilt driver
  (RFC 6979 "0 of 6 digests give a signature that differs from p256 0.13"; Wycheproof
  420 checks, 0 mismatches; keys 164, 0; DER fuzz 4549 cases and the openssl sample of
  154, 0 disagreements), every ct_check shape (table under "Constant time") and
  `stack_residue.py` (PASS, stack only; 6 secret words in registers as before).
- Conformance (`conformance/compare.py`): 2404 of 2404 cases agree with openssl, the
  Python model and the p256 0.13.2 crate's own known answers (table below).
- REVIEW/crypto F1 is fixed: RFC 6979 signing now equals p256 0.13 for every digest,
  including digests >= n ("RFC 6979 and p256 0.13").
- Secrets in memory: every secret entry point overwrites the stack its work used before
  it returns, on every path; the run-time probe finds no secret on the stack afterwards.
  Registers are not cleared ("Secrets in memory").
- Constant time: in the arm64 release and checked machine code of every secret path,
  `conformance/ct_check.py` finds no branch, memory address or division that depends on
  a secret ("Constant time"; the result holds within that tool's model). No branch is
  allowed by function name: the r = 0 and s = 0 tests branch on the result of
  `sig_half_is_zero`, a declassifier the tool requires to stay out of line and to be
  called only by `sign_core` on the stored r and s, so the tests stay public in
  whichever function clang inlines `sign_core` into (this replaced, on 2026-12-19, an
  allowance keyed by the name `sign_core` that failed in the jsonwebtoken driver). What that check does not
  cover is listed there; the largest gaps are the x86-64/Linux build, data-independent
  timing of the instructions themselves (Apple DIT) and registers.
- Verification: public data, variable time, unchanged.
- Hashing: SHA-256 and HMAC-SHA-256 from libraries/sha2 and libraries/hmac, wiping from
  libraries/zeroize, all by path.

## Commands (each one line; run from `libraries/p256`)

```sh
XDG_CACHE_HOME=$PWD/target/xdg-cache /Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu --package $PWD check
XDG_CACHE_HOME=$PWD/target/xdg-cache /Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu --package $PWD test --native
XDG_CACHE_HOME=$PWD/target/xdg-cache /Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu --package $PWD/conformance build && /opt/homebrew/bin/python3.12 conformance/compare.py --driver conformance/target/debug/p256_conformance
/opt/homebrew/bin/python3.12 conformance/ct_check.py --self-test
/opt/homebrew/bin/python3.12 conformance/stack_residue.py
```

To see that no example states an outcome other than the observed one (the note
`kamotsu test` prints for a contract that admits several outcomes), keep the log of
the second line and count: `grep -c differs <log>` must print 0.
The third line is the conformance run (it builds the checked driver first). The last
two are the machine-code check and the run-time stack probe; both need only the frozen
`makotoc` beside the `kamotsu` above and the Xcode clang. Further shapes of the
machine-code check, each one line:

```sh
/opt/homebrew/bin/python3.12 conformance/ct_check.py --root conformance
/opt/homebrew/bin/python3.12 conformance/ct_check.py --root conformance/ct-roots/sign_only
/opt/homebrew/bin/python3.12 conformance/ct_check.py --root conformance/ct-roots/pubkey_only
/opt/homebrew/bin/python3.12 conformance/ct_check.py --checked
XDG_CACHE_HOME=$PWD/target/xdg-cache /Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu --package $PWD/conformance build --release --unreviewed && /opt/homebrew/bin/python3.12 conformance/ct_check.py --root conformance --binary conformance/target/release/p256_conformance
/opt/homebrew/bin/python3.12 conformance/ct_check.py --checked --root conformance --binary conformance/target/debug/p256_conformance
/opt/homebrew/bin/python3.12 conformance/bench.py --driver conformance/target/release/p256_conformance
```

The long ones (check, test, builds) took 2 to 4 minutes each on 2026-12-19 with the
cache in `target/xdg-cache` warm (load 35–80); run them detached with the PID captured.

## Public API (all in module `p256`)

| Function | Purpose |
| --- | --- |
| `public_key_valid(key: &[u8]) -> bool` | SEC1 33/65-byte key, coordinates < p, on the curve, not the identity |
| `public_key_uncompressed(key, out: &mut [u8; 65]) -> bool` | either form to `04‖x‖y` (an uncompressed input is copied byte for byte) |
| `public_key_compressed(key, out: &mut [u8; 33]) -> bool` | either form to `02/03‖x` |
| `public_key_from_coordinates(x: &[u8; 32], y: &[u8; 32], out: &mut [u8; 65]) -> bool` | JWK `x`/`y` import with the same checks |
| `secret_key_valid(secret: &[u8; 32]) -> bool` | 1 ≤ d < n |
| `public_key_from_secret(secret, out: &mut [u8; 65]) -> bool` | d·G |
| `verify_prehashed(key, digest: &[u8; 32], r: &[u8; 32], s: &[u8; 32]) -> bool` | ECDSA verify, 1 ≤ r, s < n, high S accepted |
| `verify_prehashed_low_s(...)` | as above and s ≤ (n−1)/2 |
| `verify_prehashed_raw(key, digest, signature: &[u8]) -> bool` | 64-byte `r‖s` (JWS ES256, COSE) |
| `verify_prehashed_der(key, digest, der: &[u8]) -> bool` | strict DER (WebAuthn) |
| `der_to_raw(der, out: &mut [u8; 64]) -> bool` / `raw_to_der(raw: &[u8; 64], out: &mut [u8; 72]) -> usize` | signature encodings |
| `sign_prehashed(secret, digest, k, out: &mut [u8; 64]) -> bool` | signing with a supplied nonce |
| `rfc6979_nonce(secret, digest, out: &mut [u8; 32]) -> bool` | the nonce of p256 0.13 (rfc6979 0.4.0), HMAC-SHA-256 |
| `sign_prehashed_rfc6979(secret, digest, out) -> bool` | = p256 0.13 `SigningKey::sign_prehash`, every digest |
| `verify_sha256(key, message, r, s)` / `sign_sha256(secret, message, out)` | message-level ES256 (= p256 0.13 `SigningKey::sign`) |

Every failure is `false`; an output buffer is written only on success. Signatures are
not low-S normalised (p256 0.13 does not normalise either); a caller that needs low S
can replace s by n − s. The signatures of the public functions did not change in the
review fixes. Doc comments in `p256.spec.mkt` were updated, and on 2026-12-19 11:28
the contracts of `der_to_raw` and `raw_to_der` gained clauses (only added; every
earlier clause is still there, so no caller loses a fact).

## RFC 6979 and p256 0.13 (REVIEW/crypto F1)

p256 0.13.2 signs through ecdsa 0.16.9 `sign_prehash` → `bits2field` (the 32 digest
bytes copied, not reduced) → `try_sign_prehashed_rfc6979(&z, &[])` → rfc6979 0.4.0
`generate_k(x, n, h = z, data)`, which feeds those bytes into HMAC-DRBG as they are.
Strict RFC 6979 (`bits2octets`, and rfc6979 0.6 / p256 0.14) reduces them modulo n
first. The two differ exactly when the digest is ≥ n (about 2⁻³² of SHA-256 outputs,
or any caller-chosen prehash). The services pin p256 0.13, so this package follows
0.13: `rfc6979_core` puts the digest bytes unreduced into the DRBG seed
(`msg[65 + i] = digest[i]`). s is computed with z reduced modulo n, as in both crates.

Evidence (no cargo was run):

- The crate's own known answers (`conformance/crate_vectors.py`, copied from
  p256-0.13.2/src): the 15 FIPS 186-4 vectors of `ECDSA_TEST_VECTORS` (sign with the
  given k, derive Q, verify), `tests::rfc6979` (A.2.5 key, "sample" and "test"), and
  `prehash_signer_signing_with_sha384` / `..._verification_with_sha384` (a 48-byte
  digest of which `bits2field` keeps the first 32 bytes). All 49 agree. None of the
  crate's vectors has a digest ≥ n.
- For digests ≥ n: `conformance/p256_ref.py` `HmacDrbg` / `rfc6979_k` is a line-by-line
  transcription of rfc6979 0.4.0 `HmacDrbg::new`, `fill_bytes` and `generate_k`
  (checked against the source in ~/.cargo/registry on 2026-12-19); the reviewer's
  `REVIEW/crypto/ec_ref.py` `nonce_rfc6979_crate_0_4` is a second, independent one.
  They agree on 300 random cases (206 with digest ≥ n), and their strict variants
  agree too. compare.py has 55 nonces and 55 signatures for 11 digests ≥ n
  (n, n + 1, n + 5, n + 2¹⁶, 2²⁵⁶ − 1 and 6 random) under 5 keys; for each it first
  asserts that the crate model and the strict model give different nonces (and that
  the strict one equals the crate one on digest − n), then asks the driver, then has
  openssl verify the driver's signature over the raw digest: 55 of 55 verify.
- The reviewer's reproduction, `REVIEW/crypto/p256_rfc6979_vs_p256_0_13.py`, now
  prints "0 of 6 digests give a signature that differs from p256 0.13" (it exits 1,
  which for that script means the finding no longer reproduces; it printed "4 of 6"
  before the fix).

## What is proved

- Memory safety, arithmetic safety and termination of every function (u128 limb
  products discharge through the McCormick product rule; the end of "Checker and
  compiler limits" lists where `as%`/`+%` stand in for facts the checker cannot see).
  `scrub_stack` and the `*_entry` functions terminate by `decreases`.
- Contracts: `result ==> sec1_shape(key@)` for every verification and key function;
  `result ==>` r, s (and secret, k, the nonce) are not all-zero bytes;
  `verify_prehashed_low_s` success implies `s[0] <= 127`; JWK import writes exactly
  `04‖x‖y`; the uncompressed conversion of a 65-byte key is the identity; every
  function leaves its output unchanged on failure (the entries carry the same
  contracts as the cores they wrap).
- DER, completely (since 2026-12-19 11:28): `der_to_raw` returns true exactly for the
  strict DER encodings (`result <==> strict_der(der@, der.len())`) and then writes the
  two fixed-width values (`int_byte`); `raw_to_der` writes a `strict_der` encoding
  whose values are `raw`, zeros after it; the lemma `der_round_trip` composes the two
  ("DER contracts and examples").
- Not proved (checked by conformance instead): the field, scalar and point arithmetic,
  the range checks against p and n, RFC 6979 and that signatures verify. These need
  nonlinear multi-precision reasoning outside `makoto-linear/4`. The constant-time and
  wiping properties are not stated in Makoto at all; they are checked in the machine
  code (below).

## DER contracts and examples (2026-12-19 11:28)

The coordinator's re-run found that `p256::@example21`,
`der_to_raw([48, 6, 2, 1, 1, 2, 1, 1], [0; 64] => [0; 64]) == false`, stated an outcome
the function does not have: that input is valid DER for r = 1, s = 1, so the real
outcome is `true` with `out` = 31 zeros, 1, 31 zeros, 1. `kamotsu test` passed it with
a note only, because the old contract (`result ==>` header shape, `!result ==>` output
unchanged) admitted both outcomes. Changes:

- Spec predicates in `p256.spec.mkt`: `strict_der_int(d, n, p)` (one INTEGER: tag 2,
  short-form length 1..=33, non-negative, minimal, at most 256 bits, inside `d[0..n]`),
  `strict_der(d, n)` (`30 len`, short form covering the rest, two `strict_der_int`, the
  second ending exactly at n; the predicate reads only `d[0..n]`) and
  `int_byte(d, at, len, j)` (byte j of the 32-byte big-endian value whose minimal
  encoding is `d[at..at + len]`).
- `der_to_raw` gained `result <==> strict_der(der@, der.len())` (soundness and
  completeness) and, on success, `out[j] == int_byte(der@, 4, der[3], j)` and
  `out[32 + j] == int_byte(der@, 6 + der[3], der[5 + der[3]], j)` for j in 0..32.
  With the old `!result ==> out == old(out)` the outcome is now unique for every input.
- `raw_to_der` gained `strict_der(out@, result)`, the two value clauses with `out` and
  `raw`, and `forall k in result..72: out[k] == 0`. Its outcome is unique too (DER is
  canonical and the tail is fixed).
- Round trip: the public lemma `der_round_trip(e, n, raw)` in `src/p256.proof.mkt`
  proves that if `e` and `raw` satisfy `raw_to_der`'s postcondition with length n, then
  `e.subrange(0, n)` satisfies `der_to_raw`'s success postcondition with the values of
  `raw`. So `der_to_raw(&enc[0..len], ..)` on `raw_to_der`'s output returns true and
  gives back `raw`, at the level of the contracts. Using that from executable code is
  refused by the native prover's limits (below, "Checker limits" 8): the statement is
  proved on sequences, not yet at a call site.
- The implementation was restructured for the proofs, behaviour unchanged: `der_int`
  now only checks one INTEGER and returns its end; the new `der_int_value` writes the
  fixed-width value (zeros in front, every byte assigned); `der_to_raw` checks both
  INTEGERs before writing anything; `der_put_int` finds the first nonzero byte with a
  `while` loop instead of `for` + `break`. The proofs are 15 lemmas in
  `src/p256.proof.mkt` (one public). The conformance run (DER 192/192, raw ⇄ DER, the
  17 malformed encodings openssl rejects) passed after the change (Status).
- Examples: @example21 now states `== true` with the 64 output bytes. Three examples
  were appended after the last one (so earlier numbers did not move): @example35
  `der_to_raw` of the same valid input `!= false` (the contract now excludes a
  refusal), @example36 a non-minimal INTEGER (`02 02 00 01`) `== false` with `out`
  unchanged, @example37 `raw_to_der` of r = s = 1 `== 8` with the bytes
  `30 06 02 01 01 02 01 01` and zeros, over an `out` that started as all 9s.

The other examples of the public functions were gone through the same way: in the
`test --native` log every admitted p256 example except @example21 reads "observed the
same outcome", and @example21 was the only "result differs" note (`grep -c differs`
on the log before the fix printed 1). Most are refusals that their contract decides
(zero secret, wrong SEC1 tag, wrong length). Six state a real outcome that their
contract cannot decide, because deciding it needs curve arithmetic: @example7
(`public_key_from_coordinates` of (0, 0)), @example13, @example15, @example17,
@example19 and @example31 (verification under the 65-byte key of all 4s, which has
the right SEC1 shape but is not on the curve). Their outcome is checked by `kamotsu
test` against the implementation and by the conformance run. @example19 could become
decided by adding `result ==> strict_der(der@, der.len())` to `verify_prehashed_der`;
that was not done because both services call that function, and a new fact at their
call sites could push their proofs over the native limits.

## Secrets in memory

Design (all in `src/p256.mkt`):

1. Every public function that touches a secret (`secret_key_valid`,
   `public_key_from_secret`, `sign_prehashed`, `rfc6979_nonce`,
   `sign_prehashed_rfc6979`, `sign_sha256`) calls an `*_entry` function with depth 1.
   At depth 1 the entry calls itself with depth 0, where the work runs, and then calls
   `scrub_stack(SCRUB_LEVELS)` before it returns, whatever the work returned. LLVM does
   not inline a recursive function, so the entry stays out of line in every program
   and every frame that held a secret lies below the frame that scrubs. (Before this,
   clang inlined `public_key_core` into its only caller, so its limbs sat in a frame
   that the old trailing `scrub_stack(15)` call did not reach.)
2. `scrub_stack(levels)` recurses `levels + 1` times; each level zeroes a 2048-byte
   array through libraries/zeroize (volatile byte stores) and wipes 8 bytes again
   after the recursive call, so the frames are real and stay live. Each frame (2080
   bytes on arm64) is below one page, so the guard page of a task stack is met in
   order. `SCRUB_LEVELS = 11`: 12 × 2080 = 24960 bytes overwritten below the entry (7
   levels, 16640 bytes, until 2026-12-31).
3. Named secret buffers are also wiped where they die, on every return path:
   `msg` (V ‖ tag ‖ x ‖ h) after the DRBG seeding, `v`, `kk` (HMAC key) and `retry` in
   `rfc6979_core` on both exits, `k` in `sign_rfc6979_core` on both exits. The limb
   values (d, k, k⁻¹, d·r, intermediate points, HMAC and SHA-256 state inside
   libraries/hmac and sha2) live in the work's frames and are covered by the scrub.

Measured stack depth of the depth-0 work below the entry (ct_check.py, arm64, release
C with stack probes): `secret_valid_entry` 64 bytes, `nonce_entry` 1488,
`public_key_entry` 6224, `sign_entry` 6464, `sign_rfc6979_entry` 6544 in the library
and driver shapes; 7168 for `sign_rfc6979_entry` when `sign_sha256` is a program's
only call (`conformance/ct-roots/sign_only`, clang inlines more); 5856 for
`public_key_entry` in `ct-roots/pubkey_only`; in the checked C 7808 at most (that
figure counts 4096 bytes for the external fault routine). The signing figures grew by
32 bytes with the 11:59 edit (6432, 6512, 7136 and 7776 before): `sign_core` now
passes r and s to `sig_half_is_zero` through a 32-byte stack slot.

Since 2026-12-31 `mul_ct` keeps copies of both tables of base point multiples (6144
bytes) in its frame: in the library the work of `public_key_entry` reaches 13584 bytes
below the entry, `sign_entry` 13808 and `sign_rfc6979_entry` 13888, in the release and
the checked C alike, and 14048 for `sign_rfc6979_entry` in `ct-roots/sign_only`. The
tables are public. `SCRUB_LEVELS` went from 7 to 11 to keep a margin: the scrub covers
24960 bytes, 1.8 times the deepest. ct_check.py fails if a build's work reaches below
the scrub.

Run-time probe (`conformance/stack_residue.py`): links the release C of the library
with a C harness, calls each of the six secret functions (A.2.5 key, SHA-256("sample"))
and then reads the 64 KiB below the caller's frame. It looks for 64 8-byte pieces of
d, k (bytes and limbs), d, k and k⁻¹ in Montgomery form, the DRBG states K and V and
the HMAC pads K ⊕ ipad, K ⊕ opad. Result on 2026-12-19:

| Build | Secret pieces on the stack | In caller-saved registers |
| --- | --- | --- |
| shipped code | 0 | 6 (x10, x11 after `secret_key_valid`; x10, x11, q1 after `rfc6979_nonce`) |
| scrub removed (control) | 88 | 10 |
| scrub and wipes removed (control) | 110 | 10 |
| shipped + `zero_call_used_regs("all")` on the entries (proposal) | 0 | 0 |

Apart from saved frame pointers and return addresses, the only non-zero words left in
the probe area after all six calls are 16 words of `sign_sha256`'s SHA-256 state over
the message, which runs before the entry and is not secret.

Registers: the shipped code does not clear them. A secret limb left in a caller-saved
register can be spilled to memory by whatever the caller runs next (the harness's own
stack-probe routine did exactly that before the harness was changed to zero registers
itself). Makoto source cannot clear registers. clang's
`__attribute__((zero_call_used_regs("all")))` (supported on arm64 by Apple clang 21)
on the entry functions removes all of them in the probe; that would be a change of the
C emitter (an annotation on secret entry points), which is outside this lane.

Not wiped by this package: the caller's own copies (the `secret` input, the `k` input
of `sign_prehashed`, the nonce that `rfc6979_nonce` returns), and nothing is locked in
memory (`mlock`), so swap and core dumps are the caller's concern.

Cost: about 5.8 µs per call for the scrub on this machine (`secret_key_valid` 0.02 µs
without it, 5.8 µs with it; `sign_prehashed_rfc6979` about 119–123 µs without, 125–126
µs with; release objects, best of 15 rounds, load 35–55). The scrub uses byte-wise
volatile stores from libraries/zeroize; a word-wide wipe there would cut this.

## Constant time

Source level, function by function:

| Path | Status |
| --- | --- |
| Field ops `fe_add/fe_sub/fe_mul/fe_sqr` | branch-free: carries and borrows through u128, final reduction by mask select |
| Scalar ops `sc_mul`, `mod_add`, `reduce_once`, `lt` | branch-free, same technique |
| Scalar multiplication `mul_ct` (signing, `public_key_from_secret`) | fixed 4-bit windows over the four 64-bit quarters of k, which share their doublings: 60 doublings and 64 additions for every k, each window read by scanning all 16 table entries with masks (`lookup`, `lookup_high`), complete Renes–Costello–Batina formulas so no exceptional case is branched on |
| Inversion `fe_invert` (affine x of k·G, d·G), `sc_invert_core` (k⁻¹) | fixed sliding-window addition chains for the public exponents p − 2 (39 multiplications, 253 squarings) and n − 2 (57, 253), generated by `generators/p256`, which asserts that the chain computes the exponent; an independent interpretation of the source chains gives a·a⁻¹ = 1 for random a |
| Nonce `rfc6979_core` | HMAC-SHA-256 straight-line; the only secret-dependent decision is the candidate range test (retry with probability < 2⁻³²), as in rfc6979 0.4.0 |
| Secret validity `secret_valid` (was `secret_scalar`) | zero test and borrow chain without early exit; returns the answer, which callers branch on |
| `sig_half_is_zero(r, 1)`, `sig_half_is_zero(s, 1)` in `sign_core` (since 2026-12-19 11:59; was `is_zero_limbs`) | branch on whether r or s, the published signature, is zero; the test runs in a function that is out of line by construction, so its result is the declassified value wherever `sign_core` is inlined ("The r = 0 and s = 0 tests" below) |

Machine-code check (`conformance/ct_check.py`). Method:

1. Emit the release C of a root with the frozen `makotoc` (`emit-c --release`, with
   `--library` for the library itself; `--checked` emits the checked build's C) and the
   Core listing (`emit-core --pretty`, to name the `mk_fnN` functions). Compile with
   the cc-macos-arm64 recipe's own arguments (Apple clang 21.0.0, `-O3 -fwrapv
   -fno-strict-aliasing ...`) plus `-fstack-check`, which makoto-cgen adds for 0.2
   programs on the runtime's task stacks; disassemble with `objdump -d -r`. With
   `--binary` it then compares every `mk_fn` function of a linked build with the
   analysed object, instruction by instruction apart from link-time page offsets.
2. Entries: each `*_entry` must be an out-of-line symbol in every program that calls
   it (absent only when the C call graph never reaches it); its depth ≠ 0 path must be
   prologue, call itself, `mov w0, #SCRUB_LEVELS`, call `scrub_stack`, epilogue, with
   only stack-pointer-relative loads and stores. Library shape: each exported function
   must pass the secret pointer to its entry only and never load through it.
3. `scrub_stack`: frame = 2048-byte area + saved registers, with the volatile byte loop
   over the whole area.
4. Taint analysis over every function reachable from the entries: an abstract
   interpreter over the arm64 instructions with values secret / public / constant /
   stack slot / pointer argument (and pointees summarised per argument, iterated to an
   interprocedural fixpoint). The bytes behind the secret and k pointers are secret;
   caller-saved registers are secret after every call. It fails on any conditional
   branch (`b.cond`, `cbz/cbnz`, `tbz/tbnz`, flags from secret data), any load or
   store whose address depends on a secret, any `udiv/sdiv` with a secret operand, an
   indirect branch on a secret, or a store below the stack pointer. Declassified (the
   result is public at the caller): `secret_valid` (the validity answer the API
   returns) and `sig_half_is_zero` (whether r or s is zero). The outputs of `to_affine`
   (r and the public key) were declassified too until 2026-12-19 12:37; with the zero
   tests in `sig_half_is_zero`, no shape had any finding without that declassification
   (checked on the library, library-checked, both conformance shapes and both
   `ct-roots`), so it was removed and those values are now secret like everything else
   computed from k or d. No branch is allowed by function name any more. The report prints, under
   each function, every finding that a declassification removes and which one: the
   tool re-runs the analysis with no declassification and with each one alone
   ("public by p256::sig_half_is_zero: ... tbnz w0 ..."). New check 3b: each
   declassifier listed in `OUT_OF_LINE_DECLASSIFIERS` (`sig_half_is_zero`) must be an
   out-of-line symbol whose depth ≠ 0 path calls itself, and in the emitted C it may be
   called only by itself and by `sign_core`; there the argument of each call must be a
   variable assigned once and stored by `store_be` at offset 0 (r) or 32 (s) of the
   buffer that is copied to the output (`DECLASSIFIER_ARGUMENT_PUBLISHED_BY`). The data
   rule is checked on the C, before clang inlines anything; the machine code then only
   has to show that the zero test is still a call. The stack probe routine
   `___chkstk_darwin` is modelled from its disassembly (stores x10, x11 below sp,
   branches on sp and the public frame size only).
5. Stack depth of the depth-0 work against the scrub (above).
6. `--self-test`: 19 mutations of copies of the C. Twelve faults as before (a table
   read at a secret index in `lookup` and `mul_ct`, branches on secret limbs in
   `sc_mul`, `fe_mul`, `sc_invert_mont`, `secret_valid`, `hmac_sha256`, `load_be`, a
   division by a secret, a store at a secret index in `rfc6979_core`, an entry without
   the scrub, an entry that no longer recurses), and seven about the r = 0 and s = 0
   tests: a secret branch beside them in `sign_core` (caught); `sign_core` forced inline
   into its callers with `always_inline` (must PASS, with the r/s branches reported as
   public by `sig_half_is_zero` in `sign_entry` and `sign_rfc6979_core`); the same plus
   a secret branch, which then sits in the function that holds the inlined tests
   (caught there); the tests moved into a third function that computes them with the
   plain `is_zero_limbs` (caught: secret branch); the tests moved into a third function
   that calls `sig_half_is_zero` (caught: that function may not declassify); and
   `sig_half_is_zero` made non-recursive and inlined (caught: declassifier inlined, and
   the branches become secret); and the first zero test asked about the secret scalar d
   instead of r (caught: the argument is not a half of the signature). That last fault
   is invisible to the machine-code taint analysis, because the declassifier's result is
   public by design; only the C data rule catches it. `--only a,b` runs the mutations whose label or target
   contains a or b; in a program root, mutations of functions the C call graph does not
   reach from the analysed entries are skipped.

Results on 2026-12-19, all PASS:

| Shape | Functions analysed | Notes |
| --- | --- | --- |
| library (release C), with `--self-test` | 25 | 18 of 18 faults caught and the forced-inline case passes; r/s tests `tbnz/tbz w0` after the calls of `sig_half_is_zero` in `sign_core`, public by `sig_half_is_zero` |
| conformance driver (release C), `--binary` release build | 25 | 42 of 42 functions of the linked driver identical to the analysed object |
| conformance driver (checked C), `--binary` checked build | 26 | 44 of 44 functions identical |
| library (checked C) | 26 | runtime checks branch on public values only |
| `ct-roots/sign_only` (only `sign_sha256`), with `--self-test` | 14 | `mul_ct`, `pt_add`, `to_affine` and both inversions inlined into `sign_core` (6375 instructions), `rfc6979_core` into the entry; 16 of 16 reachable faults caught, the forced-inline case passes (tests then in `sign_rfc6979_core`), 2 entry faults skipped (entries this program does not call) |
| `ct-roots/pubkey_only` | 9 | `sig_half_is_zero` not called |
| jsonwebtoken's driver (`jsonwebtoken/conformance`, `--work target/ct/jwt-final`), with `--self-test --only sign_core,sig_half_is_zero`, 12:50–12:53 | 16 | was FAIL with the 11:28 p256; now PASS: `sign_core` still inlined into `sign_rfc6979_core` (2370 instructions), r/s tests `1bb1c: tbnz w0` and `1bccc: tbz w0` right after the calls of `sig_half_is_zero`, public by it; 6 of 6 faults caught (in `sign_rfc6979_core`, where the tests now live) and the forced-inline case passes; nothing written in jsonwebtoken |

Every shape also prints, under each function, the branches that a declassification
makes public and which one ("public by p256::secret_valid: ... cbz w0 ..."): in the
library, the two validity tests in `sign_core`, one in `public_key_core`, two in
`rfc6979_core` and one in `sign_rfc6979_entry` are public by `secret_valid`, and the
two zero tests in `sign_core` by `sig_half_is_zero`.

### The r = 0 and s = 0 tests (2026-12-19 11:59)

Until 11:59 the tool allowed "at most two `cbz/cbnz` to the failure exit in
`p256::sign_core`", keyed by that function's name. In jsonwebtoken's driver
(`jsonwebtoken/conformance`, the jsonwebtoken lane's report in
`jsonwebtoken/target/ct-driver/report.txt`) clang inlined `sign_core` into
`sign_rfc6979_core`, the allowance no longer applied, and the check failed on
`1b544: cbz x8` and `1b704: cbz x12`. Reproduced here with the p256 of 11:28 (FAIL,
exit 1; 14 functions; `sign_rfc6979_core` 2366 instructions, 10 conditional branches,
`to_affine`, `rfc6979_core` and `sign_core` inlined into it). Read in that disassembly:
before `1b544` the four limbs of x come back from the inlined `to_affine` (calls of
`fe_mul`), `reduce_once(x, N)` is the `adds/adcs` with the constants of −N and the mask
select into x21, x22, x26, x27, and `orr x8, x22, x21; orr x9, x26, x27; orr x8, x8,
x9; cbz x8` is r = 0; the fall-through then loads the digest (z). Before `1b704` the
`sc_mul` result is loaded into x8–x11 and `orr x12, x9, x8; orr x13, x10, x11; orr x12,
x12, x13; cbz x12` is s = 0. The fall-through stores x27, x26, x22, x21 big-endian to
bytes 0–31 of the output and x11, x10, x9, x8 to bytes 32–63, then returns 1; the
target `1b8f4` returns 0 after wiping k. So the two branches were the r and s tests on
exactly the values published, and a name-keyed allowance cannot follow them.

Why not let the tool recognise the published values in the machine code directly: it
would have to prove that the limbs a branch tests are the limbs later stored to the
output, through spills, copies and register renaming, which the taint domain (secret /
public, no value identity) cannot express. A pattern ("a `cbz` to the exit that returns
0") would equally accept a secret `cbz` to the same exit. So the allowance now follows
the data at the point where it is still visible, the emitted C, and the machine code
only has to keep that point intact:

- `src/p256.mkt` lines 1391–1411: `sig_half_is_zero(a, depth)`, out of line by the
  entries' technique (called with depth 1 it calls itself, then wipes one byte with
  `zeroize::bytes` so the recursion is not a tail call). Lines 1432 and 1439:
  `sign_core` tests `sig_half_is_zero(r, 1)` and `sig_half_is_zero(s, 1)`.
- ct_check declassifies the result of `sig_half_is_zero` and nothing about `sign_core`.
  Section 3b requires, per program: the symbol exists, its depth ≠ 0 path calls
  itself, and in the C it is called only by `sign_core`, each time on a variable
  assigned once and stored by `store_be` at offset 0 (r) or 32 (s) of the buffer copied
  to the output. Section 4 prints which declassification made each branch public.
- Result in jsonwebtoken's driver (its packages as they stood at 12:38 and again at
  12:50, the same C both times; earlier tries
  at 12:21, 12:27 and 12:32 stopped in its front end on open obligations in
  `jwt_claims`, `jwt_verify` and an `alloc` effect in `json_scan`, that lane's work in
  progress): PASS. In `target/ct/jwt-final/release_arm64.s`, r's limbs (x21, x22, x26,
  x27, after the inlined `reduce_once`) are stored at `[sp, #0x410]`, `x0 = sp + 0x410`,
  `w1 = 1`, `bl sig_half_is_zero`, `1bb1c: tbnz w0` to `1bcd0` (`mov w0, #0`, wipe k,
  return); s is `sc_mul`'s result written at the same slot, then the same call and
  `1bccc: tbz w0` to `1bd74`, which stores x27, x26, x22, x21 to output bytes 0–31 and
  reloads s from `[sp, #0x428..0x410]` for bytes 32–63, returns 1 through the same k
  wipe. Of the 16 p256, hmac, sha2 and zeroize functions in both builds, 15 are
  identical to the 11:54 build and only `sign_rfc6979_core` differs, exactly where the
  two `orr; orr; orr; cbz` sequences became calls (`secret_valid_entry` is new in the
  driver, from jsonwebtoken's side).
- The self-test mutations listed above check each part: the forced-inline case reproduces
  the jsonwebtoken shape in the library and in `sign_only` and passes with the tests
  public by `sig_half_is_zero` in the callers; a secret branch next to them is caught in
  `sign_core` and, inlined, in the caller that now holds them; moving the tests to a
  third function is caught with and without the declassifier; flattening the
  declassifier is caught; and testing d instead of r is caught by the C rule.

Inside the secret paths the remaining conditional branches are on loop counters and
public lengths: the release C makes indexing total with `idx < len ? idx : idx % ...`,
which compiles to branches and `udiv` on public lengths in `store_be` (63 branches),
`load_be`, `hmac_sha256` and sha2; the analysis classifies each of them as public.
`secret_valid` has no conditional branch; `sc_invert_mont`, `to_affine` and `mul_ct`
have one each (the loop or `sc_sqr_n` count); `mul_ct`'s one register-indexed access
is the public window loop over the table.

An x86-64 build of the same C with Apple clang (`-target x86_64-apple-macos14.0`, same
flags) was only looked at, not analysed: the five entries are out of line, call
themselves and then `scrub_stack`, whose frame is 2048 bytes plus pushes.

What the machine-code check does not cover, plainly:

1. Only arm64 macOS with Apple clang 21.0.0 was analysed. The Linux recipes
   (cc-linux-*-musl, Debian clang, x86-64 and arm64) were not built or checked; neither
   was any other compiler version. Rerun ct_check.py (about 15 s per shape) against the
   C and compiler of each build that ships; `--binary` confirms the shipped code is the
   analysed code.
2. It assumes that arithmetic instructions (`mul`, `umulh`, `adds/adcs`, `csel`, shifts,
   SIMD moves) take the same time for every value. Apple guarantees that only with
   PSTATE.DIT set, which nothing here sets. It says nothing about the data
   memory-dependent prefetcher of Apple M-series chips (GoFetch), which can leak values
   that look like pointers even from constant-time code.
3. No statistical timing test (dudect style) was run; the machine's load average was
   35–80 during this work.
4. The taint analysis is a model written for this check; its rules, the two
   declassifications and the C data rule for `sig_half_is_zero` are trusted, and the self-test shows it
   finds the faults listed, not that it finds every fault. Functions outside the
   reachable set (verification, decompression) are not analysed; they handle public
   data.
5. Registers are not cleared (above); the RFC 6979 retry decision reveals whether a
   candidate was ≥ n, as the crate's does.
6. It analyses whole programs as compiled by the recipe. A service binary must be
   checked as its own root (as `ct-roots/` does), because clang inlines differently
   with different call sites. Since 2026-12-19 11:59 nothing in the check depends on
   which function the secret code ends up in, but the entry shape, the stack depth and
   the taint result are properties of each binary. A service that signs runs, from
   `libraries/p256`:

   ```sh
   /opt/homebrew/bin/python3.12 conformance/ct_check.py --root <service package> --work <service package>/target/ct --self-test --only sign_core,sig_half_is_zero
   ```

   and needs `RESULT: PASS` and `SELF-TEST: PASS`. The report's section 3b must show
   `sig_half_is_zero` out of line and called from `sign_core` on r and s, and section 4
   the zero tests as "public by p256::sig_half_is_zero" in whichever function holds
   them. `--work` keeps the work files out of p256; the tool writes nothing else
   (`makotoc emit-c` and `emit-core` write nothing into the root). Without
   `--self-test` it takes about a minute for a driver of jsonwebtoken's size on a
   loaded machine; the seven `--only` mutations add a few minutes.

Proposed text for the AGENTS.md ready list, replacing "`p256` (verification; signing
is functionally correct but not yet reviewed for constant time)":

> `p256` (verification and signing; signing equals p256 0.13 for every digest, and its
> arm64 machine code (Apple clang 21, release and checked) has no secret-dependent
> branch, address or division and leaves no secret on the stack — registers are not
> cleared, and the x86-64/Linux builds, instruction timing (DIT) and a timing test are
> not checked; see p256/NOTES.md)

Proposed replacement for the AGENTS.md sentence "Inlining changes with the call sites,
so a service that signs runs `p256/conformance/ct_check.py --root <its package>` on
itself." (written 2026-12-19 after the 11:59 edit):

> Inlining changes with the call sites, so a service that signs runs, from
> `libraries/p256`, `python3.12 conformance/ct_check.py --root <its package> --work
> <its package>/target/ct --self-test --only sign_core,sig_half_is_zero` on itself and
> needs `RESULT: PASS` and `SELF-TEST: PASS`. No branch is allowed by function name:
> the r = 0 and s = 0 tests are public only through `sig_half_is_zero`, which the tool
> requires to stay out of line and to be called only by `sign_core` on the stored r
> and s, so where clang inlines `sign_core` no longer matters. Packages that use p256
> and were last checked before 2026-12-19 11:59 check again.

And for the jsonwebtoken entry, in place of "`p256/conformance/ct_check.py` FAILS on a
program that signs ES256 through it, ... (the p256 lane is fixing the checker). A
service that signs ES256 (the Apple client secret) does not count as checked until
that passes on the service's own binary.":

> `p256/conformance/ct_check.py` passes on its conformance driver, which signs ES256
> (2026-12-19 12:50, after p256's 11:59 fix; the failure before was the checker's
> name-keyed allowance, not a secret branch). A service that signs ES256 (the Apple
> client secret) still runs it on its own binary.

## Call sites in niue-payments and the low-S rule

| Site | Operation | Rust implementation | Key / signature form | Low S |
| --- | --- | --- | --- | --- |
| `niue-fi-core/backend/src/auth.rs` `verify_webauthn_signature` | WebAuthn ES256 verify | p256 0.13 `VerifyingKey::verify` | SEC1 (either form) / DER (`Signature::from_der`) | not required (ecdsa 0.16 `verify_prehashed` has no S check) |
| `niue-fi-core/backend/src/device_proof.rs` DPoP and device statements | verify | p256 0.13 | JWK x, y / raw 64 (`from_slice`) | not required |
| `niue-fi-core/backend/src/auth.rs` `verify_apple_id_token` | ES256 verify | jsonwebtoken 10.4 with aws_lc_rs (`ECDSA_P256_SHA256_FIXED`) | JWK x, y / raw 64 | not required |
| `niue-fi-core/backend/src/auth.rs` `build_apple_client_secret` | ES256 sign | jsonwebtoken / AWS-LC (randomised nonce) | PEM key / raw 64 | no normalisation |
| `niue-fi-core/backend/src/main.rs` CloudKit `sign_headers` | sign | p256 0.13 `SigningKey::sign` (RFC 6979) | PEM key / raw 64 (`to_bytes`) | no normalisation |
| `niue-core/src/kagemusha_time_anchor.rs` | sign | p256 0.13 `try_sign`, `to_der` | PKCS#8 / DER | no normalisation |
| `niue-core/src/kagemusha_issuer/custody.rs` (enrollment) | sign | p256 0.13 `try_sign`, `to_der` | PKCS#8 / DER | no normalisation |
| `niue-core/operator-gateway/src/webauthn.rs:76` | WebAuthn ES256 verify | ring 0.17 `ECDSA_P256_SHA256_ASN1` | uncompressed 65 only (checked at line 67) / DER | not required |

So every verifier maps to `verify_prehashed*`/`verify_sha256` (high S accepted), and
every signer to `sign_sha256` or `sign_prehashed_rfc6979`. `verify_prehashed_low_s`
exists for protocols that need it; no Niue caller does. ring accepts only uncompressed
keys while this package also accepts compressed ones: the operator gateway already
checks the length and tag before verifying. The p256 `Signature::from_der` rejects
r = 0 or r ≥ n at parse time; here `der_to_raw` is an encoding check only and
verification rejects those values, so the verdict is the same.

## Missing against the Rust crates

- Private and public key containers: SEC1 `ECPrivateKey`, PKCS#8 and SPKI DER/PEM
  (the services load keys with `from_pkcs8_der`, `from_str` on PEM, `from_ec_pem`).
  Needs a DER/PEM package; out of this lane's scope.
- Randomised or hedged signing (AWS-LC style). RFC 6979 signatures are valid ES256
  signatures, so the Apple client secret can use `sign_sha256`.
- Digests other than 32 bytes: a caller passes the first 32 bytes, which is what
  `bits2field` does (the SHA-384 known answers above). ECDH and recovery ids are unused
  by the services.

## SHA-256, HMAC and zeroize

RFC 6979 is written against one private function, `hmac_sha256(key, msg, len)`, whose
body is `hmac::authenticate(&key, &msg[0..len])`; message-level ECDSA calls
`sha2::digest(&message)`; wipes call `zeroize::bytes`. Manifest:
`sha2 = { path = "../sha2" }`, `hmac = { path = "../hmac" }`,
`zeroize = { path = "../zeroize" }`. The 2026-12-19 runs used their clean working trees
at sha2 7dd1214, hmac 4a5321f and zeroize 25af670 (each on its own repository). All
three are 0.1 packages that check under the 0.2 toolchain as dependencies. Pin the
revisions before a service build depends on this package.

## Conformance

`compare.py` generates 12 openssl keys (`genpkey`), signs random messages and raw
digests with openssl and checks them here (DER, raw, message, compressed-key, other-S
and low-S forms), signs here and has openssl verify the result, compares nonces and
signatures with the Python model (the crate's nonce), compares 226 scalar
multiplications with Python big integers, and runs hand-derived negative and edge
cases: bit flips in digest, r, s, key and message; r or s = 0, n, n + small, p,
2²⁵⁶ − 1; 23 invalid key encodings (off-curve, identity forms, x or y ≥ p,
non-canonical x + p, non-residue compressed x, hybrid and unknown tags, wrong lengths);
17 malformed DER variants (all also rejected by openssl); verification points with
x(R) ≥ n (r = x − n), chosen small x(R) and x(R) = p − 1, p − 3; u1·G + u2·Q =
identity; every pair of small u1 and u2 for keys that are small multiples of ±G, which
makes the additions meet equal and opposite points (`exceptional`); scalars whose 64-bit
quarters are zero, equal or full; chosen s at 1, 2, (n−1)/2, (n+1)/2, n − 1 across the low-S boundary; zero
and ≥ n digests; RFC 6979 A.2.5 known answers; the p256 0.13.2 known answers; nonces
and signatures for digests ≥ n, verified by openssl.

Last full run (2026-12-31, checked driver built from the current source):

| Category | Agree |
| --- | --- |
| crate | 49 / 49 |
| der | 192 / 192 |
| edge | 62 / 62 |
| exceptional | 10698 / 10698 |
| invalid-key | 99 / 99 |
| keys | 105 / 105 |
| makoto-sign | 304 / 304 |
| negative | 487 / 487 |
| openssl-accepts-edge | 9 / 9 |
| openssl-rejects-bad-der | 17 / 17 |
| openssl-verifies-digest-ge-n | 55 / 55 |
| openssl-verifies-makoto | 72 / 72 |
| ossl-sign | 588 / 588 |
| rfc6979 | 139 / 139 |
| scalar | 226 / 226 |
| total | 13102 / 13102, 333 openssl invocations |

The reviewer's own scripts against the same driver on 2026-12-19: Wycheproof
(secp256r1 SHA-256 P1363) 420 checks, 0 mismatches; `p256_keys.py` 164 key checks, 0
mismatches; `p256_der_fuzz.py` 4549 DER cases, 0 disagreements, openssl sample 154
cases, 0 differ.

Not covered: the RFC 6979 retry branch (a candidate k ≥ n has probability about 2⁻³²
per signature and no known input reaches it), and signing with secrets that give
r = 0 or s = 0 (not constructible without solving a discrete logarithm).

## Performance

`bench.py`: median per-operation time over 31 driver processes of 400 operations each,
RFC 6979 A.2.5 key. The CPU column (child user + system time less an empty run) is
the meaningful one on this shared machine; wall time is dominated by the load.

Release driver (`build --release --unreviewed`, recipe cc-macos-arm64/2, current
source with the scrub), 2026-12-19 10:45, load average 54–80:

| Operation | Median CPU per op | Min | Max |
| --- | --- | --- | --- |
| `verify_prehashed` | 135.9 µs | 131.3 µs | 152.0 µs |
| `sign_prehashed_rfc6979` | 127.5 µs | 123.6 µs | 146.9 µs |

Median wall time was 140.0 µs and 135.0 µs. The 2026-12-18 run (before the review
fixes, load 284–299) gave 166.3 µs and 144.8 µs median CPU; the loads differ too much
to read a change from that. The scrub itself costs about 5.8 µs per secret call
("Secrets in memory").

Since 2026-12-31 signing takes 60 doublings in place of 256, through a second table of
base point multiples. Verification uses Jacobian coordinates and signed 5-bit windows
(`mul_double`), with formulas that branch on equal and opposite points. Verification sees
public values only, and nothing on a secret path calls these formulas. CPU time of the
release driver over 4,000 operations, old against new in interleaved pairs, median and
range of the ratio, load average about 250:

| Operation | Before | After | Ratio | Instructions per op |
| --- | --- | --- | --- | --- |
| `verify_prehashed` | 140 µs | 90 µs | 1.56 (1.49 to 1.64) | 1.40 M to 0.80 M |
| `sign_prehashed_rfc6979` | 133 µs | 95 µs | 1.42 (1.36 to 1.49) | 1.32 M to 0.76 M |

Rerun `bench.py` on a quiet machine before comparing with the Rust crates; remaining
easy wins are a dedicated P-256 reduction (Solinas) and a word-wide wipe in
libraries/zeroize.

## Checker and compiler limits met (minimal reproductions)

1. `(w >> 64) as u64` for `w: u128 = (a as u128) * (b as u128)` stays open
   (K0201 overflow, reason K0207 "no bounded linear refutation"; reproduced again on
   2026-12-18 with a two-line probe), and so does `(w >> 127) as u64` for a wrapping
   u128 difference. `as%` is exact in both places because the shifted value is below
   2⁶⁴, so the limb code uses it.
2. `E0504`: a reference parameter passed on must be written `&key` even when `key` is
   already `&[u8]`.
3. `E0656`: a `const` cannot be borrowed (`mul_ct(k, &G_TABLE)`); copy it into a
   local first.
4. A `for` loop with `break` that assigns a variable needs an explicit invariant for
   even a trivial bound (it was `invariant first <= 31` in `der_put_int`, which since
   2026-12-19 11:28 finds the first nonzero byte with a `while` loop instead, so that
   the facts at exit can be stated).
5. `build --release` refuses reachable `partial fn`s unless the policy sets
   `allow_partial`; the driver uses large fixed loop bounds instead. It also needs
   `--unreviewed` for a local rehearsal (O0915).
6. A dependency on another lane's in-place branch breaks the build whenever that
   branch is mid-edit.
7. clang -O3 inlines a function with one call site into its caller, so a secret's
   frame can end up above a later wipe; only a recursive function is reliably kept out
   of line (the entry pattern). The machine-code check would also catch a future
   clang that clones or specialises the recursion.
8. The native prover unfolds every spec function at every use and splits on each
   implication, disjunction, `if` and pair of sequence reads, up to 128 branches
   (`MAX_BRANCHES` in `crates/kamotsu/src/native_proof/lower.rs`). The DER proofs
   therefore live in small lemmas with few reads each (`src/p256.proof.mkt`). Seen on
   2026-12-19 with a probe package under `target/` (since removed):
   - Refused, K0201 with K0207 "native proof limit: number of branches": one lemma for
     every byte position at once, although it has no quantifier, with
     `der_int_byte(d, p, j) = if j + d[p + 1] >= 32 { d[p + 2 + d[p + 1] - 32 + j] } else { 0 }`:
     ```
     lemma der_put_byte(b: Seq<u8>, r: Seq<u8>, pos: int, off: int, first: int, pad: int, j: int)
         requires 0 <= pos && 0 <= off && off + 32 <= r.len() && 0 <= first && first <= 31
         requires pad == 0 || pad == 1
         requires pos + 2 + pad + 32 - first <= b.len() && 0 <= j && j < 32
         requires b[pos + 1] == 32 - first + pad
         requires pad == 1 ==> b[pos + 2] == 0
         requires j >= first ==> b[pos + 2 + pad + (j - first)] == r[off + j]
         requires j < first ==> r[off + j] == 0
         ensures der_int_byte(b, pos, j) == r[off + j]
     {}
     ```
     Accepted: the same split into three lemmas (`der_put_byte_hi`, `_pad`, `_lo`), each
     taking the length as a parameter instead of reading it from `b`. Likewise
     `strict_der_int` of a buffer could not be carried across a later write directly
     (`raw_to_der`); the frame lemmas `der_int_frame` and `int_byte_frame` do it.
   - Refused, the round trip used from executable code, although the lemma that states
     it is proved:
     ```
     fn round_trip(raw: &[u8; 64]) -> bool
         ensures result
     {
         let mut enc: [u8; 72] = [0u8; 72];
         let len: usize = raw_to_der(&raw, &mut enc);
         let mut back: [u8; 64] = [0u8; 64];
         proof { der_round_trip(enc@, len as int, raw@); }
         let ok: bool = der_to_raw(&enc[0..len], &mut back);
         ok
     }
     ```
     `ensures result` stays open (K0201; K0207 "no bounded linear refutation; omitted
     premise: unsupported nested quantifier"), and `assert ok == strict_der(enc@.subrange(0,
     len as int), len as int);` after the call stays open with K0207 "native proof limit:
     sequence read facts": both sides of the `<==>` unfold `strict_der` into about twenty
     reads each. A local `let part: &[u8] = &enc[0..len];` to name the slice is E0212 in
     0.2. Moving the exec-level round trip forward needs either an opaque spec function
     (used by name until unfolded on request) or a higher read limit; it is a request
     for the compiler lane, not a gap in the contracts.

Where `+%` / `as%` stand in for a fact the checker cannot see: the top word of the
Montgomery accumulator in the generated `fe_mul`, `fe_sqr` and `sc_mul` (a `+%` of two
carries, at most 1 because the accumulator stays below 2m), the low and high halves of
u128 words in `adc`, `sbb`, `mac`, and the byte extraction in `store_be`. The
conformance run exercises all of them; none is proved.

## Decisions for the owner

- RFC 6979 follows p256 0.13 (digest bytes unreduced), because the services pin 0.13.
  Moving to p256 0.14 / rfc6979 0.6 would change signatures for digests ≥ n only;
  `p256_ref.rfc6979_k_strict` is the model for that if it is ever wanted.
- Register clearing needs a compiler change: emit
  `__attribute__((zero_call_used_regs("all")))` for secret entry points (the probe shows
  it works with the recipe's clang). Until then registers are a documented gap.
- `SCRUB_LEVELS = 7` (16640 bytes) is about twice the deepest measured work; raising
  it costs stack (the scrub is the deepest thing on the stack; task stacks can be as
  small as 64 KiB) and time.
- Low S: separate `verify_prehashed_low_s` rather than a flag; default accepts high S
  to match every current verifier.
- Signing output is not normalised, so RFC 6979 signatures equal p256 0.13's byte for
  byte.
- RFC 6979 gives up after 64 rejected candidates (probability < 2⁻²⁰⁰⁰) and returns
  `false` so that the function is total.
- `der_to_raw` accepts the minimal encodings of 0 and of values ≥ n (it checks
  encoding only, and `strict_der` in its contract has no range condition); every
  verifier then rejects them, so verdicts match p256 0.13's
  `from_der` + `verify`. A caller that uses `der_to_raw` alone must not assume range.
- sha2, hmac and zeroize are path dependencies on other lanes' repositories; pin a
  revision before a service build depends on this package.
- The r = 0 and s = 0 tests are kept public by a declassifier that is out of line by
  construction (`sig_half_is_zero`) plus a data rule on the emitted C, not by a
  machine-code pattern. It costs one call and a 32-byte stack slot per test (sign
  stack depth +32 bytes). The alternative, keeping all of `sign_core` out of line,
  would also have made jsonwebtoken pass, but it would have kept an allowance keyed by
  a function name, which says nothing about what the allowed branches test.

## Files

- `src/p256.spec.mkt`, `src/p256.mkt`: the package. `src/p256.proof.mkt` (since
  2026-12-19 11:28): the lemmas of the DER proofs, `der_round_trip` public.
- [`../generators/p256`](../generators/p256/README.md): the Makoto program that generates
  the unrolled `fe_mul`, `sc_mul`, `fe_add`, `fe_sub`, `fe_sqr`, `G_TABLE`, `G_HIGH` and the inversion
  chains `fe_invert`, `sc_invert_core`. It replaced `tools/gen_montmul.py` on 2026-12-30
  after matching its output for every function and table row.
- `conformance/`: driver package (`src/main.mkt`); `p256_ref.py` (Python model, the
  rfc6979 0.4.0 DRBG and constant derivation; `python3.12 p256_ref.py` runs its self
  test); `crate_vectors.py` (p256 0.13.2 known answers); `compare.py`; `bench.py`;
  `ct_check.py` (machine-code check); `stack_residue.py` (run-time stack probe);
  `ct-roots/sign_only`, `ct-roots/pubkey_only` (single-call-site programs for
  ct_check.py; not built by anything else).
- `target/p256.pre-ct.mkt.bak`: `src/p256.mkt` just before the 11:59 edit;
  `target/ct_check.pre-declass.py.bak`: `conformance/ct_check.py` before the
  name-keyed allowance was replaced (12:00–12:37).
- `target/ct/<shape>/`: ct_check.py's work files and `report.txt` per shape;
  `target/ct/jwt-final/` is the run on jsonwebtoken's driver.
- `target/*.pre-review.*.bak`: copies of NOTES.md, Kamotsu.toml, p256.mkt,
  p256_ref.py and compare.py from before the review fixes (made by the previous
  agent on 2026-12-18 23:05), kept as the only diff base because the package is not
  tracked. `target/p256.spec.pre-der.mkt.bak` and `target/p256.pre-der.mkt.bak`: the
  two sources just before the DER change of 2026-12-19 11:28 (there was no proof file).
