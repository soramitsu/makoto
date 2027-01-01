# aes_gcm: AES-256-GCM for Niue Pay (replaces Rust `aes-gcm` 0.10)

## Status

A new plain library (Makoto 0.2, makoto-linear/4) built on the catalog libraries
`aes`, `ctr` and `ghash` (Makoto 0.1), `subtle` (0.1) and `zeroize` (0.2).

Re-verified 2026-12-19 after the wiping change (frozen compiler
`K=/Users/takemiyamakoto/soramitsudev/makoto/target/head-d5d61bd/kamotsu`, private
cache `XDG_CACHE_HOME=libraries/aes_gcm/target/xdg-cache`):

* `check`: "proof replay accepted all 1159 obligations", 77 functions, 27 spec
  functions, 85 examples (counts include the dependencies, now also subtle and
  zeroize; before the change 1071 / 66 / 25 / 68).
* `test --native`: 89 agree with the interpreter, 0 disagree (before: 70; the 19 new
  ones are subtle's 12 examples and 2 tests, zeroize's 3 examples and the 2 new
  `open_into` examples).
* Conformance (below): 1,553 records, 13 OpenSSL cases and 6 records of 8 to 16 KiB,
  0 mismatches in both builds. The 6 multi-megabyte records also matched with the
  frozen Rust compiler, but have not been run with the self-hosted one.
* Machine code and dead stack: see "Secret wiping".

### Commands to re-run (from the repository root)

The scripts need the [self-hosted tools](../../toolchain/README.md) and a C11
compiler. `LIBS` is a directory with the pinned `aes`, `ctr`, `ghash`, `polyval`,
`subtle` and `zeroize`. Without it the scripts look in `libraries/`.

```sh
sh libraries/aes_gcm/conformance/compare.sh "$LIBS"    # answers, OpenSSL, examples
sh libraries/aes_gcm/conformance/wipes.sh "$LIBS"      # machine code and dead stack
sh libraries/aes_gcm/bench/cpu.sh PROGRAM 1 5          # PROGRAM is the compiled bench
```

`BIN` names the directory of the Makoto tools and `SANITIZE=1` adds
AddressSanitizer and UndefinedBehaviorSanitizer to `compare.sh`. The source proofs
quoted above were made with the frozen Rust compiler `K`:

```sh
$K --package . check                                            # 1159 obligations
$K --package . test --native                                    # 89 agree, 0 disagree
```

`check` takes about a minute of CPU with a warm cache.

**Production blocker: throughput.** About 14.5 to 15 MiB/s of CPU per core on the
M1 Ultra (checked build, 2026-12-19; 12.6 MiB/s in the 2026-12-18 measurement),
against several GiB/s for RustCrypto `aes-gcm` with the ARMv8 AES and PMULL
instructions: roughly 200 times slower. The wiping change did not change it. See
"Performance".

**Not wiped:** the expanded AES key and the GHASH state (private to `aes` and
`ghash`/`polyval`); everything aes_gcm owns is. See "Secret wiping" and owner
decision 3.

## Public API

Module `aes_gcm` (SP 800-38D with a 256-bit key, 96-bit nonce and 16-byte tag):

| Function | Contract |
| --- | --- |
| `seal_into(key, nonce, aad, plaintext, out: &mut [u8], at) -> Result<usize, Error>` | `Ok` exactly when the key is 32 bytes, the nonce 12, the plaintext at most 2^36 - 32 bytes, the AAD at most 2^61 - 1 bytes, and `out[at..at + len + 16]` exists; then `Ok(len + 16)`. On `Err(Length)` `out` is unchanged. Bytes of `out` outside the window never change. |
| `open_into(key, nonce, aad, sealed, out, at) -> Result<usize, Error>` | `Ok(sealed.len() - 16)` only for valid lengths and a window that fits; invalid lengths give `Err`. **On every error, including `Authentication`, `out` is unchanged**: the tag is checked before any plaintext is written. Bytes outside the window never change. |
| `seal(key, nonce, aad, plaintext) -> Result<Vec<u8>, Error>` | ciphertext followed by the tag; invalid lengths give `Err` |
| `open(key, nonce, aad, sealed) -> Result<Vec<u8>, Error>` | the plaintext; invalid lengths or a wrong tag give `Err` |

`Error` is `Length`, `Authentication` or `Allocation`.

The tag is compared in constant time with `subtle::equal_range` (the XOR differences
of all 16 bytes are ORed together, then compared with zero once); see "Tag comparison".

**What the caller's `out` holds after a failure** (proved, `open_into` clause 3 and
`seal_into` clause 3): exactly what it held before the call. `open_into` writes no
plaintext byte until the tag has matched, so on `Err(Authentication)` the buffer
never held any plaintext from this call and there is nothing to wipe. Two examples
pin this down: test case 14 with its last tag byte changed returns
`Err(Authentication)` with `out` still `[1; 16]` (evaluated), and an `out` that ends
as the plaintext never comes with an error result (proved from the contract). `open`
(the `Vec` form) allocates its zero-filled output before `open_into` and drops it on
error still all zero. aes-gcm 0.10.3 behaves the same way (it verifies the tag before
decrypting, so on failure the buffer keeps the ciphertext).

Module `envelope` (the Niue Pay formats, byte for byte as the Rust services):

| Function | Rust counterpart |
| --- | --- |
| `push_part(v, part)` | one length-prefixed part (u64 big-endian length, then the bytes). Build `labeled_associated_data(label, context, key_id)` (totp_crypto.rs) by pushing label, each context part, then key id. |
| `chunk_nonce(base, index)` | `chunk_nonce` (crypto.rs): base nonce with the big-endian u32 index XORed into bytes 8..12. Full functional contract. |
| `chunk_count(len, chunk_size)` | `div_ceil`, refusing a zero chunk size, an empty payload or more than 2^32 - 1 chunks. Full functional contract. |
| `seal_record` / `open_record` | `encrypt_payload` / `decrypt_payload` (whole payload, scheme `aesgcm`) |
| `seal_record_chunk` / `open_record_chunk` | `encrypt_payload_chunked` / `decrypt_payload_chunk` (scheme `aesgcm-chunked`, nonce `chunk_nonce(base, index)`) |
| `seal_totp` / `open_totp` | `TotpCipher::encrypt` / `decrypt` with `associated_data` |

The private builders carry functional contracts. For `record_aad` (whole
payload), `record_prefix` (the first eight parts of every record AAD) and
`totp_aad`, the result is proved to equal the concatenation in the formats below.
For chunks, `chunk_aad` = `record_prefix` + the decimal index part. The index part
is checked by known answers, not proved (see "Dropped contracts").

### Formats

* **kyc-vault v2 record AAD** (`RecordAad::encode`): for each part, its length as
  8 big-endian bytes, then its bytes. Parts in order: `niue.kyc-vault.envelope`,
  `2`, scheme (`aesgcm` or `aesgcm-chunked`), record kind, dataspace id, record id,
  field, item id (empty for the payload), and the chunk index as decimal ASCII
  without leading zeros (an empty part for a whole payload).
* **kyc-vault v1** envelopes (no `envelope_version`) use empty AAD: call
  `aes_gcm::open` with `[]`. The service must refuse unknown versions before this.
* **Chunked payloads**: chunk `i` of `ceil(len / chunk_size)` is sealed with nonce
  `chunk_nonce(base, i)` and the record AAD with scheme `aesgcm-chunked` and index
  `i`. Each chunk's ciphertext and tag are stored separately (base64 in the service).
* **TOTP seeds** (`associated_data`): `niue.fi-core.totp-record.v1`, 0x00, dataspace
  id, 0x00, user id, 0x00, key id.
* **Labeled secrets** (`labeled_associated_data`): length-prefixed parts label,
  each context part, key id (use `push_part`).

Base64 and key-ring selection stay in the service (the encodings lane owns base64).

## Secret wiping (2026-12-19)

Brief: kyc_vault NOTES E4 found that nothing inside aes_gcm was wiped. Now every
secret buffer that aes_gcm owns is cleared with `zeroize::bytes` on every path that
creates it, through the private helper `wipe16` (proved: every byte is 0 after it):

| Buffer | Function | When it is wiped |
| --- | --- | --- |
| hash subkey H = E_K(0^128) | `seal_core`, `open_core` | right after the tag is computed (before the tag is copied out or compared) |
| tag (public once written) | `seal_core` | after it is copied to `out` |
| expected tag | `open_core` | right after the comparison, before the verdict is acted on, on both outcomes |
| counter block / keystream block (one buffer: the counter block is encrypted in place) | `apply_keystream` | after the last block |
| GHASH output S | `tag_into` | after the tag is formed |
| tag mask E_K(J0) | `tag_into` | after the tag is formed |

The refusals in `seal_into`/`open_into` happen before the key is expanded, so they
hold no secret. `seal_core`/`open_core` exist so that the length checks and result
contracts stay in small functions: with the wipes in `seal_into` itself the
postconditions hit the native branch limit (K0207). J0 is the nonce plus a counter,
not secret, and is not wiped.

**Not wiped, because aes_gcm cannot reach the bytes** (fields are private to their
module, kotowari/01-language.md §7, and Makoto has no byte view of a struct):

1. The expanded key, `aes_block::Schedule { rounds, keys: [u8; 240] }`. For AES-256
   its first 32 bytes are the key itself. Two full copies are left in dead stack
   after each call (release and checked builds, stack scan below). Which of
   `aes_block::schedule`'s local array, its by-value return and the match binding
   they are was not traced.
2. Inside `aes`: AES intermediate states and per-round key copies in
   `encrypt`/`substitutions`/`round_key` frames. The input blocks (the zero block for
   H, the counter blocks) are public, so a leftover early-round state gives the key.
   The stack scan found one extra copy of the last round key in the checked build,
   probably `round_key`'s local in `encrypt`. Intermediate states were not searched.
3. The GHASH state `ghash::GHash { inner: polyval::Polyval { key_high, key_low, high,
   low } }` in `tag_into`'s frame: the key words are H times x^-1 in POLYVAL form,
   equivalent to H. Also two 8-byte pieces of reversed H (the u64 words that
   `ghash::new`/`polyval::mul_x` read) in their frames.
4. Values in registers, and copies the C compiler makes of returned arrays
   (`ghash::finalize`, `ctr32_be::block_at`) in callee frames. Rust has the same limit.

### Changes the libraries would need (not made: the brief says not to restructure them)

Measured with throwaway probe packages under `target/` (removed afterwards):

* In a **0.1** library, `os_wipe` requires `uses io` (E0700), and a 0.2 caller of
  such a function must declare `uses io` too (E0700 again). So a wipe function added
  to `aes` at 0.1 would force `uses io` onto `seal_into`, `open_into`, `seal`, `open`,
  every `envelope` function and the vault's callers: a public signature change.
* In a **0.2** library, `os_wipe(&mut s.keys)` on a private array field needs no
  capability, proves (`ensures valid(s) == valid(old(s))`) and is callable from a 0.2
  root without `uses io`. So the smallest change is:
  - `aes` → `makoto = "0.2.0"`, `makoto-linear/4`, depend on `../zeroize`, and add
    ```
    /// Clear the round keys with volatile stores. `rounds` is kept, so the schedule
    /// stays valid (it then encrypts under all-zero round keys).
    pub fn clear(keys: &mut Schedule)
        ensures valid_schedule(keys) == valid_schedule(old(keys))
        ensures rounds_of(keys) == rounds_of(old(keys));
    // body: let w: i64 = zeroize::bytes(&mut keys.keys);
    ```
    with an example (`clear(SCHEDULE256 => <rounds 14, zero keys>)`). aes_gcm would
    then call `aes_block::clear(&mut keys)` before each return of `seal_core` and
    `open_core`. That wipes the copy aes_gcm holds, not the copy inside
    `aes_block::schedule`'s frame; for that, `schedule` would also need an in-place
    form (`schedule_into(key, &mut Schedule) -> bool`) and a wipe of its `word`
    scratch, and `encrypt` a wipe of its state. Moving `aes` to 0.2 breaks any 0.1
    dependant with K0003; `ivm` is the known one (aes/NOTES.md), and it does not check
    today for other reasons. This touches the owner decision pending on aes's
    in-place API for `ivm`; it was not acted on.
  - `polyval`/`ghash`: the state is four `u64` fields and `os_wipe` takes only
    `&mut [u8]`, so either the state moves into a byte array (`[u8; 32]`, converted
    per block: a representation change of polyval) or the toolchain gains a wipe for
    integer fields (an `os_wipe` over `u64` slices, or a `black_box`-style barrier
    for a plain zeroing store). With either, `polyval::clear(&mut Polyval)` and
    `ghash::clear(&mut GHash)`, both 0.2, and `ghash::new` wiping its `reversed`
    and `h` locals; aes_gcm would call `ghash::clear(&mut hash)` at the end of
    `tag_into`. The catalog-integration lane is adding contract models to these two
    today; coordinate with it.
* Considered and rejected: overwriting the schedule or GHASH state with a public
  value (a plain store to a dead local that the C optimiser removes), and burning
  the stack after the call (the schedule sits in the frame of whichever function
  clang inlines `seal_core` into, which a callee cannot reach; there is no
  `#[inline(never)]`).

### Evidence that the wipes survive optimisation

[wipes.sh](conformance/wipes.sh) builds [bench](bench) with the self-hosted
compiler and checks the C it emits. It needs clang on macOS and uses the flags of a
release build (`-O3 -fwrapv -fno-strict-aliasing -fno-builtin -fno-stack-protector
-fno-stack-check`).

1. Emitted C: the script lists each `wipe16` call with its buffer and the call
   before it, and compares all 7 with the table above.
2. Machine code, for arm64 and x86_64: the four functions are kept out of line and
   compiled twice, with the wipe calls and without. The difference in single-byte
   zero stores must be 16 per wipe: `apply_keystream` 16, `tag_into` 32,
   `seal_core` 32, `open_core` 32. In the unmodified C, where the compiler inlines
   freely, it must be at least 112. All six numbers were exact on 2027-01-01.
3. Dead stack: a C harness calls `seal_into` or `open_into` once, returns, and
   searches the 64 KiB below the caller's frame for every intermediate, computed
   with the [reference](conformance/reference). The script fails if H, reversed H,
   the first keystream block, the expected tag of a refused open or its plaintext is
   there. It lists the other secrets.

Both checks must refuse a copy of the program without the wipes. Reading dead stack
is outside C's semantics and registers are not examined, so this is evidence about
one compiler and flag set.

| Left in dead stack | self-hosted C, 2027-01-01 | frozen Rust compiler's C, 2026-12-19 |
| --- | --- | --- |
| key (round keys 0 and 1) | absent | 2 copies |
| round keys 2 to 14 | 1 copy | 2 copies |
| H, reversed H | absent | absent whole, two 8-byte pieces of reversed H seen |
| `polyval` key words | absent | after a seal and a refused open |
| tag mask E_K(J0) | after a seal | absent |
| last keystream block | absent (after an open on 2026-12-31) | absent |
| GHASH output S | after a seal | absent |
| first keystream block, expected tag and plaintext of a refused open | absent | absent |

The mask and the last keystream block are the last block that `aes` encrypted in
each call. They remain in a frame of `aes` or `ghash`, after `aes_gcm` wiped its own
copy, so this library can't remove them. The pieces of 8 bytes were not looked for in
the self-hosted C.

Matching the schedule directly in `seal_core`/`open_core` instead of through a
wrapper struct with an invariant (the first version) cut the checked build of the
Rust compiler from 4 schedule copies to 2.

### Rust comparison (Cargo.toml and Cargo.lock of the services, 2026-12-19)

`niue-fi-core/kyc-vault` and `niue-fi-core/backend` both declare
`aes-gcm = { version = "0.10", features = ["aes"] }`, without `zeroize`. Their
Cargo.lock files resolve aes-gcm 0.10.3 with dependencies aead 0.5.2, aes 0.8.4,
cipher 0.4.4, ctr 0.9.2, ghash 0.5.1 and subtle, and no `zeroize`; aes 0.8.4,
ghash 0.5.1 and polyval 0.6.2 list no `zeroize` either. So the optional zeroize
dependency of all four crates is off: the Rust services wipe no AES-GCM internals.
(Had it been on, aes-gcm 0.10.3 would wipe only its local copy of H, aes 0.8 its
round keys on drop and polyval 0.6 its `h` and `s` on drop; none of them wipes the
keystream, E_K(J0) or the expected tag.) The port now wipes more than the Rust
services do, but not the expanded key or the GHASH state.

### For kyc_vault (its NOTES E4 and its request to this lane)

Done: H, the keystream and counter blocks, the GHASH output, E_K(J0) and the
expected tag are wiped before every return. Not done, and not reachable from this
library: the expanded key and the GHASH state (above). The vault's own duties are
unchanged: wipe the decoded key and every plaintext copy it holds, as it does. The
public signatures did not change, so the vault needs no edit; its E4 text can be
updated by its lane.

## Tag comparison

`open_core` compares through `tag_matches`, which is `subtle::reveal(
subtle::equal_range(&expected, 0, &sealed, n, 16))`. `equal_range` ORs the XOR of
every byte pair with no early exit and returns the choice from `((d | -d) >> 7) ^ 1`;
its contract states the exact result. `tag_matches` has no postcondition on purpose:
exporting `equal_range`'s conditional result into `open_into` left its postconditions
open (K0207, "unsupported conditional expression").

Machine code: [wipes.sh](conformance/wipes.sh) lists the conditional branches of
`tag_matches` and `subtle::equal_range` out of line, for reading. In the self-hosted
compiler's C, `tag_matches` has 2, both on the range of the stored tag. The loop of
`equal_range` also evaluates its invariant, a model of the accumulated difference,
and branches if the two differ. That check reads the tag bytes, and its running time
was not examined. The statements about constant time below therefore hold for code
without run-time contract checks, which the self-hosted compiler can't produce yet.
In the C of the frozen Rust compiler `tag_matches` had none and
`equal_range` 10 (arm64) / 9 (x86_64), all on `count`, the starts, the lengths and the loop counters (range
checks, `count == 0`, the 8- and 64-byte vector thresholds, loop ends); the OR of the
differences only feeds `tst` + `cset eq` (arm64) / `sete` (x86_64). Inlined into the
open path with constant length 16, clang compares all 16 bytes at once (arm64
`cmeq.16b` + `mvn` + `umaxv`, x86_64 `pxor` + `ptest`) and branches once on the
verdict, after the expected tag is wiped. The previous hand-written loop had the same
shape; `subtle` now owns it, with its contract and conformance.

## What is proved

* Memory and arithmetic safety of everything, including the GCM length limits and
  the 32-bit counter (no counter reuse inside one message).
* The exact `Ok`/`Err` conditions and output lengths of `seal_into` and `open_into`,
  "unchanged on error" for `open_into` (authentication failure included), and the
  frame property (bytes outside the output window never change).
* That a wrong-length key or nonce, or a sealed input shorter than 16 bytes, is
  refused by every `seal*`/`open*` function.
* That `wipe16` leaves every byte of its block 0 (from `zeroize::bytes`'s contract).
  That every path calls it on every secret buffer is not a contract (postconditions
  cannot name locals); it is shown by the code, the emitted C and the machine code
  ("Secret wiping").
* The record AAD (whole payloads, and the first eight parts for chunks), TOTP
  AAD, chunk nonce and chunk count formats, exactly.

### Dropped contracts

`seal` and `open` do not state the length of the returned vector. Neither the
length of a `Vec` after a run of `vec_push` calls nor `unwrap_spec(result)@.len()`
proved. The implementation checks the length at run time instead
(`Err(Allocation)` if the buffer is not exactly the expected size), so the
behaviour is unchanged. `seal_into`/`open_into` state the lengths exactly.

The decimal chunk-index part has no functional contract. `push_index` writes the
digits into a 10-byte buffer and pushes the subslice `d[10 - count..10]`. The
checker does not relate that subslice's view to `digits10(n)@.subrange(...)`, nor a
local array literal to the spec function `digits10`. The postcondition stayed open
in every formulation tried, so it was removed. Instead, examples check the bytes
with known answers from the [reference](conformance/reference/src/envelope.mkt): chunks 2, 10 and 4294967295 for
`seal_record_chunk`, plus `open_record_chunk` on chunk 2. These cover one, two and
ten digits.

## Conformance

[compare.sh](conformance/compare.sh) compares the library with a
[reference](conformance/reference) written in Makoto from FIPS 197 and SP 800-38D
(S-box computed from the GF(2^8) inverse, bit-serial GHASH, any nonce length). It
shares no code with the library.

1. The reference reproduces the typed McGrew-Viega AES-256 test cases 13 to 18 for
   both seal and open.
2. The [driver](conformance/src/main.mkt) matches it on 1,553 records, built with
   and without the companion contracts:
   * every plaintext length 0..300 with random keys, nonces and AAD (0..300 bytes);
   * open of each result, a random single-bit flip, a changed nonce and a truncated AAD;
   * cases 13 to 18 and their negatives, and keys of 0, 16, 31 and 33 bytes;
   * nonces of 0, 8, 11, 13 and 16 bytes, and sealed inputs of 0 to 15 bytes.
   Of these, 610 succeed, 32 are length refusals and 911 are authentication
   refusals.
3. [cases/openssl.gz](conformance/cases/openssl.gz) holds the answers of the OpenSSL
   4.1.1 command line for 15 inputs: the AES-256-CTR ciphertext from inc32(J0)
   (`openssl enc -aes-256-ctr`), its SHA-256 for texts of 3 MiB + 7 bytes and 1 MiB,
   and GMAC tags for empty texts (`openssl mac -cipher AES-256-GCM GMAC`). The
   reference gives the same rows, and the driver matches the reference on the 13
   short inputs.
4. Seal, open and tampered open of 16,391 and 8,192 bytes match the reference. The
   ordinary build without the sanitizers also matches it on 256 KiB + 7 bytes and 64 KiB.

**No longer covered: multi-megabyte records.** The Python script of revision `924fb0a69`
ran the library itself on six of them: seal, open and tampered open of 3 MiB + 7 bytes
and of 1 MiB, where the block counter passes 2^16. This script does not. The self-hosted
compiler checks the quantified loop invariants of `apply_keystream` at run time in both
builds, which takes time quadratic in the length: 55 s of CPU to seal 256 KiB + 7 bytes, so
about 15 minutes for 1 MiB. The counter gets to 2^14 here. For the large records the script
only checks that the reference gives the archived answers of OpenSSL.
`reference records large` and `reference answers large` write the input and output for the
driver, for a compiler that can leave these checks out. The driver built by the frozen
native `kamotsu` matched all six on 2027-01-01.

The digests in the script are those of the Python reference that this one replaced
(`reference.py` and `compare.py` in this directory at revision `924fb0a69`, seed
20261218, Python 3.12). The OpenSSL rows were recorded with `compare.py`'s
`openssl_ctr` and `openssl_gmac`.

The Rust tests are ported as known answers and negatives. The module
[envelope](conformance/reference/src/envelope.mkt) states the formats again,
independently, and writes the five seal examples of `envelope.spec.mkt`. The script
compares the text and runs the linked tests and examples in a test build. The
compiler omits six of the 85 examples there, two each of `chunk_nonce`, `block_at`
and `mul_x`, which compare a whole array. The five seal examples run:

* `seal_record`, `open_record` (wrong key length, short input);
* `seal_record_chunk` (chunks 2, 10 and 2^32 - 1) and `open_record_chunk`
  (chunk 2). These check the nonce derivation and the decimal index part;
* `seal_totp`, `open_totp`.

The Rust test themes map as follows:

* `tampering_fails_closed`: the bit-flip and truncated-AAD negatives above.
* `labeled_and_totp_secrets_never_open_as_each_other`,
  `swapped_v2_ciphertexts_are_refused`,
  `encrypted_secret_is_bound_to_exact_dataspace_and_user`: these follow because
  the AAD is an input to the tag. They are covered by the AAD-change negatives and
  by the injective, length-prefixed formats, which are proved.

## Performance

[cpu.sh](bench/cpu.sh) times seal and open apart. With the self-hosted compiler
(2026-12-31, `-O3`, 1 chunk per run, 3 repetitions, load average 270) the medians were
3.39 s of CPU per 64 KiB for `seal_into` and 3.36 s for `open_into`. Most of that is the
run-time check of the quantified loop invariants, which grows with the square of the
chunk size, so these numbers say nothing about the cipher itself.

With the frozen Rust compiler on 2026-12-19, before and after the wiping change, CPU
time per 64 KiB chunk was as follows (native build of `bench/`, 64-byte AAD, 8 chunks per
process, 7 repetitions, per-mode child user+system CPU from `wait4`, start-up
subtracted; seal and open timed apart). The two binaries were run alternately in the
same minutes:

| Run (load average) | seal before | seal after | open before | open after |
| --- | ---: | ---: | ---: | ---: |
| 1 (40) | 4.18 ms | 4.16 ms | 4.20 ms | 4.18 ms |
| 2 (40) | 4.19 ms | 4.16 ms | 4.17 ms | 4.19 ms |
| 3 (40, final source) | 4.31 ms | 4.24 ms | 4.24 ms | 4.22 ms |
| 4 (40, final source) | 4.26 ms | 4.18 ms | 4.26 ms | 4.45 ms |

So no measurable change: about 4.2 ms per 64 KiB, 14.5 to 15.0 MiB/s for both seal
and open (runs 1–2 used the first version with a wrapper struct, 3–4 the final
source). A first run of the unchanged library at load 120 gave 4.42 / 4.32 ms
(14.1 / 14.5 MiB/s). The seven 16-byte wipes add 112 byte stores per call.

Earlier measurement (2026-12-18, one process per run timing 8 seals plus 8 opens
together, load about 134): 4.97 ms per 64 KiB, about 12.6 MiB/s (runs: 4.96, 4.81,
5.09, 4.97, 5.42 ms). A 10 MiB KYC document costs about 0.7 to 0.8 s of CPU per
direction.

* AES: bitsliced Boyar-Peralta S-box on 16-bit planes with a full bit transpose in
  every round, one block at a time. Constant time (no tables, no secret branches),
  but very slow.
* GHASH: bit-serial, 128 masked iterations per block. Constant time, slow.

What the compiler back end would need for production speed: intrinsics (or
pattern selection) for the ARMv8 `AESE`/`AESMC` and `PMULL`/`PMULL2` instructions
behind a target feature check, exposed as audited primitives with the same
contracts. Without them, the best pure-Makoto route is a 4-way bitsliced AES on
64-bit planes (one transpose per 4 blocks) plus a Karatsuba GHASH with 64-bit
multiplies (BearSSL `ghash_ctmul64`), perhaps 5 to 10 times faster: still far from
the Rust crate.

A `--release` build needs a signed review policy and was not made.

## Checker limits met

* Enum constructors are not known to be distinct in contracts. Clauses like
  `(result == Err(Error::Length)) == cond` and negative examples
  `!= Err(Error::Length)` against a contract that only states
  `result == Err(Error::Allocation)` do not prove. Use `is_ok`/`is_err` and
  implications.
* Examples ignore `contract_model` and `contract_cases`. A pure function whose
  `ensures` excludes nothing cannot have a negative example.
* `Vec` example outcomes must be inline literals (no consts, no `[x; n]`).
* E0655: a call with a `&mut` argument cannot be an `if` condition; bind it first.
* A spec function returning `Seq<u8>` built from const array views left an
  obligation open ("result is well-formed at `Seq<u8>`"). Putting the same
  expression directly in the `ensures` proves.
* A 0.1 package may not depend on a 0.2 package (K0003). This is why `aes`,
  `ctr`, `ghash`, `polyval` and `curve25519_dalek` stay at 0.1.
* (2026-12-19) Adding the wipes and the `subtle` call directly to `seal_into` and
  `open_into` left their result postconditions open: "native proof limit: number of
  branches", "unsupported conditional expression", "unsupported logic function
  application" and, at the final `Ok(n)` of `open_into`, "no bounded linear
  refutation; omitted premise: unsupported nested quantifier" (all K0207). Matching
  `aes_block::schedule` directly in those functions instead of through a helper with
  `ensures result != None` gave the same. What proved: the public functions keep
  only the length checks and call `seal_core`/`open_core`, whose only
  postconditions are the frame property and `!result ==> out@ == old(out)@`; and
  `tag_matches` exports no postcondition from `subtle::equal_range` (its result is a
  conditional expression). Inside the cores a direct match on `schedule` proves.
* In a 0.1 library `os_wipe` needs `uses io` and so does every 0.2 caller (E0700);
  in a 0.2 library it needs nothing ("Secret wiping").

## Decisions for the owner

1. Throughput (above): accept for small secrets (TOTP seeds, grant tokens) and
   decide whether KYC documents may use this before the back end gains AES and
   PMULL intrinsics.
2. The service supplies nonces: a 96-bit random nonce per seal (as the Rust code
   does with `OsRng`). This library does not generate randomness.
3. Wiping (2026-12-19): every buffer aes_gcm owns is now wiped, but the expanded key
   (2 copies in dead stack after each call, the key itself included) and the GHASH
   state (equivalent to H) are not, because they live in `aes` and
   `ghash`/`polyval` types with private fields. Choose: (a) move `aes` to 0.2 and add
   `aes_block::clear` (smallest change; breaks 0.1 dependants such as `ivm` with
   K0003, and bears on the pending in-place API decision for `ivm`); (b) add
   `clear` to `aes` at 0.1 with `uses io`, which changes the public signatures of
   aes_gcm and the vault (`uses io` everywhere); (c) a toolchain primitive for
   wiping integer fields, needed anyway for `polyval`'s `u64` state; or (d) accept
   it as documented. The Rust services do not wipe these either (zeroize features
   off in both Cargo.lock files).
