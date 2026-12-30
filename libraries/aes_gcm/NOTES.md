# aes_gcm: AES-256-GCM for Niue Pay (replaces Rust `aes-gcm` 0.10)

## Status

A plain library (Makoto 0.2, makoto-linear/4) with its own AES-256 and GHASH, built on
`subtle` (0.1) for the tag comparison and `zeroize` (0.2).

Verified 2026-12-31 after the block cipher and GHASH moved into this package (prebuilt
`opt294` toolchain):

* `check`: "proof replay accepted all 855 obligations", 65 functions, 12 spec
  functions, 45 examples (counts include the dependencies).
* `test --native`: 47 agree with the interpreter, 0 disagree.
* Conformance (full run, below): 1553 records, 13 OpenSSL cases and 6 multi-megabyte
  records, 0 mismatches.
* Machine code (`conformance/check_wipes.py`) and dead-stack scan
  (`conformance/stack_scan.py`): see "Secret wiping".

### Commands to re-run (from `libraries/aes_gcm`)

```
$K --package . check                                            # 855 obligations
$K --package . test --native                                    # 47 agree, 0 disagree
python3.12 -B conformance/compare.py --kamotsu $K               # 4 lines, 0 mismatches
$M emit-c --release bench > target/release.c                    # M=makotoc
$M emit-c bench > target/checked.c
python3.12 -B conformance/check_wipes.py target/release.c target/checked.c   # exit 0
python3.12 -B conformance/stack_scan.py target/release.c target/checked.c    # exit 0
$K --package bench build && python3.12 -B bench/cpu.py --chunks 64 --reps 7
```

The conformance run, which builds the driver and runs a pure-Python reference over
4 MiB, takes a few minutes.

**Throughput.** About 100 MiB/s of CPU per core on an M2 Ultra (checked build), 7.5
times the version that composed `aes`, `ctr` and `ghash`. RustCrypto `aes-gcm` with the
ARMv8 AES and PMULL instructions reaches several GiB/s. See "Performance".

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

## Secret wiping

Everything secret that a call computes lives on the stack: the expanded key, H and the
words GHASH derives from it, counter and keystream blocks, E_K(J0), the GHASH state, the
expected tag and whatever the C compiler spills. `seal_into` and `open_into` check
lengths, then call `seal_entry` or `open_entry` at depth 1. The entry calls itself at
depth 0 for the work and then calls `scrub_stack`, which overwrites the stack below it
with volatile zero stores. An entry that calls itself is never inlined, so the frames
that held secrets lie below the frame that scrubs. This is the shape `libraries/p256`
uses for its secret entry points. Every path that expands the key passes through it, a
failed authentication included. The refusals in `seal_into`/`open_into` come before the
key is touched.

Three buffers are also cleared where they lie as soon as they are no longer needed: the
64-byte keystream block in `apply_keystream` and `tag_into`, and the expected tag in
`open_core`, after the comparison and before the verdict is acted on.

Until 2026-12-31 the block cipher and GHASH came from `aes` and `ghash`, whose fields are
private to them. The expanded key (with the key itself as its first 32 bytes) and the
GHASH key words, which are equivalent to H, then stayed in dead stack after every call.

Not covered: values in registers. Rust has the same limit.

### Evidence that the wipes survive optimisation

Both scripts take the C that `makotoc emit-c` prints for `bench`, release or checked.

1. `conformance/stack_scan.py` paints the stack, calls the compiled function once and
   searches the 64 KiB below it for 139 values computed by `reference.py`: every round
   key as bytes, interleaved words and bit planes, H and the GHASH output in each form
   the code uses, the keystream and the tag mask. On a failed open it also looks for the
   expected tag and the plaintext. None is found for seal, open and failed open, release
   and checked C, `-O3` and `-O0`. With the scrub made empty the same search finds 70 to
   83 of them, so it does see what is there.
2. The same script measures how deep the work writes: 1,903 bytes at `-O3` and 5,027 at
   `-O0` at most, where the scrub reaches at least 6,335 and 7,623. It fails when the
   work reaches the scrub's depth.
3. `conformance/check_wipes.py` checks the emitted C for the three early wipes and their
   order, and the arm64 and x86_64 machine code for the entries (out of line, calling
   themselves, ending in `scrub_stack`) and the volatile stores in the scrub.
4. It also makes the functions that compute on secrets noinline and requires that they
   hold no conditional branch and no address of static data other than literal
   constants, so no table lookup.

Reading dead stack is outside C's semantics; this is evidence about one compiler and
flag set, not a proof.

### Rust comparison (Cargo.toml and Cargo.lock of the services, 2026-12-19)

`niue-fi-core/kyc-vault` and `niue-fi-core/backend` both declare
`aes-gcm = { version = "0.10", features = ["aes"] }`, without `zeroize`. Their
Cargo.lock files resolve aes-gcm 0.10.3 with dependencies aead 0.5.2, aes 0.8.4,
cipher 0.4.4, ctr 0.9.2, ghash 0.5.1 and subtle, and no `zeroize`; aes 0.8.4,
ghash 0.5.1 and polyval 0.6.2 list no `zeroize` either. So the optional zeroize
dependency of all four crates is off: the Rust services wipe no AES-GCM internals.
(Had it been on, aes-gcm 0.10.3 would wipe only its local copy of H, aes 0.8 its
round keys on drop and polyval 0.6 its `h` and `s` on drop; none of them wipes the
keystream, E_K(J0) or the expected tag.) The port now wipes all of
these.

## Tag comparison

`open_core` compares through `tag_matches`, which is `subtle::reveal(
subtle::equal_range(&expected, 0, &sealed, n, 16))`. `equal_range` ORs the XOR of
every byte pair with no early exit and returns the choice from `((d | -d) >> 7) ^ 1`;
its contract states the exact result. `tag_matches` has no postcondition on purpose:
exporting `equal_range`'s conditional result into `open_into` left its postconditions
open (K0207, "unsupported conditional expression").

Machine code (`check_wipes.py`): `tag_matches` out of line has 0 conditional
branches on both targets. `subtle::equal_range` out of line has 10 (arm64) / 9
(x86_64), all on `count`, the starts, the lengths and the loop counters (range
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
  That every secret is wiped is not a contract (postconditions cannot name locals); it
  is shown by the code, the emitted C and the machine code ("Secret wiping").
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
with known answers from `conformance/envelope.py`: chunks 2, 10 and 4294967295 for
`seal_record_chunk`, plus `open_record_chunk` on chunk 2. These cover one, two and
ten digits.

## Conformance

`python3.12 -B conformance/compare.py --kamotsu $K` (add `--quick` to skip the
multi-megabyte part):

1. `conformance/reference.py`, a pure-standard-library AES-GCM (S-box derived from
   the GF(2^8) inverse, bit-serial GHASH, general IV lengths), reproduces the typed
   McGrew-Viega AES-256 test cases 13 to 18 (`conformance/vectors.py`) for both
   seal and open, and returns `None` on a tampered tag.
2. The native Makoto driver (`conformance/src/main.mkt`) matches it on 1,553 records:
   * every plaintext length 0..300 with random keys, nonces and AAD (0..300 bytes);
   * open of each result, a random single-bit flip, a changed nonce and a truncated AAD;
   * cases 13 to 18 and their negatives, and keys of 0, 16, 31 and 33 bytes;
   * nonces of 0, 8, 11, 13 and 16 bytes, and sealed inputs of 0 to 15 bytes.
   Of these, 610 succeed, 32 are length refusals and 911 are authentication
   refusals.
3. OpenSSL 4.1.1 agrees on 13 cases: the AES-256-CTR keystream from inc32(J0)
   (`openssl enc -aes-256-ctr`), and GMAC tags with an empty plaintext
   (`openssl mac -cipher AES-256-GCM GMAC`).
4. Multi-megabyte (without `--quick`): seal, open and tampered open of
   3 MiB + 7 bytes and 1 MiB inputs, compared with reference.py and OpenSSL CTR.
   All 6 records match.

Output of the full run on 2026-12-18, and identical again on 2026-12-19 after the
wiping change and on 2026-12-31 after the cipher moved here:

```
reference.py reproduces McGrew-Viega AES-256 cases 13-18 (seal and open).
native Makoto matched reference.py on 1553 records (ok 610, length refusals 32, authentication refusals 911).
OpenSSL 4.1.1 agreed on 13 CTR keystreams and GMAC tags.
native Makoto matched reference.py and OpenSSL CTR on 6 multi-megabyte records (3 MiB + 7 and 1 MiB: seal, open, tampered open).
```

The Rust tests are ported as known answers and negatives. `conformance/envelope.py`
states the formats again, independently and in Python, and the examples in
`envelope.spec.mkt` are known answers from it:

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

* AES: four blocks at a time, bitsliced on eight 64-bit planes, one transpose per four
  blocks and direction. The S-box is the Boyar-Peralta circuit of `libraries/aes`.
* GHASH: Karatsuba over 64-bit halves with ordinary multiplies of operands whose bits
  are spread out, 96 products per block, and a shift-and-XOR reduction.
* No table, no secret branch, no secret index ("Secret wiping", point 4). The 64-bit
  integer multiply takes the same time for all operands on the ARMv8 and x86-64 cores
  this is meant for.

2026-12-31, Apple M2 Ultra, checked native build of `bench/`, 64 KiB messages with
64-byte AAD, against the version that composed `aes`, `ctr` and `ghash`, runs interleaved,
seven pairs:

| | before | after | ratio |
| --- | ---: | ---: | ---: |
| seal, 4 MiB in 64 KiB messages | 0.29 s | 0.04 s | 7.75 (6.75 to 9.67) |
| the same, instructions retired | 3.01 G | 0.45 G | 6.8 |
| open, 4 MiB in 64 KiB messages | 0.29 s | 0.04 s | 7.50 (6.75 to 9.67) |
| seal and open of 60,000 32-byte records | 0.69 s | 0.47 s | 1.47 (1.39 to 1.53) |

Short records spend most of their time in the key schedule and the 6 KiB scrub.

The self-hosted build evaluates contracts at run time. No loop here carries an invariant
over the whole output, because each pass over one would cost as much as the message: that
made the earlier version take 3.4 s for 64 KiB in that build, and time quadratic in the
message. It now takes under 10 ms. Keep it so: write through a subslice, whose borrow
gives the frame property, rather than through `out` with a `forall` invariant.

For more speed the compiler back end would need the ARMv8 `AESE`/`AESMC` and
`PMULL`/`PMULL2` instructions behind a target feature check, exposed as audited
primitives with contracts.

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
  branches", "unsupported conditional expression" and "unsupported logic function
  application" (all K0207). What proves: the public functions keep only the length
  checks and call an entry, and `tag_matches` exports no postcondition from
  `subtle::equal_range` (its result is a conditional expression).
* Two writes to different subslices of `out` do not compose into one frame property over
  `out`; one write to one subslice does. `seal_into` therefore passes the whole window.
* In a 0.1 library `os_wipe` needs `uses io` and so does every 0.2 caller (E0700);
  in a 0.2 library it needs nothing ("Secret wiping").

## Decisions for the owner

1. Throughput (above): decide whether KYC documents may use this before the back end
   gains AES and PMULL intrinsics.
2. The service supplies nonces: a 96-bit random nonce per seal (as the Rust code
   does with `OsRng`). This library does not generate randomness.
