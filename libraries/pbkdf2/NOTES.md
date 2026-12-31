# pbkdf2: port notes

## Status

New plain library directory (no git; files untracked). PBKDF2-HMAC-SHA512 as
in `niue-core/src/bin/derive_key_material.rs` (BIP-39 seeds: 2048 iterations,
64 bytes). Passes `check` with nothing open and `test --native`, in place
(makoto 0.1.0 manifest) and as a path dependency of a 0.2 root
(`conformance/lengths`, makoto-linear/4).

| Check | Command (from the makoto checkout) | Result |
| --- | --- | --- |
| Proofs | `target/head-d5d61bd/kamotsu --package libraries/pbkdf2 check` | 1302 of 1302 obligations (makoto-linear/3, including the `hmac` and `sha2` dependencies), check passed |
| Native | `target/head-d5d61bd/kamotsu --package libraries/pbkdf2 test --native` | 81 agree, 0 disagree (the package's examples and test plus its dependencies') |
| Conformance | `sh libraries/pbkdf2/conformance/compare.sh` | 303 of 303 records, including both 2048-iteration BIP-39 seeds, match `hashlib.pbkdf2_hmac` in the plain build and with contracts checked |
| 0.2 root | `target/head-d5d61bd/kamotsu --package libraries/pbkdf2/conformance/lengths check` | 1343 of 1343 obligations (makoto-linear/4) |

## Public API

```
pub spec fn max_iterations() -> int   // 10,000,000
pub spec fn max_output() -> int       // 16,320 = 255 blocks of 64 bytes
pub fn derive_sha512(password: &[u8], salt: &[u8], iterations: u32, output: &mut [u8]) -> bool
    ensures result <==> (1 <= iterations && iterations <= max_iterations() && output.len() <= max_output())
    ensures !result ==> output == old(output);
```

Dependencies: `hmac` (module `hmac_sha512`) and `sha2` (module `sha512`), by
relative path.

## Construction

RFC 8018 section 5.2 with PRF = HMAC-SHA-512: for block i (1-based),
`U_1 = HMAC(P, S || INT_BE32(i))`, `U_j = HMAC(P, U_(j-1))`,
`T_i = U_1 xor … xor U_c`; the output is `T_1 || T_2 || …` truncated to
`output.len()`. A password longer than the 128-byte HMAC block is hashed once
with SHA-512 before the loop; HMAC would replace it by that digest on every
call, so the tags are identical. This matches `pbkdf2_hmac_sha512` in
`derive_key_material.rs`, which callers use with
`password = words joined by " "` and `salt = "mnemonic" + passphrase.trim()`
(the joining and trimming stay with the caller).

Differences from the Rust helper, both refusals rather than silent changes:

- `iterations == 0` is refused. The Rust helper behaves as if it were 1
  (its loop `for _ in 1..iterations` is empty); RFC 8018 requires a positive
  count.
- The iteration count is bounded by 10,000,000 and the output by 255 blocks.
  The bound gives the outer loop's termination measure
  (`decreases iterations - round` per block, `decreases output.len() - written`
  over blocks) and a single-byte block counter.

## What is proved

Memory and arithmetic safety, termination, and the refusal contract above
(refusals write nothing). The derived bytes themselves are not specified:
stating them needs a recursive specification over `hmac_sha512::keyed_mac`
applied to computed arguments (`U_(j-1)`), which runs into the
well-formedness limit recorded in `libraries/hmac/NOTES.md` (item 4/5).
Correctness of the output is established by the conformance harness instead.

## Conformance

`conformance/lengths/` (makoto 0.2.0 root) prints PBKDF2-HMAC-SHA512 for
password lengths 0 through 300 (crossing the 128-byte block), salt lengths
`n mod 40`, 1 to 4 iterations and output lengths `(7 n) mod 200` (crossing
64-byte block boundaries), then two BIP-39 seeds at 2048 iterations: the
published TREZOR vector (twelve words, checked against its known seed) and a
148-byte twenty-four-word mnemonic. [compare.sh](conformance/compare.sh)
compares every record with archived output of Python 3.12
`hashlib.pbkdf2_hmac("sha512", …)`, for the plain build and for the build with
contracts checked. It needs the self-hosted tools, a C11 compiler, and the
`hmac`, `sha1` and `sha2` packages next to this one. `hmac` must have the
`hmac_sha512` module from [its port patch](../patches/hmac-5c73f551-port.patch).

```sh
sh libraries/pbkdf2/conformance/compare.sh
```

An argument names another directory with the three packages. `BIN` selects
the Makoto tools, by default `target/toolchain`. `SANITIZE=1` adds
AddressSanitizer and UndefinedBehaviorSanitizer.

[cases/lengths.gz](conformance/cases/lengths.gz) holds the 303 expected
records. `expected` in `conformance/lengths.py` at revision `924fb0a69` wrote
them with Python 3.12.16 and OpenSSL 3.5.10. It also checked the published
TREZOR seed. The script pins the SHA-256 of the uncompressed records.

## Checker limits hit

- The block-copy loop written as
  `while i < 64 && written < output.len() { output[written] = …; written += 1 }`
  inside the block loop left the outer termination obligation open
  ("native proof limit: inequalities per branch"). Copying
  `take = min(64, remaining)` bytes with a fixed `written` and adding `take`
  afterwards passes.

## Missing compared with the Rust crate

The `pbkdf2` crate is generic over the PRF and also offers PBKDF2-HMAC-SHA256
and parallel block derivation. Only HMAC-SHA-512 is provided here; a SHA-256
variant would be the same code over `hmac::`.

## Decisions for the owner

- Confirm that refusing `iterations == 0` (instead of treating it as 1) is
  acceptable for all callers; `derive_key_material` always passes 2048.
- Confirm the 10,000,000 iteration bound.
