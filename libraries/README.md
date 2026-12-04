# Kamotsu source libraries

Soramitsu maintains each library in its own public Apache-2.0 repository. The table links to the source projects. The [checkout manifest](sources.toml) pins the exact commits and SHA-256 source digests for this toolchain checkout.

From the Makoto root, use Python 3.11 or newer and Git to populate missing packages and check the selected sources.

```sh
python3 libraries/checkout.py
python3 libraries/checkout.py --check
```

Declare a library in the consuming package's `Kamotsu.toml`. The path is relative to that manifest. For example, the Norito example uses this dependency.

```toml
[dependencies]
norito = { path = "../../libraries/norito" }
```

Kamotsu resolves transitive local packages and makes their declared modules available to the checked compiler and interpreter. The Norito library uses SHA-256 for schema identities and UTF-8 validation for strings. The Iroha hash library uses BLAKE2b for the ledger's 32-byte marked digest. A library package can run its own tests with `target/debug/kamotsu --package libraries/norito test --native` from the Makoto repository root. The current native target is arm64 macOS. A release certificate must cover the linked program and its obligations. The Iroha follower currently uses checked builds.

| Package | Implemented surface |
| --- | --- |
| [adler2](https://github.com/soramitsu/makoto-adler2) | Whole-slice and incremental Adler-32 with initial or resumed checksum state. |
| [base64](https://github.com/soramitsu/makoto-base64) | Standard padded and URL-safe unpadded Base64, canonical decoding and caller-provided buffers. |
| [blake2](https://github.com/soramitsu/makoto-blake2) | Unkeyed sequential BLAKE2b with caller-selected digest widths from 1 to 64 bytes and incremental BLAKE2b-256. |
| [byteorder](https://github.com/soramitsu/makoto-byteorder) | Little- and big-endian signed and unsigned integers, widths one through eight bytes. |
| [bytes](https://github.com/soramitsu/makoto-bytes) | Bounded read and write cursors, split spans, integer fields and compaction over caller storage. |
| [crc32fast](https://github.com/soramitsu/makoto-crc32fast) | Portable CRC-32/ISO-HDLC with seed, updates, reset, length tracking and checksum combination. |
| [curve25519_dalek](https://github.com/soramitsu/makoto-curve25519-dalek) | Public Edwards25519 arithmetic, prime-order key admission and strict verification equations compared with Rust Dalek. |
| [ed25519](https://github.com/soramitsu/makoto-ed25519) | Binary signature representation, component conversion and exact-length parsing. |
| [ed25519_dalek](https://github.com/soramitsu/makoto-ed25519-dalek) | Strict Ed25519 and prime-order verification of public messages compared with Rust Dalek. |
| [hex](https://github.com/soramitsu/makoto-hex) | Lowercase and uppercase hexadecimal encoding, mixed-case decoding and invalid-digit positions. |
| [hkdf](https://github.com/soramitsu/makoto-hkdf) | HKDF-SHA-256 extraction and expansion through 8,160 bytes. |
| [hmac](https://github.com/soramitsu/makoto-hmac) | HMAC-SHA-256 generation and full-tag comparison. |
| [iroha_core](https://github.com/soramitsu/makoto-iroha-core) | Read Kura publication markers and resident indexes, check journal entries and pinned header ancestry. |
| [iroha_crypto](https://github.com/soramitsu/makoto-iroha-crypto) | Marked BLAKE2b-256 and incremental V1 typed Merkle roots. |
| [iroha_data_model](https://github.com/soramitsu/makoto-iroha-data-model) | Check the deployment identity and read creation time, lifetime and nonce. Compare the embedded payload of a signed envelope with a separately framed payload and encode the compact external-entrypoint hash input. Verify single Ed25519 transaction signatures against a pinned deployment. Stream compact signed blocks, check external entrypoint roots and directly hashed bundles, and reconstruct header hashes. |
| [iroha_model_base](https://github.com/soramitsu/makoto-iroha-model-base) | Compact ChainId and Ed25519 PeerId encoding and decoding against Rust fixtures. |
| [iroha_p2p](https://github.com/soramitsu/makoto-iroha-p2p) | Offline receive-credit offer framing and geometry checks. |
| [iroha_pasta](https://github.com/soramitsu/makoto-iroha-pasta) | Pasta Fp and Fq field arithmetic, Pallas and Vesta group operations, and persistent RP57 Poseidon sponges for the PIPA-R verifier. [Generate the Vesta specialization](generators/iroha_pasta/README.md) |
| [iroha_primitives](https://github.com/soramitsu/makoto-iroha-primitives) | Bounded ASCII chain label validation compared with Rust. |
| [iroha_sumeragi](https://github.com/soramitsu/makoto-iroha-sumeragi) | Committee shape, exact quorum, signer bitmaps and certificate structure. |
| [itoa](https://github.com/soramitsu/makoto-itoa) | Decimal ASCII formatting for signed and unsigned integers through 128 bits. |
| [keccak](https://github.com/soramitsu/makoto-keccak) | Keccak-f[1600] and Keccak-p[1600] with zero to 24 rounds. |
| [memchr](https://github.com/soramitsu/makoto-memchr) | Forward and reverse byte searches and linear substring search with caller-provided scratch. |
| [norito](https://github.com/soramitsu/makoto-norito) | Uncompressed framing, incremental CRC64-XZ, header inspection, typed payload primitives, collection traversal, reusable validated UTF-8 values, schema identity and checksummed text literals. |
| [percent_encoding](https://github.com/soramitsu/makoto-percent-encoding) | Custom ASCII escape sets, percent encoding and byte decoding. |
| [sha1](https://github.com/soramitsu/makoto-sha1) | One-shot and incremental SHA-1 for existing protocol fields. |
| [sha2](https://github.com/soramitsu/makoto-sha2) | SHA-224, SHA-256 and all four SHA-512 family variants, including SHA-384. |
| [sha3](https://github.com/soramitsu/makoto-sha3) | SHA3-224/256/384/512, Keccak-256 and streaming SHAKE128/256. |
| [simdutf8](https://github.com/soramitsu/makoto-simdutf8) | UTF-8 validity on a bounded byte span with scalar execution and native backend specialization. |
| [unicode_ident](https://github.com/soramitsu/makoto-unicode-ident) | Unicode 18 XID_Start and XID_Continue over the full scalar range. |

The [Rust comparison for codecs and checksums](conformance/codecs/README.md) exercises real packages through Kamotsu. The [Norito comparison](../examples/norito/README.md) exchanges frames with Iroha's Rust codec. These checks measure functional agreement for the listed surfaces. Release assurance and target-specific performance have their own qualification.

The [hash comparisons](conformance/hashes/README.md) cover digest, permutation and extendable-output cases. The [HKDF comparison](hkdf/README.md) exercises HMAC, HKDF and SHA-256 together. The Iroha checkout owns its transaction fixture runner and the version-by-version Cargo inventory. A shared package can cover several Rust versions. Each version still needs evidence for the operations its consumers use.

The cryptographic packages are development implementations. Check compiled timing, memory handling, independent vectors and agreement between portable and accelerated paths before production use. Comparing payload bytes does not verify a transaction signature.

## One GitHub repository per library

GitHub names use `soramitsu/makoto-` followed by the package name with underscores converted to hyphens. Keep the exact Kamotsu name for each directory under `libraries/`. For example, [makoto-iroha-core](https://github.com/soramitsu/makoto-iroha-core) checks out at `libraries/iroha_core`, where its relative paths resolve neighboring packages.

Each directory in the manifest is an independent Git worktree. Run Git commands inside that directory when editing, signing and pushing a library change. The parent checkout ignores those directories. After reviewing a new library revision, update its commit and digest in the manifest and test the affected consumers together. Keep shared Rust comparisons in this checkout.

The parent Git repository uses SHA-256 object identifiers and the library repositories use SHA-1 identifiers. The checkout manifest works across those formats. The checkout command preserves existing directories and reports mismatches. To refresh a pin after a reviewed change, record the signed commit and compute the digest from its clean checkout. For example, run these commands from `libraries/`.

```sh
git -C byteorder rev-parse HEAD
python3 -B -c 'from pathlib import Path; from checkout import source_digest; print(source_digest(Path("byteorder")))'
python3 checkout.py --check
```

Update the matching entry in `sources.toml` before running the final check.

Kamotsu 0.1 resolves local source paths. Its generated `Kamotsu.lock` records proof build state. Publishing source on GitHub and certifying a release are separate operations.

## Check the collection

From this checkout with Kamotsu built, run formatting and interpreter tests on every library. Add `--native` to the test command on a supported host to compare each test with its compiled result. A consuming package also runs the tests of its imported modules.

```sh
for manifest in libraries/*/Kamotsu.toml; do
    package=${manifest%/*}
    target/debug/kamotsu --package "$package" fmt --check || exit 1
    target/debug/kamotsu --package "$package" test || exit 1
done
```

If Iroha is checked out alongside Makoto, run the transaction corpus with
`python3 ../iroha/tests/interop/makoto/check_transfer.py --makoto-root . --fixture all`.
The Iroha inventory command
`python3 ../iroha/scripts/makoto_crate_inventory.py --needed-by irohad --makoto-root .`
lists the dependency paths for the daemon.
