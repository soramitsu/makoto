# Kamotsu source libraries

## Build an offline source kit with Makoto

The [kit builder](standalone/kit.sh) packages 118 local roots with one
source lock per manifest. It keeps license notices, the reviewed
revisions, the patch list and the original pinned Vesta generator blob.
The [Makoto checker](standalone/main.mkt) authenticates the entire tree
before resolving the locks. Both the staged tree and a freshly extracted
archive must pass. Independent conformance projects stay in the original
checkouts.

Start with local Git clones in `CLONES` and an empty scratch directory
in `WORK`. The explicit locale option uses the local Makoto implementation
of the missing external dependency. These commands need the standalone
toolchain, a C11 compiler and Unix build tools.

```sh
export BIN="$PWD/target/toolchain"
sh toolchain/maintainer/current-sources.sh "$CLONES" "$WORK/ports" --ports --local-locale
sh libraries/standalone/kit.sh "$WORK/ports" "$WORK/out"
"$WORK/out/verify-libraries" "$WORK/out/makoto-libraries"
```

The archive is `$WORK/out/makoto-libraries.tar.gz`. Keep the checker
from a trusted checkout separate from the archive. Run it on immutable
directories. A source lock check establishes the resolved compiler
inputs. Compile, link and proof checks are separate.

## Source repositories

Soramitsu maintains each library in its own public Apache-2.0 repository. The table links to the source projects. The [checkout manifest](sources.toml) pins the exact commits and SHA-256 source digests for this toolchain checkout.

From the Makoto root, use Python 3.11 or newer and Git to populate missing packages and check the selected sources.

```sh
python3 libraries/checkout.py
python3 libraries/checkout.py --check
```

The [development patch manifest](patches/ports.toml) pins each
`<name>-<revision prefix>-port.patch` to its full upstream revision and
patch SHA-256. Run `python3 -B libraries/test_checkout.py` to check these
pins and the complete patch inventory. The patches add modules, notes and
comparison files that the library repositories do not have yet.

Release and services exports use the patches and resulting tree digests in
[sources.toml](sources.toml). Those patches apply to the older commits in
[export-sources.toml](export-sources.toml), which stay fixed when a library pin
moves. `checkout.py` fetches both commits into each checkout.

For the Norito release closure, export the pinned objects into a new directory.
The export reads the three Git revisions even when a linked checkout has local
edits. It verifies each upstream SHA-256, applies the catalog's pinned SHA-2
example patch, checks the resulting tree digest, then publishes the directory.
The original checkouts keep their upstream commits and working files.

```sh
python3 libraries/checkout.py --export-release norito /tmp/norito-release
kamotsu --package /tmp/norito-release/norito proof-coverage
kamotsu --package /tmp/norito-release/norito review
```

Use the [review and release procedure](../docs/specification-review.md) on this
export. Its 2,810 obligations include the new examples. The unmodified upstream
tree has 2,804 obligations and lacks both examples for `sha2::compress`.

### Compatibility libraries

Use `--export-release NAME NEW_DIRECTORY` with `sha1`, `base64` or
`num_bigint` to obtain a standalone 0.1 library with functional contracts and examples.
These exports keep the public executable signatures and the upstream test
vectors. The checked-out copies remain on their original Git objects.

The [SHA-1 patch](patches/sha1-798407bb-proofs.patch) specifies streaming
updates, compression and padding for protocols that already require the
digest. The [Base64 patch](patches/base64-54fdc967-proofs.patch) specifies
the alphabet, byte values, permitted padding, output lengths, and unchanged
bytes on refusal. The [comparison runner](conformance/base64/README.md)
checks both encoding profiles against Python. The UTF-8 release uses its
upstream pin directly.

The [big integer patch](patches/num_bigint-2f05292f-proofs.patch)
specifies the little-endian bytes of checked arithmetic and signed writes.
It keeps the four original tests and adds 18 examples and a sign-extension
test at the machine-word limit. Zero encodes in one byte. A zero return
from `signed_le::encoded_len` means the required sign byte would make the
length exceed `usize::MAX`. In that case `write` returns `None` and preserves
the destination. The [wide slice check](conformance/num_bigint/check.py)
exercises this distinction under the 0.2 length bound.

With a warm Iroha build of the vendored Rust `num-bigint` 0.5.1, compare all 792 cases
including unchanged destination bytes on failure. Use the Rust toolchain
that built the dependency and an absolute path to its `deps` directory.

```sh
work=$(mktemp -d)
python3 -B libraries/checkout.py --export-release num_bigint "$work/export"
python3 -B "$work/export/num_bigint/conformance/compare.py" \
    --kamotsu "$PWD/target/makoto/bin/kamotsu" --deps "$IROHA_DEPS"
```

Eleven more 0.1 libraries use the same pinned export and verification procedure.
Each keeps its original manifest, public executable signatures and tests.

| `--export-release` package | Goals | Tests and examples | What the contracts cover |
| --- | ---: | ---: | --- |
| `arrayvec` | 96 | 14 | Exact appended bytes and length, untouched storage outside a write, and preservation on refusal |
| [`chacha20`](patches/chacha20-5431c741-proofs.patch) | 322 | 8 | ChaCha20 block and HChaCha20 subkey bytes, stream capacity checks and counter exhaustion |
| `ctr` | 71 | 2 | Unchanged 12-byte prefix and big-endian counter addition modulo 2³² |
| `ed25519` | 97 | 10 | Lossless component conversion and an exact 64-byte length check |
| [`hex`](patches/hex-843b01fb-proofs.patch) | 226 | 7 | Both alphabets, exact decoded bytes, first invalid digit, completed prefix and preserved suffix |
| [`http`](patches/http-9049e8e0-proofs.patch) | 189 | 14 | Three-digit statuses, allowed name bytes, lowercase normalization and text or opaque values |
| [`itoa`](patches/itoa-ff071007-proofs.patch) | 420 | 10 | Exact signed and unsigned decimal bytes through 128 bits, untouched bytes outside the write and an unchanged buffer on refusal |
| [`keccak`](patches/keccak-04772bf5-proofs.patch) | 210 | 5 | All 25 lanes after the selected final rounds, full permutation and unchanged state for invalid round counts |
| [`sm3`](patches/sm3-20a3d1b6-proofs.patch) | 345 | 11 | Incremental message state, padding, exact big-endian digest and unchanged state on refused updates |
| [`sm4`](patches/sm4-e7db59fb-proofs.patch) | 284 | 6 | All 32 round keys and the block transformation in both key orders |
| `subtle` | 66 | 14 | Byte equality, initialized ranges, invalid extents and selection by a choice bit |

For example, run `python3 -B scripts/check-services-libraries.py --package arrayvec --native`
to test the pinned export, verify its local unreviewed release and compare
the cold locked rebuild. For every catalog entry the [runner](studies/qualification.py)
matches the ordered goals to the receipt and checks the evidence directory
against the receipt's addresses. Each certificate must agree with the coverage
report on the proof base, ID, goal digest, rule and evidence profile. The
translation counts must match the certificates, including rules with a
distinct profile under the package profile.

The runner also changes the arithmetic evidence
for one bounds check in each new export and recomputes its digest. The
verifier must reject the modified weights at that goal. The
[source checks](../scripts/check-services-libraries.py) also change
Subtle byte equality and the accumulation of differences across a range,
hex digit order and error positions, HTTP case folding and acceptance,
ChaCha20 rotation and subkey selection, SM4 round-key selection and
direction, SM3 padding and byte counts, and Keccak lane mapping, round
constants and round count. Each edit must reopen exactly the expected obligations while
preserving the ordered IDs and classes. The [linked byte checks](studies/host-callers/diagnostics/README.md#byte-and-client-interfaces)
also exercise the same sources under the 0.2 consumer. The signature
package handles wire bytes. Verification lives in `ed25519_dalek`.
The byte checks make no claim about machine-code timing.

The decimal writer reserves one output byte per digit as it divides by
ten. It writes the quotient first and the sign last. The largest magnitude
requires 39 recursive levels. The runner changes the digit, write position,
sign, carry, recursive limit and a short-buffer assertion in separate copies.
Each [edit](conformance/itoa/check.py) must reopen the expected obligations.
To compare both execution modes with the 364 Rust records, cache the locked
Rust dependencies and run the comparison from a disposable export.

```sh
work=$(mktemp -d)
kamotsu="$PWD/target/makoto/bin/kamotsu"
python3 -B libraries/checkout.py --export-release itoa "$work/export"
(cd "$work/export/itoa/conformance" && cargo fetch --locked)
CARGO_TARGET_DIR="$work/rust" python3 -B "$work/export/itoa/conformance/compare.py" --kamotsu "$kamotsu"
```

To compare SM3 at all prefix lengths from 0 through 257 with RustCrypto
0.5.0, split each input at one third of its length. The linked
[permutation checks](studies/host-callers/diagnostics/README.md#stream-and-encoding-regressions)
also exercise Keccak with zero through 24 rounds and invalid counts.

```sh
work=$(mktemp -d)
kamotsu="$PWD/target/makoto/bin/kamotsu"
python3 -B libraries/checkout.py --export-release sm3 "$work/export"
(cd "$work/export/sm3/conformance" && cargo fetch --locked)
CARGO_TARGET_DIR="$work/rust" python3 -B "$work/export/sm3/conformance/compare.py" --kamotsu "$kamotsu"
```

The HTTP comparison checks every `u16` status and every possible
header byte against Rust `http` 1.5.0. With `--short-interpreter`, the
checked native probe still covers all eight name lengths through 65,536.
The interpreter stops at 65 to avoid rechecking full prefixes on every
loop iteration. Omit the flag to include the three longest names in both
modes. The SM4 probe checks 320 encryptions and 320 decryptions against
RustCrypto `sm4` 0.6.0.

```sh
work=$(mktemp -d)
kamotsu="$PWD/target/makoto/bin/kamotsu"
for name in http sm4
do
    python3 -B libraries/checkout.py --export-release "$name" "$work/$name"
    (cd "$work/$name/$name/conformance" && cargo fetch --locked)
done
python3 -B "$work/http/http/conformance/compare.py" "$kamotsu" --short-interpreter
python3 -B "$work/sm4/sm4/conformance/compare.py" --kamotsu "$kamotsu" --backend native
```

### Exporting a services library

For Makoto 0.2, `--export-services` selects the services patches in
[`sources.toml`](sources.toml). Each applies to the commit in
[`export-sources.toml`](export-sources.toml) and has separate digests for the patch and the resulting tree.
The command refuses a root that still declares the 0.1 toolchain.
`--export-release` keeps its existing behavior for 0.1 consumers.

| Pinned export | Effect | What changes in 0.2 |
| --- | --- | --- |
| [zeroize](patches/zeroize-a8cae4a4-services.patch) | None | `bytes` returns zero and clears every byte of the exclusive slice. This guarantee covers only the supplied slice. |
| [getrandom](patches/getrandom-9ad28eac-services.patch) | `rand` | `fill` accepts an empty slice. `random_u32` and `random_u64` now return `Result<…, i64>`. Change `Some(word)` to `Ok(word)` and handle `Err(code)` in place of `None`. Success decodes the bytes in little-endian order. |
| [tempfile](patches/tempfile-8af8e38b-services.patch) | `fs` | `named_temp::publish_new` keeps its API. A failed cleanup after publication returns `CleanupPending`. The caller must control the directory and sync it separately for durability. |
| [iroha_observer_store](patches/iroha_observer_store-8e0188e6-services.patch) | `fs` | All 25 public functions have contracts and paired examples. The driver checks archive bytes, interrupted writes, writer contention, malformed records and replay. |
| [tungstenite](patches/tungstenite-b17a0ae9-services.patch) | `net`, `rand`, `time` | Sends and receives use stream handles and absolute deadlines. The export links the 0.2 random library with the three 0.1 compatibility libraries. The loopback driver exercises the WebSocket handshake and binary message framing. |
| [toml](patches/toml-5729b2e5-services.patch) | None | Tracks decoded paths, original value spans, dotted keys and independent rows of arrays of tables. See the [configuration study](studies/configuration/) for the inline-table proofs and reader limits. |
| [iroha_config_base](patches/iroha_config_base-685d4811-services.patch) | `fs` | Reads the configuration file graph using the 0.2 file API. Checks IPv6 rendering and tagged literals, and links the pure 0.2 TOML reader. |
| [iroha_config](studies/host-callers/#what-changed) | `alloc`, `fs` | Checks the operator settings, handshake configuration and policy readers with bounded scratch buffers. |
| [iroha](studies/host-callers/#what-changed) | `alloc`, `net`, `rand`, `time` | Uses stream operations with absolute deadlines and checks the linked request, response and framing code. |
| [iroha_p2p](studies/host-callers/#what-changed) | `alloc`, `fs`, `net`, `rand`, `time` | Separates file and network operations and requires a steady-clock deadline for sessions. |

The last three roots also apply [linked patches](studies/host-callers/sources.toml)
and [contracts](studies/host-callers/contracts/). Each `linked_services` entry
in the catalog pins the entire resulting directory. The digest includes
all executable bits, paths and file contents, including conformance inputs.
The command prints the final digest for each package. These overlays apply
only when exporting one of those three roots with `--export-services`.
On Makoto 0.2 a call that lends a `scratch_bytes` buffer requires `alloc`.
The 0.1 profile keeps its `io` requirement. File, socket, clock and entropy
calls use their respective effects in 0.2.

With the pins checked out, run from the Makoto root using Python 3.11 or newer.

```sh
work=$(mktemp -d)
python3 -B libraries/checkout.py --export-services getrandom "$work/services"
kamotsu --package "$work/services/getrandom" check
kamotsu --package "$work/services/getrandom" test --native \
    --world "$work/services/getrandom/conformance/world.json"
```

To check all ten services exports and fifteen compatibility libraries, build the
release compiler and run `python3 -B scripts/check-services-libraries.py`.
The following commands split the same run into four jobs.

```sh
python3 -B scripts/check-services-libraries.py --standalone
python3 -B scripts/check-services-libraries.py --package iroha_config
python3 -B scripts/check-services-libraries.py --package iroha
python3 -B scripts/check-services-libraries.py --package iroha_p2p
```

Add `--native` for checked native cases. The WebSocket run includes 14
loopback checks. The two linked network callers need a host recipe that
supports TLS and the peer also needs a static blst installation. On Apple
ARM64 `--sanitize` requests separate ASan and TSan runs.
The script matches each package, source tree, profile and ordered proof
inventory to its verified Ofuda. Both granted and used capabilities must
match the table above. It verifies the release, rebuilds with the lock in
an empty target, compares the lock and every release file and verifies
the result again. The three linked roots start with separate empty witness
caches. Coverage and verification bypass those caches. These are
unreviewed local runs.

The exported READMEs explain the separate Rust comparisons. The random
test world supplies reproducible bytes. Its real-host comparison checks
buffer boundaries and success or error handling. The temporary file
driver exercises publication races in a scratch directory. The wipe driver
checks guarded buffers and last-use stores on Apple ARM64. The
[migration inventory](../docs/native-proof-tasks.md#library-host-effects)
lists the direct host callers. The [linked verification instructions](studies/host-callers/#modular-contract-verification)
include the explicit client policy. The [field and digest trials](studies/host-callers/fields/)
exercise BLS, Edwards and BLAKE2 under a 0.2 consumer. The
[configuration diagnostic](studies/host-callers/diagnostics/) tracks
missing examples separately from open proofs. Use `export.py --original`
for the historical open assertions or `--closed-tests` for the separate
`makoto-linear/5` study.

Declare a library in the consuming package's `Kamotsu.toml`. The path is relative to that manifest. For example, the Norito example uses this dependency.

```toml
[dependencies]
norito = { path = "../../libraries/norito" }
```

Kamotsu resolves transitive local packages and makes their declared modules available to the checked compiler and interpreter. The Norito library uses SHA-256 for schema identities and UTF-8 validation for strings. The Iroha hash library uses BLAKE2b for the ledger's 32-byte marked digest. A library package can run its own tests with `target/debug/kamotsu --package libraries/norito test --native` from the Makoto repository root. The current native target is arm64 macOS. A release certificate must cover the linked program and its obligations. The Iroha follower currently uses checked builds.

| Package | Implemented surface |
| --- | --- |
| [adler2](https://github.com/soramitsu/makoto-adler2) | Whole-slice and incremental Adler-32 with initial or resumed checksum state. |
| [aead](https://github.com/soramitsu/makoto-aead) | Nonce and tag widths, bounded record sizing and authenticated-encryption buffer operations. |
| [aes](https://github.com/soramitsu/makoto-aes) | AES-128, AES-192, AES-256, equivalent inverse and IVM round operations. Each backend matched 5,280 RustCrypto block and round outputs. |
| [argon2](https://github.com/soramitsu/makoto-argon2) | Argon2id v1.3 for SoraNet admission, with tested memory costs through 128 MiB. |
| [arrayvec](https://github.com/soramitsu/makoto-arrayvec) | Fixed-capacity byte vectors for collecting exact-quorum BLS public keys. Matches 2,002 Rust operations at seven capacities, including overflow, invalid input ranges and preservation of initialized bytes. |
| [base64](https://github.com/soramitsu/makoto-base64) | Standard padded and URL-safe unpadded Base64, canonical decoding and caller-provided buffers. |
| [bech32](https://github.com/soramitsu/makoto-bech32) | BIP-173 and BIP-350 checksums for I105 accounts and ZIP32 seed fingerprints. |
| [blake2](https://github.com/soramitsu/makoto-blake2) | Unkeyed sequential BLAKE2b with caller-selected digest widths from 1 to 64 bytes and incremental BLAKE2b-256. Supports 16-byte personalization for native PLONK descriptors and verifier keys. |
| [blake3](https://github.com/soramitsu/makoto-blake3) | Streaming unkeyed BLAKE3 digests, key derivation and extended output checked against Rust. |
| [blst](https://github.com/soramitsu/makoto-blst) | Portable BLS12-381 min-pk verification, including subgroup checks, Iroha signature domains and same-message aggregates and grouped multi-message aggregates. Caches decoded, subgroup-checked G1 points for repeated verification by the same PoP-admitted committee. |
| [byteorder](https://github.com/soramitsu/makoto-byteorder) | Little- and big-endian signed and unsigned integers, widths one through eight bytes. |
| [bytes](https://github.com/soramitsu/makoto-bytes) | Bounded read and write cursors, split spans, integer fields and compaction over caller storage. |
| [chacha20](https://github.com/soramitsu/makoto-chacha20) | RFC 8439 block and stream operations and HChaCha20 subkey derivation. |
| [chacha20poly1305](https://github.com/soramitsu/makoto-chacha20poly1305) | Authenticated IETF and extended-nonce encryption and decryption. |
| [crc32fast](https://github.com/soramitsu/makoto-crc32fast) | Portable CRC-32/ISO-HDLC with seed, updates, reset, length tracking and checksum combination. |
| [ctr](https://github.com/soramitsu/makoto-ctr) | Big-endian 32-bit counter mode for GCM, preserving the fixed nonce prefix through rollover. Matched 195 RustCrypto counter blocks. |
| [curve25519_dalek](https://github.com/soramitsu/makoto-curve25519-dalek) | Public Edwards25519 arithmetic, prime-order key admission and strict verification equations compared with Rust Dalek. |
| [ed25519](https://github.com/soramitsu/makoto-ed25519) | Binary signature representation, component conversion and exact-length parsing. |
| [ed25519_dalek](https://github.com/soramitsu/makoto-ed25519-dalek) | RFC 8032 deterministic signing and public key derivation, strict verification and prime-order admission, compared with Rust Dalek. |
| [getrandom](https://github.com/soramitsu/makoto-getrandom) | OS-generated nonce buffers and integers for signed ledger reads. |
| [ghash](https://github.com/soramitsu/makoto-ghash) | GHASH field multiplication and separately padded segments for GCM. Both backends matched the NIST vector and 384 RustCrypto results. |
| [hex](https://github.com/soramitsu/makoto-hex) | Lowercase and uppercase hexadecimal encoding, mixed-case decoding and invalid-digit positions. |
| [hkdf](https://github.com/soramitsu/makoto-hkdf) | HKDF-SHA-256 extraction and expansion through 8,160 bytes. |
| [hmac](https://github.com/soramitsu/makoto-hmac) | HMAC-SHA-256 generation and full-tag comparison. |
| [http](https://github.com/soramitsu/makoto-http) | HTTP status classes, canonical three-digit statuses and bounded header-name and header-value validation. |
| [httparse](https://github.com/soramitsu/makoto-httparse) | Bounded HTTP/1 response headers, fixed and chunked entity framing, media type offsets and hexadecimal chunk sizes. |
| [iroha](https://github.com/soramitsu/makoto-iroha) | Native authenticated Torii reads, signed queries for holdings, asset definitions and governance parameters, and signed State row requests. Keeps a stock block WebSocket subscription open across consecutive heights and reconnects at the first missing block. |
| [iroha_config](https://github.com/soramitsu/makoto-iroha-config) | SoraNet puzzle, ticket, work capacity and revocation configuration. Reads observer identities, trusted source endpoints, genesis pins and negotiated capabilities from the operator configuration. Derives the SORA Nexus deployment policy from the genesis fee policy and supported operator settings, including AXT timing, retention and auditing. |
| [iroha_config_base](https://github.com/soramitsu/makoto-iroha-config-base) | Inherited configuration files, stable source snapshots, relative paths and stock peer address literals. |
| [iroha_core](https://github.com/soramitsu/makoto-iroha-core) | Read Kura publication markers and resident indexes, check journal entries and pinned header ancestry. Compute transfer balances and verify account membership, asset precision and holdings against the complete baseline World snapshot. Derive the baseline confidential-handshake policy digest from the compiled release rules. |
| [iroha_core_zk](https://github.com/soramitsu/makoto-iroha-core-zk) | Depth-16 confidential commitment tree, frontier recovery and path authentication. Verifies the three retained monetary proofs and Kaigi authorization and usage against the compiled registry keys, expected public statement and pinned Vesta setup. Derives the public columns for transfer and unshield. |
| [iroha_crypto](https://github.com/soramitsu/makoto-iroha-crypto) | Marked BLAKE2b-256 and incremental V1 typed Merkle roots. Iroha-domain BLS proofs of possession. SM4-CCM and SM4-GCM supply the authenticated encryption calls used by the IVM host. Both match RFC 8998. |
| [iroha_data_model](https://github.com/soramitsu/makoto-iroha-data-model) | Check the deployment identity and read creation time, lifetime and nonce. Compare the embedded payload of a signed envelope with a separately framed payload and encode the compact external-entrypoint hash input. Verify single Ed25519, secp256k1 and SM2 transaction signatures against a pinned deployment. Stream compact signed blocks, check external entrypoint roots and directly hashed bundles, and reconstruct header hashes. Decode authenticated global quantity transfers and recover the World root, ordered input root and transaction outcomes from a certified executed block. Reads transaction creation time from the original signed VerifyProof envelope. Carries the elected committee’s admitted keys from the authenticated boundary into the next epoch. |
| [iroha_executor_data_model](https://github.com/soramitsu/makoto-iroha-executor-data-model) | Canonical compact permission sets and exact holding or definition-wide Global mint and burn grants. |
| [iroha_genesis](https://github.com/soramitsu/makoto-iroha-genesis) | Height-one header and sorted BLS validator registrations from a pinned signed genesis. |
| [iroha_model_base](https://github.com/soramitsu/makoto-iroha-model-base) | Compact ChainId and Ed25519 PeerId encoding and decoding against Rust fixtures. |
| [iroha_observer_store](https://github.com/soramitsu/makoto-iroha-observer-store) | Locked, filesystem-backed observer history with atomic height publication and exact replay of original frames. |
| [iroha_p2p](https://github.com/soramitsu/makoto-iroha-p2p) | Build the public observer profile from signed genesis, operator configuration and release policy. Authenticate SoraNet v5 peers over TLS, negotiate bidirectional receive credit, and handle grants and encrypted records. |
| [iroha_pasta](https://github.com/soramitsu/makoto-iroha-pasta) | Pasta Fp and Fq field arithmetic, Pallas and Vesta group operations, and persistent RP57 Poseidon sponges for the PIPA-R verifier. [Generate the Vesta specialization](generators/iroha_pasta/README.md) |
| [iroha_plonk](https://github.com/soramitsu/makoto-iroha-plonk) | PIPA-R transcript, direct instance evaluation and terminal IPA opening for Pallas and Vesta. Verifies all five stock native PIPA-R relations at Vesta k=12 and k=13, including constraint evaluation, multiopening and the folded generator. |
| [iroha_primitives](https://github.com/soramitsu/makoto-iroha-primitives) | Bounded ASCII chain label validation compared with Rust. Compact RS16 stripe geometry, encoding and verified erasure reconstruction, including wide four-data, two-parity stripes. Canonical Iroha quantities and exact scale-aligned addition and subtraction. |
| [iroha_sccp](https://github.com/soramitsu/makoto-iroha-sccp) | Canonical SCCP light-client profile commitments and ordered genesis selections for Ethereum, BSC and TON. |
| [iroha_sumeragi](https://github.com/soramitsu/makoto-iroha-sumeragi) | Committee and signer bitmap rules, canonical CommitQC, view-bound PrepareQC and TimeoutCert verification and signed availability manifests and rows. Uses fixed-capacity byte vectors to collect signers for BLS fast and grouped aggregate verification. Binds the reusable committee to its canonical roster and epoch. Checks each certificate’s exact signer set and signature independently. |
| [iroha_torii_shared](https://github.com/soramitsu/makoto-iroha-torii-shared) | Signed network GET and single-row State POST requests, account headers and the native resource-names World carrier. |
| [iroha_version](https://github.com/soramitsu/makoto-iroha-version) | First-release version dispatch, bounded encoding and exact Norito unsupported-version diagnostics. |
| [itoa](https://github.com/soramitsu/makoto-itoa) | Decimal ASCII formatting for signed and unsigned integers through 128 bits. |
| [ivm](https://github.com/soramitsu/makoto-ivm) | Executes baseline scalar and memory instructions, C10 public scalar packets and selected DefaultHost calls. Loads indexed literals, supports signed Unit-returning Boolean entrypoints and reads the logical time and height supplied by the execution owner. SM4-CCM and SM4-GCM host calls matched 118 original stock images and 12 signed contract cases on both backends. Standalone JALS writes its return link and branches to the signed word displacement. |
| [ivm_abi](https://github.com/soramitsu/makoto-ivm-abi) | Selected IVM program headers, v1 pointer ABI envelopes and marked digests. Check nested pointer bounds, authenticate the original baseline ABI, gas and host descriptors, and apply the baseline syscall allowlist. |
| [ivm_artifact_admission](https://github.com/soramitsu/makoto-ivm-artifact-admission) | Profile-selected literal table admission, typed pointer envelopes and literal load descriptors. |
| [k256](https://github.com/soramitsu/makoto-k256) | SEC1 public keys and low-S secp256k1 ECDSA verification over 32-byte prehashes. |
| [kaigi_zk](https://github.com/soramitsu/makoto-kaigi-zk) | Encodes and checks the typed Kaigi authorization and usage public statements against the stock Rust circuits. |
| [keccak](https://github.com/soramitsu/makoto-keccak) | Keccak-f[1600] and Keccak-p[1600] with zero to 24 rounds. |
| [memchr](https://github.com/soramitsu/makoto-memchr) | Forward and reverse byte searches and linear substring search with caller-provided scratch. |
| [ml_dsa](https://github.com/soramitsu/makoto-ml-dsa) | FIPS 204 ML-DSA-65 relay signature verification with explicit message and context lengths. |
| [ml_kem](https://github.com/soramitsu/makoto-ml-kem) | ML-KEM-768 key derivation, encapsulation and decapsulation for the hybrid peer handshake. |
| [module_lattice](https://github.com/soramitsu/makoto-module-lattice) | Polynomial coefficient encoding at widths 1 through 16 and FIPS 203 decoding in the field of order 3329. |
| [norito](https://github.com/soramitsu/makoto-norito) | Uncompressed framing, incremental CRC64-XZ, header inspection, typed payload primitives, collection traversal, reusable validated UTF-8 values, schema identity and checksummed text literals. |
| [num_bigint](https://github.com/soramitsu/makoto-num-bigint) | Compare, add and subtract unsigned magnitudes and multiply or divide by a small integer. Iroha uses these operations for scale-aligned transfer quantities. |
| [percent_encoding](https://github.com/soramitsu/makoto-percent-encoding) | Custom ASCII escape sets, percent encoding and byte decoding. |
| [poly1305](https://github.com/soramitsu/makoto-poly1305) | Streaming one-time authentication, including partial final blocks. |
| [polyval](https://github.com/soramitsu/makoto-polyval) | POLYVAL field hashing and doubling for the GHASH key conversion. Both backends matched the published vectors and RustCrypto. |
| [sha1](https://github.com/soramitsu/makoto-sha1) | One-shot and incremental SHA-1 for existing protocol fields. |
| [sha2](https://github.com/soramitsu/makoto-sha2) | SHA-224, SHA-256 and all four SHA-512 family variants, including SHA-384. |
| [sha3](https://github.com/soramitsu/makoto-sha3) | SHA3-224/256/384/512, Keccak-256 and streaming SHAKE128/256. |
| [simdutf8](https://github.com/soramitsu/makoto-simdutf8) | UTF-8 validity on a bounded byte span with scalar execution and native backend specialization. |
| [sm2](https://github.com/soramitsu/makoto-sm2) | Verifies Iroha SM2 public keys, SM3 identity hashes and fixed-width signatures. |
| [sm3](https://github.com/soramitsu/makoto-sm3) | Incremental SM3 with bounded range updates and non-destructive finalization. |
| [sm4](https://github.com/soramitsu/makoto-sm4) | SM4 block encryption and decryption for Iroha Crypto. Both backends reproduced the standard vector and 640 RustCrypto block results. |
| [soranet_pq](https://github.com/soramitsu/makoto-soranet-pq) | SoraNet ML-KEM suite selection and canonical public key, expanded secret key, pair and ciphertext checks. |
| [subtle](https://github.com/soramitsu/makoto-subtle) | Byte choices, selection and bounded authentication-tag checks used by SoraNet records and IVM authenticated decryption. |
| [tempfile](https://github.com/soramitsu/makoto-tempfile) | Exclusively creates a named staging file, writes and syncs its initialized bytes, and installs it without replacing a pre-existing destination. Used for durable observer evidence. |
| [toml](https://github.com/soramitsu/makoto-toml) | Bounded TOML 1.1 configuration reader with typed values, namespace validation and original value spans. |
| [unicode_ident](https://github.com/soramitsu/makoto-unicode-ident) | Unicode 18 XID_Start and XID_Continue over the full scalar range. |
| [x25519_dalek](https://github.com/soramitsu/makoto-x25519-dalek) | RFC 7748 public keys, shared secrets and contributory checks used by the SoraNet handshake. |
| [tungstenite](https://github.com/soramitsu/makoto-tungstenite) | WebSocket client upgrades, masking, fragmented binary messages and control frames for signed Torii block subscriptions. |
| [zeroize](https://github.com/soramitsu/makoto-zeroize) | Explicit non-elidable wiping of caller-owned secret byte arrays and slices. |

The [Rust comparison for codecs and checksums](conformance/codecs/README.md) exercises real packages through Kamotsu. The [Norito comparison](../examples/norito/README.md) exchanges frames with Iroha's Rust codec. These checks measure functional agreement for the listed surfaces. Release assurance and target-specific performance have their own qualification.

The [hash comparisons](conformance/hashes/README.md) cover digest, permutation and extendable-output cases. The [HKDF comparison](https://github.com/soramitsu/makoto-hkdf/blob/bef91cfc797e2cb1f8b9bf3a27e4fc62c5d19582/README.md) exercises HMAC, HKDF and SHA-256 together. The Iroha checkout owns its transaction fixture runner and the version-by-version Cargo inventory. A shared package can cover several Rust versions. Each version still needs evidence for the operations its consumers use.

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

Update the matching entry in `sources.toml` before running the final check. Leave
`export-sources.toml` alone unless you also rebuild the exports that start from that commit.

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
