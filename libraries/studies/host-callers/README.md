# Linked host callers

These three [services exports](../../README.md#exporting-a-services-library)
use the Git revisions in [export-sources.toml](../../export-sources.toml).
The two direct host callers are
`iroha` and `iroha_p2p`. The peer depends on `iroha_config`, which also
has to move to 0.2 so it can link the 0.2 reader and wipe operation.
All three [strengthened exports](#modular-contract-verification) pass
`makoto-linear/4`. The original trial is available with `--original`.
The [closed-test run](#closed-test-verification) checks the same assertions
against their linked implementations under `makoto-linear/5`.
All three use the same [base patches](sources.toml), including the
0.1 [arithmetic dependency patch](patches/iroha_primitives-47c9baa9-proofs.patch),
[field and digest patches](fields/), a [Norito visibility
change](patches/norito-00df9543-proofs.patch) and the
[catalog big integer library](../../README.md#compatibility-libraries).
The client and peer also use the trial [version](patches/iroha_version-17daf437-proofs.patch),
[data model](patches/iroha_data_model-9df9eeff-proofs.patch),
[Sumeragi](patches/iroha_sumeragi-b2508462-proofs.patch) and
[BLAKE3](patches/blake3-0e396121-proofs.patch) libraries. Both also use
[Bech32](patches/bech32-41aa96fd-proofs.patch),
[secp256k1](patches/k256-28824dd1-proofs.patch), [SM2](patches/sm2-95e92414-proofs.patch)
and [SM3](../../patches/sm3-20a3d1b6-proofs.patch) modules. The client adds
[HTTP](../../patches/http-9049e8e0-proofs.patch) and [httparse](patches/httparse-c0510570-proofs.patch).
Both callers include [hex](../../patches/hex-843b01fb-proofs.patch),
[SM4](../../patches/sm4-e7db59fb-proofs.patch), [Iroha hashing and SM4 modes](patches/iroha_crypto-cf22f541-proofs.patch),
[Keccak](../../patches/keccak-04772bf5-proofs.patch) and [SHA-3](patches/sha3-69bbd96b-proofs.patch).
The peer adds [Argon2id](patches/argon2-7f5e2df5-proofs.patch),
[ChaCha20](../../patches/chacha20-5431c741-proofs.patch), [Poly1305](patches/poly1305-c1d11aca-proofs.patch),
[ChaCha20-Poly1305](patches/chacha20poly1305-9f493ce9-proofs.patch),
[X25519](patches/x25519_dalek-3c747e6c-proofs.patch),
[polynomial encoding](patches/module_lattice-a61216cd-proofs.patch),
[ML-KEM](patches/ml_kem-bcbe9fc5-proofs.patch), [ML-DSA](patches/ml_dsa-0126f6d8-proofs.patch)
and [SoraNet key checks](patches/soranet_pq-a367073a-proofs.patch).
Both callers also use the [chain and peer identifier](patches/iroha_model_base-2d90d6f8-proofs.patch)
and [Ed25519](patches/ed25519_dalek-26f27cbd-proofs.patch) overlays. The client
adds [Torii request and resource readers](patches/iroha_torii_shared-f79af9bd-proofs.patch)
and the catalog [decimal formatter](../../patches/itoa-ff071007-proofs.patch). The peer adds
[genesis readers](patches/iroha_genesis-314036fd-proofs.patch).
The [stream and encoding diagnostics](diagnostics/README.md#stream-and-encoding-regressions)
compare the exported programs to independent calculations and pinned vectors.
Only the three host packages can be selected as trial roots.

## Modular contract verification

Run `python3 -B libraries/checkout.py --export-services iroha NEW_DIRECTORY`
from the workspace root, substituting `iroha_p2p` or `iroha_config` for the
other two packages. The study's default `export.py` command uses this same
catalog path. The earlier `--original` and `--closed-tests` exports remain
available only through the study command.

The default export (also available as `--modular-contracts`) uses the
[additional source patches and pure models](contracts/README.md). The
manifest stays on `makoto-linear/4`. The original test functions and
their ordered obligation IDs and classes are unchanged. The stronger
definitions and hypotheses give the goals new digests.

| Trial | All goals | Root modules | Formerly open | Closed using models |
| --- | ---: | ---: | ---: | ---: |
| Client | 22,227/22,227 | 973/973 | 144 | 127 |
| Peer | 26,303/26,303 | 1,116/1,116 | 168 | 160 |
| Configuration | 12,559/12,559 | 879/879 | 32 | 32 |

Every previously open ID passed in every applicable root. The model
column counts only prior gaps. Across the full inventory the client
uses 227 model proofs, the peer 266 and configuration 62. These include
all 472 former finite proofs and 83 additional assertions. Of the 115 shared IDs, 107 used
the model selector in each caller. The [source proof task list](../../../docs/native-proof-tasks.md#linked-contract-models-on-2026-12-18)
records the comparison and remaining limits. The separate
[symbolic caller check](contracts/README.md#symbolic-callers) exercises
each of the 361 imported declarations on arbitrary admissible inputs.
It leaves the release sources and original goal counts unchanged.

To run the complete gate for one root, use
`sh scripts/check-services-libraries.sh --package iroha`. The
client and peer use the linked `getrandom/conformance/world.json` for
deterministic entropy. The runner requires all 222 tests and 843 examples
for the client, 244 tests and 891 examples for the peer and 98 tests and
348 examples for configuration. The [linked check](contracts/linked.sh)
tests the original settings assertion, three separate source edits and
the default verifier's refusal of the client.

For individual steps follow [the trial commands](#reproduce-the-trials) and use one frozen
compiler build throughout. For an independent local rehearsal, run the
following in the same shell. Supply an unmodified export for each build.
The client policy explicitly allows `alloc`, `net`, `rand` and `time`.

```sh
study=libraries/studies/host-callers
sh libraries/studies/proofs.sh "$work/proofs"
cp target/release/kamotsu "$work/kamotsu"
mkdir "$work/home"
sh "$study/diagnostics/check.sh" "$work/trials" "$work/core" --modular-contracts --require-complete \
    "$work/iroha_config" "$work/iroha" "$work/iroha_p2p"
for name in iroha_config iroha iroha_p2p
do
    cp -R "$work/$name" "$work/release-$name"
    pkg="$work/release-$name/$name"
    policy="$pkg/Kotowari.toml"
    if [ "$name" = iroha ]; then policy="$study/diagnostics/client-policy.toml"; fi
    artifact="$pkg/target/release/$name"
    (
        export PATH=/usr/bin:/bin:/usr/sbin:/sbin HOME="$work/home"
        unset ELAN_HOME LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT ELAN_TOOLCHAIN
        export KAMOTSU_EVIDENCE_CACHE="$work/cache-$name"
        "$work/kamotsu" --package "$pkg" build --release --unreviewed
        "$work/kamotsu" --package "$pkg" verify --unreviewed \
            --policy "$policy" "$artifact.ofuda" "$artifact"
        cp "$pkg/Kamotsu.lock" "$work/$name.lock"
        mv "$pkg/target" "$work/$name-first"
        "$work/kamotsu" --package "$pkg" build --release --locked --unreviewed
        cmp "$work/$name.lock" "$pkg/Kamotsu.lock"
        diff -qr "$work/$name-first/release/" "$pkg/target/release/"
        "$work/kamotsu" --package "$pkg" verify --unreviewed \
            --policy "$policy" "$artifact.ofuda" "$artifact"
        "$work/kamotsu" --package "$pkg" check
    )
    cp "$work/$name/coverage.json" "$work/release-$name/"
    sh "$study/contracts/linked.sh" "$work/kamotsu" "$work/proofs" "$work/release-$name" "$name"
done
```

`verify` replays every object without search or cache. The separate
[linked check](contracts/linked.sh) compares the cold report,
source pin, ordered goals, policies' capability sets, lock and evidence
bindings. These local S0 rehearsals do not grant specification approval.

## Reproduce the trials

Use Python 3.11 or newer and local clones containing the pinned Git objects.
The exporter creates a new directory for each package, verifies both the
upstream and patched trees and preserves local edits in the clones. From
the Makoto workspace root, run

```sh
set -eu
cargo build --release --locked --offline -p kamotsu
work=$(mktemp -d)
sh libraries/studies/host-callers/trials.sh "$work/trials"
sh libraries/studies/core.sh "$work/core"
for name in iroha iroha_config iroha_p2p
do
    python3 -B libraries/studies/host-callers/export.py "$name" "$work/$name"
    KAMOTSU_EVIDENCE_CACHE=off target/release/kamotsu --package "$work/$name/$name" \
        proof-coverage --report "$work/$name/coverage.json"
    sh libraries/studies/host-callers/report.sh "$work/trials" "$work/$name" --require-complete
done
sh libraries/studies/host-callers/report.sh "$work/trials" "$work/iroha" \
    --shared-with "$work/iroha_config" --shared-with "$work/iroha_p2p"
```

[trials.sh](trials.sh) builds the program that the report and the two
diagnostic scripts below run, and [core.sh](../core.sh) the tools that
regenerate the goals. [Bootstrap the toolchain](../../../toolchain/README.md#start-without-rust)
first, and set `BIN` when it is not in `target/toolchain`. The commands
in the rest of this study expect both in the same `work` directory.

The exporter prints the linked source tree digest. The report infers the
root from the sibling manifests and checks the current coverage against the
files on disk. It reconciles the compiler's translation and open-reason
counts with the individual rows. A replayed obligation needs a translation
and evidence profile. An open obligation needs a reason and no evidence.
After editing an export, rerun `proof-coverage` before
summarizing. These three trials use local library sources, manifests,
policies and proof scripts. If a future migration pulls in compiler-supplied
standard library sources, the inventory check will fail until it includes
those sources too.

The default trial uses `makoto-linear/4` with the strengthened contracts.
The historical `--original` and `--closed-tests` variants also apply the
0.2 scratch capability migration. This changes their source inventory
relative to the December 17 archives. Use `--original` at export time and omit `--require-complete` to reproduce
the historical open sets, including the older module diagnostics below.
To study closed test
assertions, add `--closed-tests` to `export.py`, `report.sh` and both
diagnostic scripts below. Leave the `proof-coverage` command unchanged.
After checking all pinned packages, the exporter selects
`makoto-linear/5` in the root manifest only. The reporting tools require
that profile in both the root manifest and the fresh coverage report.
Use a separate export directory for each profile.

For each eligible test assertion the new goal has a distinct digest.
The coverage row preserves the original claim in `modular_goal_digest`.
The `closed_test` translation checks a complete deterministic execution.
Its `test_reduction` records the steps and site visits. Zero visits means
execution skipped that assertion. A successful reduction establishes the
profiled test claim and leaves the original modular proof question open.

Give `report.sh` the new export and `--previous /path/to/old/coverage.json`
to compare by obligation ID. The earlier report may describe a different
source tree of the same package. A goal digest includes all definitions,
so a single edit can change every digest. The comparison separates unchanged
goals that closed from previously open IDs now replayed with a different
class or digest. A reopened ID fails the comparison in either case.
Add `--open-changes "$work/changes.tsv"` alongside `--previous` to write
a new file listing every ID entering or leaving the open set. Each row
gives both statuses, classes and goal digests. An absent current ID was
retired. Its old goal has no replay in the new inventory. A reopened ID
still fails the comparison after the file is written.
Use `--shared-with` to find IDs of the same class that remain open in
every named export. Each export is checked against its own sources.
The count with matching goal digests is reported separately.
Pass `--require-complete` to reject any open obligation, including those in
dependencies. A coverage report confers no release approval.
Unlike the earlier `report.py`, the report also refuses a package with an
empty name, a repeated JSON key, an ID without its class or goal digest and
a member of the wrong type, and `remaining.sh` a carriage return in its
table. Neither the prover nor `check.sh` writes such files.

To see whether the open goals are arithmetic checks or assertions, add
`--module signed_le --module rs16` to the report command. This shows
the selected modules in the primary export. The comparison and release
gate still include every module.

Test the reports and both diagnostic scripts on small exports with
`sh libraries/studies/host-callers/trials-test.sh "$work/trials"`.
The offline tests of the exporter and the drivers run with
`python3 -B libraries/studies/host-callers/test_report.py`.

## Specification and interpreter diagnostics

Use the [host diagnostic](diagnostics/) to regenerate the ordered goals,
check which public functions lack required examples and run the original
configuration tests with contract checking. After producing all three
reports, run

```sh
sh libraries/studies/host-callers/diagnostics/check.sh "$work/trials" "$work/core" \
    --all-regressions --open-goals "$work/open.tsv" "$work/iroha_config" "$work/iroha" "$work/iroha_p2p"
sh libraries/studies/host-callers/diagnostics/remaining.sh "$work/trials" \
    --open-goals "$work/open.tsv" --output "$work/remaining.md" \
    "$work/iroha_config" "$work/iroha" "$work/iroha_p2p"
```

The second command groups open goals by reason and source file and separates
test bodies from other items. Pass `--require-complete` to `check.sh`
to fail on either open goals or missing examples.
The ordinary coverage report only checks the proof inventory. To compare
the configuration export with the [recorded gaps](diagnostics/configuration.json)
and check path refusal before allocation, run

```sh
sh libraries/studies/host-callers/diagnostics/check.sh "$work/trials" "$work/core" \
    --config-regressions "$work/iroha_config"
```

The original regression check permits the historical open IDs.
The strengthened trial requires the complete ordered inventory and zero
open IDs. Every public function must have both forms of example.

The [framing checks](diagnostics/README.md#version-diagnostics-block-framing-and-peer-ids)
compare generated readers with the pinned originals and independent byte
calculations. They also exercise a separate local release of the complete
version library with its three dependencies.

## Reading earlier probe results

The individual module studies below began with the `--original` export.
Use that flag for the historical regression inventories and isolated
source mutations. They intentionally pin the old declarations. The
[complete modular run](#modular-contract-verification) uses the strengthened
tree and supersedes those open counts. The operator and transfer comparisons
also recognize the new exports.

## Byte libraries and client queries

Both callers use the catalog exports of `arrayvec`, `ctr`, `ed25519`,
`subtle`, `hex` and `sm4`. The client also uses `http` and `itoa`, and the
peer uses `chacha20`. The [standalone release checks](../../README.md#compatibility-libraries)
test the same bytes with 0.1 manifests. Both callers link the trial [GHASH](patches/ghash-4dc5572a-proofs.patch)
and [POLYVAL](patches/polyval-f01e4c27-proofs.patch) sources. The catalog
exports Subtle’s `differences` and `equal_bit` specifications for the
[CCM and GCM tag checks](diagnostics/README.md#stream-and-encoding-regressions).
The public executable signatures and the comparison loop are unchanged. Run
`sh libraries/studies/host-callers/check_field_hashes.sh KAMOTSU PROOFS EXPORT --sanitize`
on Apple ARM64 to build and independently verify both 0.1 closures and
check their cold locked rebuilds. Omit the flag for interpreter cases
and release checks alone. The accumulator contracts cover key preservation,
bounds, the unchanged state on invalid ranges and byte extraction. The
full update arithmetic still relies on vector comparisons.

The [interface checks](diagnostics/README.md#byte-and-client-interfaces)
include the account readers and all seven query and transport modules of
the client. The client now checks refusal on invalid signing parameters
before a caller can rely on an output buffer. Tests and examples exercise
idle stream cleanup, zero height, insufficient output capacity and
malformed replies without external traffic.

The [client request checks](diagnostics/README.md#client-requests-and-header-boundaries)
compare single-row and packed JSON, signed message and header sizes,
block subscriptions and the first complete HTTP header. The isolated
row comparison also exercises a local release and a locked rebuild.
The strengthened trial replays the original byte assertions.

## Reader boundaries and genesis

The [boundary checks](diagnostics/README.md#reader-boundaries-and-genesis)
cover 18 modules shared by the callers and three specific to each.
The data model now tracks the lengths of transaction fields, proof
attachments, block headers and signed payloads. The identifier readers
check both length fields of a compact chain label and the byte pairs
of an Ed25519 peer ID. ChainId decoding verifies the three compact
header layouts and the ASCII label grammar. Encoding requires space for
both prefixes and the label. The exact result and preservation proofs
cover all 228 ChainId obligations, including the nine original test
assertions that were previously open.

The [compact signature and nonce checks](diagnostics/README.md#compact-signatures-and-transaction-nonces)
cover two private readers. The signature reader accepts exactly 64
one-byte elements inside a 138-byte compact field. A present nonce
needs a nonzero four-byte little-endian value. An absent nonce still
uses zero internally. The eight-byte TTL reader keeps the generic
Norito path. The transaction contracts also give lower bounds for a
network match, an external entry point and a signed envelope.

In the client, copying a split response requires a valid join, a
bounded source span and sufficient destination space. The contract
specifies the copied byte on both sides of the join and preserves
the surrounding bytes. Both World writers check the 32 MiB limit,
account for the 40-byte frame header and preserve the destination
on refusal. A successful request has a path in the permitted ASCII
alphabet. Accepted account literals start with `0x` and use an even
number of lowercase hexadecimal digits. The size bounds include the
decimal timestamp, nonce and any challenge. The decimal writer reserves a byte for each
low digit before formatting the quotient. It writes the sign last. The
four public contracts prove the exact digits, a maximum of 40 bytes,
preservation of the surrounding bytes and an unchanged buffer on
insufficient space. All 420 obligations replay in both the standalone
0.1 library and the 0.2 consumer.

In the peer, genesis checks cover 48-byte keys, 96-byte proofs, the
31-member limit, the generation hash input, compact epoch framing and
the JSON cursors for fee exemptions. The runtime comparison uses an
independent encoding and treats the roster bytes as already authenticated.

## Shared readers and peer credit

The [linked comparisons](diagnostics/README.md#arithmetic-checksum-http-and-peer-regressions)
exercise the arithmetic, I105 network prefixes, checksum variants, HTTP
framing and credit messages in the exported consumers. The peer uses a
fixed 304-byte compact offer with six limits per array. Its admission
predicate checks all six classes and the private reservation policy.
The same offsets govern encoding and decoding. The separate Python
encoder checks each byte and recomputes the CRC on malformed offers.
The authority writer rejects equal peers and short outputs without
writing. The geometry frame takes 465 bytes, and the binding frame
takes 531. The [independent encoder](diagnostics/authority.py)
compares both ordered tuples including every header and checksum byte.

The two curve implementations use eight unsigned 32-bit limbs and a
64-bit multiply-add. The SM3 streaming interface rejects a cumulative
byte count above 2^61 − 1 and preserves the old state on failure. The
one-shot `sm3::digest` keeps this bound as a precondition. Its contract
specifies the 32 bytes obtained by appending the message to an empty
state and finalizing it. For a recoverable refusal
use `update` or `update_range` and check the returned Boolean.

## Signer bitmaps and account selection

The [signer and selector checks](diagnostics/README.md#signers-account-membership-and-row-selection)
cover committee arithmetic, packed lookups, certified account membership
and the peer relay. The signer contract requires the minimal byte width,
clear spare bits and exactly `n - (n - 1) / 3` set bits for 1–1,024 seats.
The global committee policy separately accepts the ten sizes from 4 to
31 congruent to 1 modulo 3. For certificates the membership search checks
at most 128 whole 32-byte keys. A declared count beyond the available
buffer fails even if the first key matches. Both verdict writers leave the
destination untouched for declared lengths below 45 or beyond the input.

## Consensus, transfers and hashing

The [linked reader checks](diagnostics/README.md#consensus-and-transfer-regressions)
exercise the original client and peer dependencies. They cover committee
sizes, ordered keys, signer counts, certificates, epoch changes, genesis
JSON and compact transfers. The probes compare the decoded values and
cursor positions, including on failure. The vote tests check the digest
before signature verification. The [BLAKE3 checks](diagnostics/README.md#blake3-stream-checks)
also run from a single pinned Git library with the bundled Rust outputs.

The transfer reader recognizes a single positive mantissa byte at scale
zero and the canonical 16-byte empty authority fee. It still decodes
larger quantities through the general path. Public routes must occupy
113 bytes, with a global space and a zero coordinator tag. These checks
and the typed instruction header guards let eight more transfer
assertions replay. The nine left open in the older trial now replay.

With both coverage reports, check the seven modules and run the source
mutations in a disposable copy of the client.

```sh
study=libraries/studies/host-callers/diagnostics
sh "$study/check.sh" "$work/trials" "$work/core" --consensus-regressions "$work/iroha" "$work/iroha_p2p"
sh libraries/studies/proofs.sh "$work/proofs"
sh libraries/studies/controls.sh target/release/kamotsu "$work/proofs" \
    "$work/iroha/iroha" "$work/iroha/coverage.json" "$study/controls/consensus.tsv"
sh "$study/roster.sh" target/release/kamotsu "$work/proofs" "$work/iroha/iroha"
```

The full trial gate includes each original test assertion and each
required public example. The [task list](../../../docs/native-proof-tasks.md#remaining-library-migrations)
tracks the open counts across all modules.

## Version dispatch, records and keyed directories

`version_wire` specifies which source span survives an unsupported version,
where a V1 body starts, and the exact changed and preserved bytes on encode.
`compact_record` tracks the cursor, failed reads, field and count bounds,
the exact frame extent, the magic byte and the single-byte length prefix
for fields shorter than 128 bytes. To exercise these two complete modules together
with their original tests, run

```sh
sh libraries/studies/proofs.sh "$work/proofs"
sh libraries/studies/host-callers/check_records.sh target/release/kamotsu "$work/proofs" "$work/iroha" --sanitize
```

Omit `--sanitize` outside Apple ARM64. The script assembles an isolated
library targeting Makoto 0.2 and requires its pinned source digest before
running the compiler. Its 2,980 obligations include 76 for version dispatch,
94 for compact records and 2,810 for dependencies in this context. The
local unreviewed release required no assumptions or capabilities. All 234
tests and examples agreed in the interpreter, native, ASan and TSan modes.
Independent verification accepted the release, the cold locked build
reproduced 2,983 files including the lock, and changing a count witness
while recomputing its public hashes failed arithmetic replay.

The complete exports also contain `version_diagnostic`, `keyed_schema`
and `keyed_lookup`. The directory producer checks the 34-byte installation
records, the 28-byte scratch slots and the variable-width output. The lookup
reader validates the same packed extents during selection and unpacking.
A successful `valid_requests` call establishes complete coverage of the
declared prefix, the table alphabet and the 256-byte table and 4,096-byte
key limits for every row. The ordering check still has only runtime
coverage. The client uses a separate `next_row` lemma to preserve the
precomputed capacity bound after each row is emitted.
Both readers propagate a refused BLAKE3 update to the enclosing operation.
They no longer assert that every update succeeds. The specification
examples include refusal of invalid lengths and distinguish
an absent row from a failed lookup. Each public function in these five
modules has both examples. The isolated release excludes the diagnostic and
the two keyed modules. Their remaining assertions stay in the full trials.

See the [record diagnostics](diagnostics/README.md#record-comparisons) to
compare the full linked readers with Rust deployment bundles and row proofs.
The same procedure works with a peer export.

## Arithmetic checks

From the workspace root, with the pinned `iroha_primitives`, `num_bigint`
and `norito` repositories available, run

```sh
cargo build --release --locked --offline -p kamotsu -p makotoc
python3 -B libraries/studies/host-callers/writers/check.py
sh libraries/studies/proofs.sh "$work/proofs"
sh libraries/studies/host-callers/rs16/check.sh target/release/kamotsu "$work/proofs" "$work/iroha_config" --controls
```

The [writer comparison](writers/check.py) extracts the old and new
`numeric_frame::write_int_word` and `quantity::write_bare` bodies.
Both use the new constructors and dependencies. The earlier scan gains
the checked invariant `n <= 64` and the earlier declarations gain rejection
contracts and examples. Their executable statements are unchanged.
The [independent encoder](writers/compare.py) constructs minimal signed
integers and computes CRC-64/XZ bit by bit. It checks the status, length
and complete destination of 24,156 calls, including the unused suffix and
the guards on each end. All 860 obligations in this isolated writer
library replay. The full trial also checks the original reader tests.

The [RS16 study](rs16/) separates native proof coverage, the integer
model of the geometry, and comparisons with pinned codewords. The full
trial inventory includes all six original RS16 tests, even where their
assertions are still open.

To exercise the original arithmetic and recovery checks, use any complete
export made with `--original`.

```sh
sh libraries/studies/host-callers/check_primitives.sh "$work/proofs" "$work/iroha_config"
```

The [runtime probe](check_primitives.sh) verifies the source digest of
the five-package closure and works on temporary copies. The 0.2 caller
selects the wide slice domain through a clock observation. The copied
0.1 modules retain all production bodies and public functions. All six
decimal and arithmetic operations have paired examples. Their contracts
cover alignment, comparison, addition, subtraction and count multiplication.
The decimal writer specifies the exact spelling and untouched suffix on
success. A refusal preserves the whole destination. The parser checks
span bounds and rejects leading zeroes. Each module
adds a range-checked case selector and two boundary examples.

The six RS16, two numeric frame and six quantity tests contain 47
original assertion sites. The probe removes three numeric frame proof
blocks and two decimal proof blocks, keeping each outer condition.
The checkout test compares the restored bodies to the pinned originals.
Each adapted test returns false on a failed condition,
including a missing value at any of seven guarded match arms. Three
additional invocations change the expected polynomial reduction, frame
length or monetary byte. All three must fail. The original linked trials
retain all tests. Seven RS16 assertions remain open. All numeric frame
and quantity obligations replay. The decimal proof uses the same byte
transition as the parser to establish the value at scale 28. The
writer contract then determines the length and every output byte.

Two additional probes compare the production arithmetic with Python integers.
Two further probes check Quantity and numeric frames with every contract enabled.

```sh
study=libraries/studies/host-callers/diagnostics
python3 -B "$study/decimal.py" "$work/iroha_config" --kamotsu target/release/kamotsu
python3 -B "$study/signed_residue.py" "$work/iroha_config" --kamotsu target/release/kamotsu
sh "$study/compare.sh" quantity "$work/iroha"
sh "$study/compare.sh" numeric_frame "$work/iroha"
```

The quantity parser consumes at most 155 bytes. Its specification folds
decimal digits through a 64-byte magnitude and checks the fractional scale,
format and overflow. The comparison checks every magnitude byte and the scale
for 2,236 values and refusal for 4,473 more inputs. Each accepted quantity
is written to both a 156-byte and a four-byte buffer. The probe checks
the returned length, canonical spelling and untouched suffix on success.
All 1,122 short-buffer refusals must preserve the entire buffer.

The signed numeric frame reader computes the remainder starting from the
sign extension and checks the high bytes first. The second probe checked
130,752 negative inputs, including all one- and two-byte encodings, against
both the earlier magnitude algorithm and signed integer arithmetic. The
numeric writer preserves the unused suffix and records a four-byte
little-endian length.

The [numeric frame probe](diagnostics/numeric_frame.mkt) supplies 3,288
cases to the linked reader. It selects the original input directly at
offset zero and tests nonzero offsets with unrelated surrounding bytes.
The trial makes `frame::declared` and `frame::valid` visible to other
specifications. The pinned Norito catalog export remains unchanged.
The new acceptance clauses cover canonical zero-offset integers and
negative decimals. The comparisons also cover quantities and positive
decimals. Complete replay of the current contracts does not establish
an equivalence for every parser input.

The [Quantity probe](diagnostics/quantity.mkt) checks 12 calls
on the linked package, including a carry into the sign bit, a borrow across
63 bytes, multiplication by the maximum 64-bit count and a 155-byte decimal
spelling. Subtracting equal amounts at scale 28 forces all 28 reductions.
The wide quotient model keeps each column's remainder for the next column.
Run it with `sh diagnostics/compare.sh quantity EXPORT`, where EXPORT is the
client or peer export. The earlier interpreter run recorded 919,663 held
checks in the configuration export.

## Field and digest checks

Run the [three dependency checks](fields/README.md) with
`libraries/studies/host-callers/fields/check.sh`. The same 0.2 consumer uses
the full slice domain for each pinned library and its trial revision.
The isolated study left seven BLS assertions, four Edwards assertions and one
BLAKE2 assertion open. They replay in the strengthened linked exports. All safety obligations in these three modules replay.
All 24 original tests remain in the complete host trials.

The study also executes the test conditions separately, compares the
compiled functions with independent implementations, and verifies
two isolated releases. Use `--module bls_min_pk --module edwards --module
blake2` with `report.sh` to examine these same modules in a complete
caller.

## Operator policy overlays

After the configuration export, run the [operator comparison](operator/).

```sh
python3 -B libraries/studies/host-callers/operator/check.py \
    --kamotsu target/release/kamotsu "$work/iroha_config"
```

It checks 545 overlays across 525 scenarios and exercises all six
original operator tests in a separate native driver. All 13 previously
open assertions about policy selection, source inheritance and rejection
replay in the complete strengthened configuration trial.

## Network identity checks

Run `sh libraries/studies/host-callers/check_network_id.sh KAMOTSU PROOFS "$work/iroha_config"`
on the exported configuration tree. The [probe](check_network_id.sh)
copies the parser and the original network identity test into an isolated
package. The CRCs of the four new inputs were computed independently. Each
checks the exact accepted body span before testing the network ID.
Uppercase `F` sets the marker bit. Lowercase `f`, non-hex `G` and the
even byte ending in `2` must fail with their checksums intact. The nine
assertions are part of the probe's 213 obligations.

## What changed

* [Iroha client](patches/iroha-5205a260-services.patch) moves socket traffic
  to the stream API. A request and response share a 120-second absolute
  deadline after connection and any TLS handshake. The scratch allocation
  in `fetch_batch` uses `alloc`. The public argument and result types
  are unchanged. The parser checks offsets before subtracting or copying
  spans. Tests cover origin spelling, literal loopback, port limits,
  delimited headers and malformed rows.
* [Configuration](patches/iroha_config-3fa2b89a-services.patch) requires
  `fs` for the source graph and `alloc` for the bounded scratch buffers.
  Both readers reject an empty, truncated or overlong path before
  allocating the 8 MiB arena and 256 KiB path workspace. The nine root
  functions have paired examples.
  Its decoder uses both the count and the per-index bounds established
  by the graph reader. The updated contracts cover the policy groups,
  rejection of invalid digest spans and decoding a checked network ID.
  The two fixed BLAKE2b projections use one bounded input buffer. Their
  digest equivalence to the prior streaming form is outside these contracts.
* [Peer](patches/iroha_p2p-28192e81-services.patch) separates file writes
  from stream transfers. The first argument of `soranet_session::connect`
  and `credit_session::{open, send, receive}` is now an absolute
  `deadline: u64` measured in milliseconds on the steady clock. The
  production session needs the compiler's BLS signing contract.

The [proof task list](../../../docs/native-proof-tasks.md#linked-contract-models-on-2026-12-18)
records the package totals and the remaining generalization work. The isolated parser
and driver checks cover only the named components. No live peer or external
network is needed for these proof commands.

## Closed-test verification

An export with `--original` measures the earlier modular implications
under `makoto-linear/4`. To qualify those programs with the
[closed-test rule](../../../kotowari/A3-native-linear.md#6-closed-test-assertions),
use separate fresh exports. Only the root proof profile changes. Each
assertion keeps its ID. On an eligible test assertion,
`modular_goal_digest` identifies the original statement and `goal_digest`
identifies the new one. A `closed_test` receipt establishes all visits in
the specific linked implementation. It gives no proof for a replacement
implementation that merely satisfies the same contracts.

Run from the workspace root using one frozen build. This sequence measures
coverage without a cache, requires every goal and example to pass, then
qualifies local unreviewed releases. Each verifier reads the complete
source closure and the serialized evidence. Use the same compiler for the
entire sequence, even if the checkout changes.

```sh
set -eu
cargo build --release --locked --offline -p kamotsu
study="$PWD/libraries/studies/host-callers"
work=$(mktemp -d)
cp target/release/kamotsu "$work/kamotsu"
mkdir "$work/home"
sh "$study/trials.sh" "$work/trials"
sh "$study/../core.sh" "$work/core"
for name in iroha iroha_p2p iroha_config
do
    python3 -B "$study/export.py" --closed-tests "$name" "$work/$name"
    (
        export PATH=/usr/bin:/bin:/usr/sbin:/sbin HOME="$work/home"
        export KAMOTSU_EVIDENCE_CACHE=off
        "$work/kamotsu" --package "$work/$name/$name" proof-coverage \
            --report "$work/$name/coverage.json"
    )
    sh "$study/report.sh" "$work/trials" "$work/$name" --closed-tests --require-complete
done
sh "$study/diagnostics/check.sh" "$work/trials" "$work/core" --closed-tests --all-regressions \
    --require-complete --open-goals "$work/open.tsv" \
    "$work/iroha_config" "$work/iroha" "$work/iroha_p2p"
for name in iroha iroha_p2p iroha_config
do
    cp -R "$work/$name" "$work/release-$name"
    pkg="$work/release-$name/$name"
    policy="$pkg/Kotowari.toml"
    if [ "$name" = iroha ]; then policy="$study/diagnostics/client-policy.toml"; fi
    artifact="$pkg/target/release/$name"
    (
        export PATH=/usr/bin:/bin:/usr/sbin:/sbin HOME="$work/home"
        export KAMOTSU_EVIDENCE_CACHE="$work/cache-$name"
        "$work/kamotsu" --package "$pkg" build --release --unreviewed
        "$work/kamotsu" --package "$pkg" verify --unreviewed \
            --policy "$policy" "$artifact.ofuda" "$artifact"
        cp "$pkg/Kamotsu.lock" "$work/$name.lock"
        mv "$pkg/target" "$work/$name-first"
        "$work/kamotsu" --package "$pkg" build --release --locked --unreviewed
        cmp "$work/$name.lock" "$pkg/Kamotsu.lock"
        diff -qr "$work/$name-first/release/" "$pkg/target/release/"
        "$work/kamotsu" --package "$pkg" verify --unreviewed \
            --policy "$policy" "$artifact.ofuda" "$artifact"
    )
    bash formal/lean/audit/NativeProof/closed_test_receipt.sh \
        --controls --ofuda "$artifact.ofuda"
done
```

The peer and configuration trials include their verifier policies. The
client has no package policy file. Its [local verifier policy](diagnostics/client-policy.toml)
matches the exported manifest's `alloc`, `net`, `rand` and `time` ceiling.
Omitting `--policy` on the client exercises a separate negative control.
The verifier replays every proof and then rejects `alloc`, `net`, `rand` and
`time` with `O0916`. Keep the local policy separate from the sources.
These checks do not grant specification approval or change catalog pins.
