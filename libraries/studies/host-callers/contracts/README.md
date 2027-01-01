# Linked contracts

[Export and verify the three roots](../README.md#modular-contract-verification)
with Python 3.11 or newer. The services catalog first exports the pinned Git
trees and both existing patch layers. This directory then adds the
following guarantees to that private export.

## General guarantees

- [HTTP](httparse.patch) connects header and line scans to their first
  delimiters, specifies response fields and chunk sizes, and proves
  prefix preservation in the parser loops.
- [Bech32](bech32.patch) connects the encoded prefix, case checks and
  checksum to the input. It also covers invalid characters and capacity.
- [Configuration](iroha_config.patch) specifies byte and prefix comparisons,
  decimal parsing, control bounds and policy classification helpers.
- [Transfers](iroha_data_model.patch) specify authority fee headers and
  asset bytes, fixed rejection envelopes and the fee calculation for
  unit rates and 32-bit meters. The latter uses an exact integer fast
  path. Other prices continue through the decimal calculation.
  [Quantity](iroha_primitives.patch) exposes the existing integral encoding
  and [Norito](norito.patch) specifies the compact checksum at an offset.

These changes alone replayed 22,101/22,227 client, 26,144/26,303 peer
and 12,527/12,559 configuration obligations. The original test functions
are byte-identical. The linked transfer comparison exercises truncations,
tag mutations, quantities and all UUID version and variant pairs.

## Pure models for all admissible inputs

[models.tsv](models.tsv) binds 182 pure functions to the algorithms in
the previously checked releases. Each row contains a qualified function
name and the digest of its reachable executable Core, including callees,
borrowed constants, type layouts and mutable writes. The client imports
144 rows, the peer 166 and configuration 51. Shared functions have the
same pin in every export. The [exporter](__init__.py) uses these fixed
pins and the [scratch capability patches](scratch/). It never generates
pins or reads test inputs to choose a model.

The [model rule](../../../../kotowari/A3-native-linear.md#pure-contract-models)
fixes the result and mutable outputs on every input satisfying the
preconditions. A changed branch requires review even if no test reaches
it. The reference is deliberately strict. An equivalent rewrite can also
change the digest. A matching definition alone cannot establish compliance
with a separate protocol or cryptographic standard.

To review an already validated Core image, use the self-hosted
[model writer](../../../../toolchain/learn/identity/src/graph.mkt).
This example checks the 11 pins present in the Norito fixture. Run it
from the repository root after bootstrapping.

```sh
work=$(mktemp -d)
sh toolchain/learn/identity/build.sh target/toolchain/makoto-seed "$work/identity"
mkdir "$work/graphs"
pins=libraries/studies/host-callers/contracts/models.tsv
core=crates/makoto-core/tests/golden/norito.core.json
cut -f1 "$pins" | "$work/identity" review "$core" "$work/graphs" > "$work/rows"
test "$(wc -l < "$work/rows")" -eq 11
awk -F '\t' '$1 ~ /^(encoder|frame)::/ || $1 == "sha256::schema_hash" || $1 == "sha2::digest"' \
    "$pins" | diff -u - "$work/rows"
```

`review` lists each matching name once in sorted order. It skips names
absent from this package and refuses to replace a different saved graph.
Use `"$work/identity" model "$core" 44` for the canonical bytes of
`encoder::start` or `digest` in place of `model` for its pin.
This review assumes the supplied image came from the checked program.
It cannot validate a source tree or verify a release.

To inspect all three source exports from the repository root, export
the packages to `$work` and run

```sh
study=libraries/studies/host-callers
sh "$study/contracts/models.sh" "$work" "$work/models"
```

The [inspector](models.sh) has the Makoto front end check each package,
then runs `review` on the Core program it prints. The union of the rows
has to equal the 182 reviewed pins. It writes canonical JSON under each
digest in `$work/models/graphs`. Function zero is the root. Compare the
old and proposed graphs before changing a pin. The inspector leaves the
source and pins unchanged. Set `TOOLS` to reuse the programs that
[core.sh](../../core.sh) builds.
Use the [release procedure](../README.md#modular-contract-verification)
to check actual source and evidence.

## Symbolic callers

The [symbolic caller check](symbolic.sh) makes a disposable copy of an
export and appends a private, ordinary function for each pinned model.
Each function calls its model twice on arbitrary inputs satisfying the
preconditions. Both calls may share immutable borrows. Owned values and
mutable referents have separate parameters, equal at entry. One assertion
compares the results and **all** final mutable referents together.

From the repository root, use a fresh directory and an immutable compiler.
The reports for these augmented programs are separate from release coverage.

```sh
set -eu
work=$(mktemp -d)
cp -R target/makoto "$work/compiler"
sh libraries/studies/proofs.sh "$work/proofs"
contracts=libraries/studies/host-callers/contracts
sh "$contracts/symbolic-test.sh" "$work/proofs"
for name in iroha_config iroha iroha_p2p
do
    python3 -B libraries/checkout.py --export-services "$name" "$work/$name"
    sh "$contracts/symbolic.sh" "$work/compiler/bin/kamotsu" "$work/proofs" "$work/$name" "$name" \
        --report "$work/$name.symbolic.json" --release "$work/$name.symbolic"
done
```

Omit `--release` for coverage alone. With a new release directory, the
runner also performs two independent verifications with the evidence
cache disabled, checks the capability policy and proof bytes, and
requires a byte-identical locked rebuild. The artifacts are unreviewed.

The check compares both source trees, requires a distinct assertion for
every imported model and verifies the original ordered IDs and classes
after removing the new callers. It also checks the replay counts and
the [exact set of symbolic assertions](inventory.json). The latter is
SHA-256 of the sorted assertion IDs, each terminated by one line feed.
Of 361 paired calls, 311 assertions used the symbolic selector and
50 used ordinary proofs. Another 42 obligations checked preconditions.
The [symbolic rule](../../../../kotowari/A3-native-linear.md#symbolic-callers)
can prove equal outputs even for a body too large to expand. Some assertions
already follow from ordinary contracts. The [compiler regressions](../../../../toolchain/package-tests/proof-symbolic.sh)
also exercise the values computed by a branching model, repeated writes,
false postconditions, changed evidence and incomplete expansion.

## Historical regression vectors

These 4,095 equations exercise the same 182 functions independently of
the model selector. [equations.sh](equations.sh) builds the generator with
the Makoto tools in `BIN`, checks the SHA-256 of the whole table and writes
it. Add `--test` to run the generator's own tests first.

```sh
study=libraries/studies/host-callers
sh "$study/contracts/equations.sh" > "$work/equations"
python3 -B "$study/export.py" --vectors "$work/equations" iroha NEW_DIRECTORY
kamotsu --package NEW_DIRECTORY/iroha proof-coverage
```

Repeat the last two commands for `iroha_config` and `iroha_p2p`. The catalog
export contains no finite contract tables.

| Source | Equations | Construction |
| --- | ---: | --- |
| [BLAKE2](blake2_equations.mkt) | 418 | Apply the [compression function](../diagnostics/reference.mkt) to each prefix from the start |
| [BLAKE3](blake3_equations.mkt) | 3,092 | Independent compression, chunk stack, key derivation and extended output |
| [Operator settings](operator_equations.mkt) | 15 | Read the fixture documents line by line and construct each settings snapshot |
| [Ledger records and hashes](ledger_equations.mkt) | 115 | Encode compact authorities and an asset query, compute BLAKE2b and SHA-256 digests and reduce Merkle subtrees from their leaves |
| [Resource response](frame_equations.mkt) | 80 | Render nested compact fields, compute CRC-64/XZ and locate the block, world and key bytes in the completed frame |
| [Other boundaries](equations.tsv) | 375 | Explicit typed input and output vectors, grouped by callee |

None of these modules uses the libraries it describes. Python versions with
`hashlib` and `tomllib` wrote the same table, byte for byte. They are in the
history at revision `924fb0a69`.

The ledger reference constructs the 79-byte authority from the fixture key.
It tests every truncated extent, the exact extent, an extra byte, an
out-of-bounds extent and two invalid tags. The query uses the same encoding
with a second key. The Merkle reference reconstructs the complete storage
after each append, including the bytes retained in inactive slots.

The resource reference builds one 212-byte packet from nested records.
It derives 43 encoder transitions and 37 reader equations, including
14 split positions with the same reused tail buffer. Its span lookup
requires each selected byte sequence to occur exactly once in this fixture.

The 375 explicit equations were collected from the original implementations
and are regression specifications. Treat them as compatibility commitments
at those inputs. A matching case does not establish agreement with an
external standard or correctness on unlisted inputs. The compiler checks
all equations against the current Core, even if no test uses them.
At a caller, a missing equation prevents the finite propagation. Ordinary
precondition, safety, loop and return proofs are still required.

The [inventory](inventory.json) binds the original sources, the general
patches and the complete model export. The final catalog digest also
covers file modes and auxiliary files. All roots use `makoto-linear/4`.
The [linked check](linked.sh) binds the independently verified
evidence back to the corresponding cold coverage report. With
a review file as its last argument it also compares a candidate subject against the release
interfaces, root policy digest, capabilities and transitive module lists.
The catalog runner checks the file digest against `kamotsu check`.
These checks confer no approval. The
[soundness audit](../../../../docs/native-proof-soundness.md#pure-contract-models-under-profile-4)
describes the trusted steps.

## Negative controls

The [catalog runner](../../../../scripts/check-services-libraries.sh)
runs these checks automatically for `iroha_config` and `iroha`, as the last
part of the [linked check](linked.sh). For an isolated rerun use
`sh libraries/studies/host-callers/contracts/linked.sh KAMOTSU PROOFS EXPORT NAME`,
where `EXPORT` holds the packages, `coverage.json` and the built release of
`NAME`, and `PROOFS` is the program of [proofs.sh](../../proofs.sh). The
client must fail verification
without its explicit policy for precisely `alloc`, `net`, `rand` and `time`.

On disposable configuration exports, audit
`operator_profile::configured_staking_commit_and_lease_controls` with
`kamotsu --package PATH prove --native-proofs --item ITEM`. Removing
the model on `initial` reopens all four assertions. Changing the
expected timeout from 1001 to 1002 reopens only `s8.assert.1`.
Changing the backend literal in the implementation of `initial` fails generation
with `U0009`. These edits are separate controls, each starting from the
unmodified export. The [native regression](../../../../toolchain/package-tests/proof-models.sh)
also mutates the evidence, adds a new input and checks that an edit to an
unused branch in a nested helper invalidates the original pin.
