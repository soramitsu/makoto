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

## Exact guarantees at finite inputs

Where a caller requires a particular vector, the function declaration
also specifies the complete input tuple, return value and final state
of each mutable parameter. See the [language rule](../../../../kotowari/A3-native-linear.md#finite-function-contracts).
The declarations have no test IDs, expected assertion values, program
counters or proof weights.

| Source | Equations | Construction |
| --- | ---: | --- |
| [BLAKE2](stream_blake2.py) | 418 | Recompute each prefix and cross-check its digest with `hashlib` |
| [BLAKE3](stream_blake3.py) | 3,092 | Independent compression, chunk stack, key derivation and extended output |
| [Operator settings](operator_reference.py) | 15 | Parse the fixture documents with `tomllib` and construct each settings snapshot |
| [Ledger records and hashes](ledger_reference.py) | 115 | Encode compact authorities and an asset query, compute hashes with `hashlib` and reduce Merkle subtrees from their leaves |
| [Resource response](frame_reference.py) | 80 | Render nested compact fields, compute CRC-64/XZ and locate the block, world and key bytes in the completed frame |
| [Other boundaries](equations.tsv) | 375 | Explicit typed input and output vectors, grouped by callee |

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

[Export code](__init__.py) uses the union of 4,095 equations on 182
functions, selecting the same rows for each shared module. It checks
[the source tree](inventory.json) before the general patches, after them
and after adding the cases. All three manifests remain on `makoto-linear/4`.
The [receipt comparison](receipt.py) binds the independently verified
evidence back to the corresponding cold coverage report. With
`--review FILE` it also compares a candidate subject against the release
interfaces, root policy digest, capabilities and transitive module lists.
The catalog runner checks the file digest against `kamotsu check`.
These checks confer no approval. The
[soundness audit](../../../../docs/native-proof-soundness.md#finite-contracts-under-profile-4)
describes the trusted steps.

## Negative controls

The [catalog runner](../../../../scripts/check-services-libraries.py)
runs [these checks](controls.py) automatically for `iroha_config` and
`iroha`. For an isolated rerun use `python3 -B libraries/studies/host-callers/contracts/controls.py --kamotsu TOOL PACKAGE`,
where `PACKAGE` contains the exported configuration manifest or the
client manifest and its built release. The client must fail verification
without its explicit policy for precisely `net`, `rand` and `time`.

On disposable configuration exports, audit
`operator_profile::configured_staking_commit_and_lease_controls` with
`kamotsu --package PATH prove --native-proofs --item ITEM`. Removing
the equation on `initial` reopens all four assertions. Changing the
expected timeout from 1001 to 1002 reopens only `s8.assert.1`.
Changing the initial 4,096-byte zero buffer to ones fails generation
with `U0009`. These edits are separate controls, each starting from the
unmodified export. The [native regression](../../../../crates/kamotsu/tests/native_proofs.rs)
also mutates evidence and checks a different implementation that satisfies
the same contract.
