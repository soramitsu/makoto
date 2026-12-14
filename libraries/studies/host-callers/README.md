# Remaining host callers

These three [trial exports](sources.toml) use the Git revisions in the
[main catalog](../../sources.toml). The two direct host callers are
`iroha` and `iroha_p2p`. The peer depends on `iroha_config`, which also
has to move to 0.2 so it can link the 0.2 reader and wipe operation.
All three still have open proof obligations. The catalog's ordinary
`--export-services` command leaves these trials out. All three use the same
0.1 [arithmetic dependency patch](patches/iroha_primitives-47c9baa9-proofs.patch),
[field and digest patches](fields/) and the
[catalog big integer library](../../README.md#compatibility-libraries).
Only the three host packages can be selected as trial roots.

## Reproduce the trials

Use Python 3.11 or newer and local clones containing the pinned Git objects.
The exporter creates a new directory for each package, verifies both the
upstream and patched trees and preserves local edits in the clones. From
the Makoto workspace root, run

```sh
set -eu
cargo build --release --locked --offline -p kamotsu
work=$(mktemp -d)
for name in iroha iroha_config iroha_p2p
do
    python3 -B libraries/studies/host-callers/export.py "$name" "$work/$name"
    KAMOTSU_EVIDENCE_CACHE=off target/release/kamotsu --package "$work/$name/$name" \
        proof-coverage --report "$work/$name/coverage.json"
    python3 -B libraries/studies/host-callers/report.py "$work/$name"
done
python3 -B libraries/studies/host-callers/report.py "$work/iroha" \
    --shared-with "$work/iroha_config" --shared-with "$work/iroha_p2p"
```

The exporter prints the linked source tree digest. The report infers the
root from the sibling manifests and checks the current coverage against the
files on disk. After editing an export, rerun `proof-coverage` before
summarizing. These three trials use local library sources, manifests,
policies and proof scripts. If a future migration pulls in compiler-supplied
standard library sources, the inventory check will fail until it includes
those sources too.

Give `report.py` the new export and `--previous /path/to/old/coverage.json`
to compare by obligation ID. The earlier report may describe a different
source tree of the same package. A goal digest includes all definitions,
so a single edit can change every digest. The comparison separates unchanged
goals that closed from previously open IDs now replayed with a different
class or digest. A reopened ID fails the comparison in either case.
Use `--shared-with` to find IDs of the same class that remain open in
every named export. Each export is checked against its own sources.
The count with matching goal digests is reported separately.
Pass `--require-complete` to reject any open obligation, including those in
dependencies. A coverage report confers no release approval.

To see whether the open goals are arithmetic checks or assertions, add
`--module signed_le --module rs16` to the report command. This shows
the selected modules in the primary export. The comparison and release
gate still include every module.

Run the offline inventory and comparison tests with
`python3 -B libraries/studies/host-callers/test_report.py`.

## Specification and interpreter diagnostics

Use the [host diagnostic](diagnostics/) to regenerate the ordered goals,
check which public functions lack required examples and run the original
configuration tests with contract checking. After producing all three
reports, run

```sh
python3 -B libraries/studies/host-callers/diagnostics/check.py \
    "$work/iroha_config" "$work/iroha" "$work/iroha_p2p"
```

Pass `--require-complete` to fail on either open goals or missing examples.
The ordinary coverage report only checks the proof inventory. To compare
the configuration export with the [recorded gaps](diagnostics/configuration.json)
and check path refusal before allocation, run

```sh
python3 -B libraries/studies/host-callers/diagnostics/check.py \
    --config-regressions "$work/iroha_config"
```

The regression check permits the recorded open IDs and missing example
pairs. The strict release check continues to refuse them.

## Arithmetic checks

From the workspace root, with the pinned `iroha_primitives`, `num_bigint`
and `norito` repositories available, run

```sh
cargo build --release --locked --offline -p kamotsu -p makotoc
python3 -B libraries/studies/host-callers/writers/check.py
python3 -B libraries/studies/host-callers/rs16/check.py --controls
```

The [writer comparison](writers/check.py) extracts the old and new
`numeric_frame::write_int_word` and `quantity::write_bare` bodies.
Both use the new constructors and dependencies. The earlier scan gains
the checked invariant `n <= 64` and the earlier declarations gain rejection
contracts and examples. Their executable statements are unchanged.
The [independent encoder](writers/compare.py) constructs minimal signed
integers and computes CRC-64/XZ bit by bit. It checks the status, length
and complete destination of 24,156 calls, including the unused suffix and
the guards on each end. This comparison covers the writers in isolation.

The [RS16 study](rs16/) separates native proof coverage, the integer
model of the geometry, and comparisons with pinned codewords. The full
trial inventory includes all six original RS16 tests, even where their
assertions are still open.

To exercise the original arithmetic and recovery checks, use any complete
export or omit the last argument to export just the five dependencies
from pinned Git revisions.

```sh
python3 -B libraries/studies/host-callers/check_primitives.py \
    --kamotsu target/release/kamotsu "$work/iroha_config"
```

The [runtime probe](check_primitives.py) verifies the source digest of
the five-package closure and works on temporary copies. The 0.2 caller
selects the wide slice domain through a clock observation. The copied
0.1 modules retain all production bodies and public functions. All six
decimal and arithmetic operations have paired examples. Their contracts
cover refusal of noncanonical operands, invalid spans and leading zeroes.
A failed decimal write preserves the entire destination. Each module
adds a range-checked case selector and two boundary examples.

The six RS16, two numeric frame and six quantity tests contain 47
assertion sites. Each adapted test returns false on a failed condition,
including a missing value at any of seven guarded match arms. Three
additional invocations change the expected polynomial reduction, frame
length or monetary byte. All three must fail. The original linked trials
retain all tests and 34 open assertion obligations in these modules.

## Field and digest checks

Run `python3 -B libraries/studies/host-callers/fields/check.py --controls`
for the [three dependency checks](fields/). The same 0.2 consumer uses
the full slice domain for each pinned library and its trial revision.
There are seven open BLS assertions, nine Edwards assertions and 20
BLAKE2 assertions. All safety obligations in these three modules replay.
All 24 original tests remain in the complete host trials.

The study also executes the test conditions separately, checks the C
and native results against independent implementations, and verifies
two isolated releases. Use `--module bls_min_pk --module edwards --module
blake2` with `report.py` to examine these same modules in a complete
caller.

## Operator policy overlays

After the configuration export, run the [operator comparison](operator/).

```sh
python3 -B libraries/studies/host-callers/operator/check.py \
    --kamotsu target/release/kamotsu "$work/iroha_config"
```

It checks 545 overlays across 525 scenarios and exercises all six
original operator tests in a separate native driver. The complete
configuration trial retains 13 open assertions about policy selection,
source inheritance and rejection.

## Network identity checks

Run `python3 -B libraries/studies/host-callers/check_network_id.py "$work/iroha_config"`
on the exported configuration tree. The [probe](check_network_id.py)
copies the parser and the original network identity test into an isolated
package. Python computes independent CRCs for four new inputs. Each
checks the exact accepted body span before testing the network ID.
Uppercase `F` sets the marker bit. Lowercase `f`, non-hex `G` and the
even byte ending in `2` must fail with their checksums intact. The nine
assertions are part of the probe's 213 obligations.

## What changed

* [Iroha client](patches/iroha-5205a260-services.patch) moves socket traffic
  to the stream API. A request and response share a 120-second absolute
  deadline after connection and any TLS handshake. The scratch allocation
  in `fetch_batch` still uses `io`. The public argument and result types
  are unchanged. The parser checks offsets before subtracting or copying
  spans. Tests cover origin spelling, literal loopback, port limits,
  delimited headers and malformed rows.
* [Configuration](patches/iroha_config-3fa2b89a-services.patch) requires
  `fs` for the source graph and `io` for the bounded scratch buffers.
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

The [proof task list](../../../docs/native-proof-tasks.md#remaining-library-migrations)
records the package totals and the first open families. The isolated parser
and driver checks cover only the named components. No live peer or external
network is needed for these proof commands.
