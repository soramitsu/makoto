# Host trial diagnostics

[Export the trial packages](../README.md#reproduce-the-trials) and produce
their coverage reports first. From the workspace root, run

```sh
python3 -B libraries/studies/host-callers/diagnostics/check.py \
    "$work/iroha_config" "$work/iroha" "$work/iroha_p2p"
```

The [runner](check.py) builds the Makoto front end, goal generator,
interpreter and [inspector](inspect.mkt) from this checkout with
[core.sh](../../core.sh). [Bootstrap the toolchain](../../../../toolchain/README.md#start-without-rust)
first, and set `BIN` when it is not in `target/toolchain`. Use a fixed
source revision for the compiler and the diagnostic. The optional
`--tools DIR` takes a directory that `core.sh` has already filled.
Pass `--require-complete` to fail when a report has open proof obligations
or the package specification check has outstanding requirements.

For the default [strengthened trials](../README.md#modular-contract-verification),
use `--modular-contracts --require-complete`. The runner checks the exact
source trees, ordered IDs and classes, the public function counts and the
configuration suite against [the inventory](../contracts/inventory.json).
`--all-regressions` recognizes those same trees automatically. To repeat
an older probe that pins the previous source bytes, use `--original` in
the export command. The scoped inventories below refer to that version.

Add `--all-regressions` to check every applicable baseline after a single
inventory regeneration per export. This checks the configuration baseline
and both path refusals for `iroha_config`. For each caller it checks records,
consensus, shared readers, streams, reader boundaries and byte and client
interfaces. The [client](linked-iroha.json) and [peer](linked-iroha_p2p.json)
inventories pin the ordered IDs and classes across the full program
and the number of public functions. They list the allowed gaps outside
those scopes. A new open obligation or missing example fails the check
even if a different one closed. Use `--require-complete` to reject
every remaining gap.

Add `--open-goals "$work/open.tsv"` for a tab-separated inventory of all
pending goals. Each row gives the trial, root or dependency scope, item
kind, source location, class, obligation ID, goal digest and open reason.
The diagnostic looks up the kind of each item in the compiled Core
program. It checks the order
against the coverage report. The file includes all modules even when a
regression check selects only some of them.

To turn the TSV into a [file-level report](remaining.py), give the
exports in the same order used to write the TSV. For example, after
running the command above with `--open-goals "$work/open.tsv"`, run

```sh
python3 -B libraries/studies/host-callers/diagnostics/remaining.py \
    --open-goals "$work/open.tsv" --output "$work/remaining.md" \
    "$work/iroha_config" "$work/iroha" "$work/iroha_p2p"
```

The report checks the complete sequence of open IDs, classes, goal
digests, scopes and reasons against each export. It counts affected tests
separately from the obligations in them. The class table counts each ID
once, listing all its classes when they differ across programs. With
multiple exports the overlap table groups IDs by the exact set
of programs where it remains open. It flags counts of IDs with different
classes, digests or reasons. The reason table counts each obligation once
in its program. The report uses the item kinds
and locations from the compiler's TSV and checks that each source
coordinate exists. A caller's precondition obligation can link to
the callee's specification. Keep the Markdown file and exports in
the same relative locations for the source links to work.

## Reading the results

For each export the runner computes the package tree from the files on
disk. The [inspection script](inspect.sh) compiles the original package to
Core, regenerates every goal and compares the ordered IDs, classes and
goal digests to the report. It uses the recorded replay outcomes for this
diagnostic. Run `proof-coverage` to reproduce those outcomes. The script
cannot certify a release.

## The drivers

Each comparison below pairs a Python script, which computes the inputs
and the expected results on its own, with a Makoto driver of the same
name. [driver.sh](driver.sh) links the driver with the modules of the
exported package that it reaches and compiles both with `makoto-checked`.
No Rust, Cargo or interpreter is involved.

* Every contract of the linked modules becomes a check in the program.
  A false one stops it with status 101. The script first runs the
  program with a false contract and requires that stop.
* NAME`-tests` runs every original test of the linked modules, without
  network access where the system can deny it. For each example it checks
  that the contract admits or forbids the stated outcome. It does not call
  the function. The scripts pin the numbers of both.
* `check.py` calls the functions. For the client and the peer it runs the
  examples of every module that a driver compares, in the [case
  runner](../../cases.mkt), and requires the stated outcome from the run.
  The strengthened client has 571 such examples and the peer 575. Of these,
  286 and 288 state an outcome, and every run returned it. The others state
  an outcome that the contract must exclude. Repeat this after each change
  of an export, because the driver scripts do not start it.
* A private function is reached through an accessor that a file in
  [access](access) adds after its module. The original text stays as it is.
* The compiler cannot turn some examples into a check, for example one
  that compares two results of an opaque type. The accessor file of such
  a module lists each of these examples and calls the function in a test
  of its own. The build stops when this list differs from the compiler's.
  For an example with `!=`, `admits` or `forbids` the call compares the
  results only. It does not show which other values the contract allows.
* An accessor file can also restate a clause of a contract that the
  compiler does not accept, with an equivalent one that it does accept,
  and it states how often the clause occurs. Two files need this.
  [poly1305](access/poly1305.mkt) writes out a comparison of its five
  words with zeros. [httparse](access/httparse.mkt) names the empty range
  of a window shorter than three bytes, because the compiled check stops
  at a range that ends below zero.
* The peer drivers `shared`, `peer_bytes` and `relay` link code that can
  sign with BLS and open TLS connections. They need OpenSSL and `blst`,
  named by `OPENSSL_PREFIX` and `MAKOTO_BLST_PREFIX`. The comparisons do
  not call either library.
* `makoto-checked` stops a contract that recurses deeper than 1024. Six
  probes go deeper, for example through every byte of a frame. Their
  drivers name the limit in a `Depth` line. Five use the values that the
  interpreter used before. `shared` ran there with the default limit and
  needs 2048 here, for an HTTP header of 1,075 bytes. The line applies to
  the driver only. The original tests and examples keep the default. The
  scripts start a driver with the largest stack that the system allows.
* A single program can hold several drivers. Build it with `sh driver.sh
  PACKAGE SOURCE_TREE PROGRAM NAME ...` and pass it as `--driver FILE`
  to each script. It refuses another source tree or an unknown name.

The numbers of checks held in this file were counted by the interpreter
that the earlier Rust drivers used. A compiled driver has no such count.

The [inspector](inspect.mkt) takes each public function's example records
from the Core program and evaluates the package's specification rules over
the complete linked program. O0913 concerns a positive example. O0914 concerns a negative
example for a function without a singleton exemption. The output
distinguishes two situations.

* **missing** means that even crediting every generated obligation would
  leave the requirement unmet.
* **open** means that proving the existing obligations could meet it.

The second evaluation only classifies the diagnostic. It changes no
evidence or policy. A release also has to meet each dependency's own
policy and the verifier's requirements. The example counts overlap across
the three exports.

## Configuration regression checks

With the same exported configuration tree and its coverage report, run

```sh
study=libraries/studies/host-callers/diagnostics
python3 -B "$study/check.py" --config-regressions "$work/iroha_config"
python3 -B "$study/numeric_frame.py" "$work/iroha_config"
python3 -B "$study/controls.py" --kamotsu target/makoto/bin/kamotsu "$work/iroha_config"
```

The [baseline](configuration.json) pins the ordered IDs and classes as
the SHA-256 of UTF-8 rows `id<TAB>class<LF>`. The diagnostic checks the
actual goal digests against the current program. A new open ID or example
gap fails the comparison even if another one closed. The check pins
171 public functions separately from the test and example counts, so
removing an entry point while keeping the same case count fails.
Closing a recorded gap is allowed.
`--require-complete` remains the gate for zero gaps.

The [controls](controls.py) change one reader guard, policy boundary,
default, quantity decision or original assertion at a time in a temporary
copy. All 26 edits must retain the ordered obligation IDs and classes.
They reopen 29 goals. Three reversed assertions check the decimal scale,
output length and bytes. Reversing the invalid RS16 marker result must
preserve all three earlier gaps in the same test. Eight edits check the
outer frame assertions individually, including the two formerly open
claims whose IDs moved after insertion of proof steps.
The leading-zero, digit and invalid-comparison edits each reopen two
postconditions. The carry divisor edit reopens an assertion and the
remaining ten edits each reopen one postcondition. Every failure must report K0201.

To run just the reader boundary checks, use `check.py --check-paths`
with the exported configuration directory. No coverage report is needed.
The diagnostic sets the interpreter's scratch budget to zero to observe
the first allocation before any filesystem access. For each reader it
tests seven buffer sizes and eight requested prefix lengths, including
4095, 4096 and the largest 64-bit word. Each rejected 38 malformed
lengths and reached allocation on 18 valid lengths. A valid prefix may
be shorter than its buffer.

Without the early checks even an empty path exhausted the 2 MiB default
workspace. Valid-length calls still need an 8 MiB arena and a 256 KiB
path buffer. The zero-budget run stops at allocation and does not test
file contents.

## Configuration execution

The [frame probe](numeric_frame.py) independently constructs three wire
formats with a bitwise CRC-64/XZ and minimal signed little-endian
integers. It exercises widths through 64 bytes, both sign boundaries,
scale 28 and rejection of scale 29, redundant sign bytes, negative
quantities, decimal trailing zeroes, altered schemas, individual changed
bytes and invalid offsets. Each of the three exports agreed on 3,288
results. A prebuilt [driver](numeric_frame.mkt) must match the linked
tree and execute all 3,288 calls.

For `iroha_config` the [case runner](../../cases.mkt) additionally
interprets the constants, tests and examples of the original linked
program. It refuses an open item outside the executed test list. Every test and example must run
successfully within the default limits. Failed, unknown or ill-defined
checks, unexplored ghost branches and dropped records all fail the run.

The Apple ARM64 trial ran 98 tests and 348 examples in 43,529,383 steps.
The interpreter recorded 8,013,433 held checks. The 17 test bodies
containing the 32 open assertions accounted for 905,826 of these checks.
These counts include dynamic checks of contracts, invariants and other
obligations throughout the callees. A passing test can take just one
branch of an assertion's proof context. The native proof obligations
remain open.

## Record comparisons

After exporting the client and peer and generating coverage reports, run

```sh
study=libraries/studies/host-callers/diagnostics
python3 -B "$study/check.py" --record-regressions "$work/iroha" "$work/iroha_p2p"
python3 -B "$study/controls.py" --kamotsu target/makoto/bin/kamotsu "$work/iroha"
```

The [record baseline](records.json) covers version dispatch, diagnostics,
compact records, keyed lookup and keyed schema. It checks ordered IDs and
classes and rejects newly open goals or missing examples in those modules.
The full diagnostic still reports the other modules. Use `--require-complete`
for the entire export. The client controls change one expression each,
including the version tag, cursor advance, maximum key length, binary search
result, output extent, signed remainder and numeric word prefix. Each must
reopen its recorded obligation and preserve the original ID order.

The inputs and expected results of these two tests come from Iroha's own
Rust data model and Norito. They are recorded in `schema_vectors.gz` and
`lookup_vectors.gz`, and the runners check them against the SHA-256 pins
of the original Rust runs before replay. The files of those runs were not
kept. The recorded ones were rebuilt from the generators' specification
and accepted only because they match the pins byte for byte. Each command
accepts either client or peer.

```sh
python3 -B "$study/schema.py" "$work/iroha"
python3 -B "$study/lookup.py" "$work/iroha"
```

* The [directory probe](schema.py) checked 97 cases. The 15 successes
  matched the complete directory and every untouched suffix byte. Refusals
  preserved the entire output, including when one byte short of space.
  Inputs include three descriptor orders, initial values up to 65,536 bytes,
  duplicate namespaces, an empty selection, wrong pins, shortened extents
  and changed bytes with fresh checksums.
* The [lookup probe](lookup.py) checked 1,172 single-row cases and 60 batches.
  It matched six successes including all 32 rows of the valid batch. It checks
  the presence bits, original byte ranges and values, including present empty
  values and absence. Mutations cover truncation, mismatched pins, corruption
  after resealing and malformed selections.

Both drivers check the contracts of every case, including the full
32-row reply and the largest initial value. The interpreter recorded
1,818,015 successful directory checks and 10,589,186 successful lookup
checks per export. A driver reporting a sample fails the comparison.

Norito's checksum specification recurses once per byte. The lookup driver
allows a depth of 16,384. The directory driver allows a depth of 70,000.
These limits apply to the probes only. Finite comparisons do not close
source obligations.

## Byte and client interfaces

Use fresh linked exports with coverage. The interface baseline includes
seven common modules and seven more modules in the client. The existing
shared, stream and boundary baselines track SM3, hex, Ed25519 verification
and decimal formatting. Use `--all-regressions` to check them together.

```sh
diag=libraries/studies/host-callers/diagnostics
python3 -B "$diag/check.py" --interface-regressions "$work/iroha" "$work/iroha_p2p"
for root in iroha iroha_p2p
do
    for probe in bytes controllers interface_cases
    do
        python3 -B "$diag/$probe.py" "$work/$root"
    done
    python3 -B "$diag/controls.py" --interfaces "$work/$root"
done
python3 -B "$diag/field_hash.py" "$work/iroha_p2p"
```

* [Byte operations](bytes.py) run all 65,536 ordered byte pairs for
  equality and both selector values. The driver also checks range
  overflow and storage that is too short for the claimed capacity.
  It compares signature components and wire bytes across 256 patterns
  and rejects the wrong lengths. There are 204,872 calls per export.
* [Counter and authority checks](controllers.py) compare 144 counter
  blocks and 162 account reads, including offsets, key prefixes,
  changes of length width and refusal on a short destination.
* [Client and signature cases](interface_cases.py) check key derivation
  and every output byte of the signature for RFC 8032 test 1. The empty
  message is a zero-length prefix of a nonempty buffer. The second vector
  verifies both as a complete message and at an offset between sentinel
  bytes. The client also executes 12 tests and 60
  examples. Network operations use inputs rejected before connecting.
  Pass `--ed-rfc FILE` and `--queries FILE` to reuse the compiled drivers.
* [Field vectors](field_hash.py) generate 384 GHASH and 384 POLYVAL
  rows using carryless products and polynomial reduction. Each stream
  must reproduce the SHA-256 of the corresponding pinned RustCrypto
  reference output. The 3,488 calls include padded segments, empty and
  invalid ranges and doubling. A match checks those inputs only.
* [Source edits](controls.py) must preserve the ordered IDs and classes
  in each selected item and reopen the specified goals. One edit relaxes
  the one-shot SM3 bound by a single byte in the specification. The other
  edits change executable operations in disposable copies.

Two separate arithmetic checks use Lean 4.30.0 on the maintainer's path.

```sh
lean "$diag/HexPositions.lean"
python3 -B "$diag/arithmetic.py" "$work/iroha"
```

[HexPositions](HexPositions.lean) proves the equivalence of the
per-input pair and per-output digit formulas under the same length
condition. [Decimal](Decimal.lean) models two-limb division, recursive
reservation of each low digit, signed magnitude and the exact resulting
buffer. Its unsigned theorem covers every allowed exclusive limit,
including insufficient space. The [runner](arithmetic.py) checks the
implementation, lemma and specification hashes for a manual correspondence
review and runs Lean and `leanchecker`. The native proof runs independently
of this model.

## Reader boundaries and genesis

Use the two linked exports and their coverage reports. The first command
also writes all open obligations outside the selected modules.

```sh
diag=libraries/studies/host-callers/diagnostics
kamotsu="$PWD/target/makoto/bin/kamotsu"
python3 -B "$diag/check.py" --boundary-regressions --open-goals "$work/readers.tsv" \
    "$work/iroha" "$work/iroha_p2p"
for root in iroha iroha_p2p
do
    python3 -B "$diag/controls.py" --boundaries --kamotsu "$kamotsu" "$work/$root"
    for suite in blocks transactions boundaries signature nonce
    do
        python3 -B "$diag/$suite.py" "$work/$root"
    done
done
python3 -B "$diag/domain.py" "$work/iroha"
python3 -B "$diag/peer_bytes.py" "$work/iroha_p2p"
python3 -B "$diag/formation.py" "$work/iroha_p2p"
```

The [client](boundaries-iroha.json) and [peer](boundaries-iroha_p2p.json)
baselines check ordered IDs and classes across 21 modules each. Both
include the two keyed readers in the [record baseline](records.json).
The [controls](controls.py) change one expression at a time, including
the timestamp digit limit, path and account alphabets, message separators,
challenge length, split point, copy offset, World size limit, compact
signature count, markers and value bytes, verifier state, nonce weights
and sentinel, ChainId prefix transition, allowed quantity scale, upper bound
on the positive single-byte mantissa, empty fee tag, peer key offset,
attachment end and signature range. The three peer edits change two key
strides and a fee cursor guard. Each must preserve the ordered item inventory and reopen its recorded IDs.

The drivers compare results and check the dynamic contracts. They also
run the tests and examples of the linked modules. To reuse a driver from
the same compiler build, pass `--driver FILE` to its Python script.

* [Blocks and identifiers](blocks.py) compare 1,520 calls per program.
  A separate unsigned LEB128 writer generates the nested lengths for
  every legal label size from 1 through 128. The comparisons include
  truncation, altered lengths, short buffers, untouched bytes and
  Ed25519 peer ID tag and separator changes.
* [Receipts and certificates](transactions.py) compare 84 fee sources
  and 84 executed transaction frames per program. Python computes the
  marked BLAKE2b digests and the compact certificate length and CRC.
  The inputs straddle both compact length changes and hash blocks.
* [Deployment prefixes](domain.py) exercise all 256 initial bytes in
  the compact length reader and the client verifier. The verifier runs
  in genesis mode and with both odd and even network tags. Each case
  checks the entire state, including the hash. Each refusal is retried
  to confirm that failure persists. The 1,463 calls include 54 cursor
  and gas checks on empty and truncated batches up to `usize::MAX`.
* [Peer records](peer_bytes.py) check 15 length prefixes, every single-bit
  X25519 output and the all-zero output. A separate Python implementation
  builds 24 ChaCha20-Poly1305 and XChaCha20-Poly1305 records across
  message and associated data boundaries. The 392 calls include rejected
  short buffers and changes to either end of the authentication tag.
  The driver checks every byte of the destination on success and failure.
* [Request and range checks](boundaries.py) compare 26 SHA-512 digests
  of the encoded point, key and selected message, with and without
  leading bytes. A synthetic BLAKE3 state at its last block exercises
  20 calls, including empty and reversed ranges, refusal on the first
  byte, and refusal after a single successful byte.
  The probe compares the entire state after each call. Repeat the
  [Rust record comparisons](#record-comparisons) for end-to-end results.
* The same driver in the client checks 480 GET and POST messages and
  headers across all timestamp widths, 1,408 signed and unsigned decimal
  writes, 64 split copies, 11 contiguous and 88 split responses,
  67 contiguous World writes and 349 split World writes. The World
  cases cross all 25 pairs of endpoints with all five joins of a
  four-byte input. They include empty and reversed spans, invalid joins,
  maximum offsets, exact and short buffers and a longer interior span.
  Every check compares the complete destination, including unused bytes.
  Malformed responses include ones with recalculated checksums.
* [Genesis](formation.py) checks ordering, duplicates, a full roster,
  prefix pins and fee cursors up to `usize::MAX`. Python builds the
  generation and epoch bytes independently. Keys and proofs are opaque
  inputs to a previously authenticated roster. The probe compares
  the complete 1,198-, 1,843- and 7,003-byte frames and context digests
  for 4, 7 and 31 members. Each case includes refusal when one byte
  short. Counts of 32 and `usize::MAX` leave a sentinel output unchanged.
  The 859 comparison calls use a specification depth of 8,192 to evaluate
  the recursive frame checksum. The four tests and 18 examples use the
  default depth.

### Client requests and header boundaries

Start with the [linked client export and coverage report](../README.md#reproduce-the-trials).
Use the same compiler build throughout. The sanitizer run requires Apple ARM64.
Omit `--sanitize` for the interpreter and release checks alone.

```sh
diag=libraries/studies/host-callers/diagnostics
bin="$PWD/target/makoto/bin"
for suite in selection subscription boundaries shared
do
    python3 -B "$diag/$suite.py" "$work/iroha"
done
python3 -B "$diag/row_compare.py" "$work/iroha" --makotoc "$bin/makotoc" \
    --kamotsu "$bin/kamotsu" --sanitize
python3 -B "$diag/controls.py" --requests --kamotsu "$bin/kamotsu" "$work/iroha"
python3 -B "$diag/wire_models.py" --controls
```

* [Row selection](selection.mkt) checks 700 direct calls and 831 batch
  calls. For a single row the output takes `36 + table_len + 2 * key_len`
  bytes. The table uses ASCII letters, digits, underscore and dot.
  The key can contain any byte. An empty key selects a cell.
* [Generated C](row_compare.py) checks 35,834 cases against compact
  JSON from Python. It exercises all byte values in three name positions,
  every key byte, both extents, the 8,484-byte maximum, exact and short
  destinations, and unused input and output bytes. The comparison
  copies the pinned single-row packing algorithm and adds its prior
  length and refusal contract. Both paths use the trial batch writer
  for row contents. The original unannotated batch and copy loops have
  17 open obligations and are excluded from this comparison.
  The isolated library includes the actual selectors, the linked
  validator and eight examples. It excludes network calls and the
  application tests, which run in the linked interpreter. Its local
  `--unreviewed` release verifies 263 obligations and reproduces 266
  files. Changing the row writer's bounds evidence to zero weights and
  updating its address must still fail arithmetic replay.
* [Subscription frames](subscription.mkt) checks a bitwise CRC64-XZ
  against the published check value and constructs all 49 frame bytes
  separately. It checks 363 subscriptions and 318 height paths across
  105 heights, including every one-bit value and decimal transitions.
  The six original Torii tests and 30 examples run first.
* [Signed requests](boundaries.py) checks all 20 decimal widths at
  short, exact and spare capacities. GET messages and headers add 157
  and 287 fixed bytes respectively. POST adds 150 and 185. Add the
  path or account length and the actual timestamp width in each case.
  A short buffer can contain a partially written message.
* [Source controls](controls.py) check the exact effects of 21 edits on
  29 distinct obligations. They preserve item IDs and classes. Reversing
  a proven length assertion makes the subsequent byte loop unreachable.
  The control checks all original gaps first and still requires any
  earlier open byte assertions in the changed item.

The last command uses Lean 4.30.0 and `leanchecker`. The [single-row
model](SingleRow.lean) compares staged writes with a packed batch of one
for arbitrary inputs. It proves the lowercase JSON bytes, refusal and
untouched suffix assuming contiguous copies and ordered hexadecimal
writes. The [header model](HeaderEnd.lean) proves that the first-delimiter
contract agrees with the recursive scan and that a framing digit inside
the header satisfies the former input-wide condition. These models
assume correspondence to the source. Five row edits and two header
edits must each fail at their designated theorem.

### Version diagnostics, block framing and peer IDs

Use the measured client and peer exports. The native checks use the same
frozen compiler binaries with Lean and elan off the path. The comparison
drivers take the original packages from the pinned Git revisions. Pass
`--prior PATH` to supply an exported original package instead. Omit
`--sanitize` outside Apple ARM64.

```sh
diag=libraries/studies/host-callers/diagnostics
bin=$PWD/target/makoto/bin
python3 -B "$diag/controls.py" --framing --kamotsu "$bin/kamotsu" "$work/iroha"
python3 -B "$diag/block_compare.py" "$work/iroha_p2p" --makotoc "$bin/makotoc"
python3 -B "$diag/peer_compare.py" "$work/iroha_p2p" --makotoc "$bin/makotoc"
python3 -B "$diag/version_compare.py" "$work/iroha" --makotoc "$bin/makotoc" \
    --kamotsu "$bin/kamotsu" --sanitize
```

Each comparison builds an isolated library containing the old and new
entry points. It calls the generated C using the 64-bit library ABI.
A separate calculation supplies expected values, including malformed
inputs. The comparison libraries themselves are disposable.

* [Version diagnostics](version_compare.py) build the nested fields from
  the inside out. The reference reader looks for a canonical encoding
  with the supplied total length. At 114 payload bytes the outer field
  has length 127. At 115 it needs two length bytes. The inner length
  changes width at 120. The driver checks 32,592 reads and 1,939 writes
  per implementation, including every header byte substitution at five
  lengths, overlong prefixes, offset and capacity failures, destination
  guards and the next change to three length bytes.
* [Block framing](block_compare.py) checks both option readers on 393,589
  spans, including every pair of initial length digits. It checks 5,363
  confidential digests covering all 32 presence masks, truncations and
  substitutions in the ten-byte minimum. The original loop gets one
  invariant to prove refusal on empty input. The count helper is checked
  separately on 8,192 inputs against the original shift and bitwise OR.
* [Peer IDs](peer_compare.py) compare 74,040 records including all 66,045
  single-byte substitutions across the three supported widths. The
  decoder checks the count, tag, element lengths, key bytes and compressed
  secp256k1 prefix. A late failure discards the partially filled local
  key. Successful decoding alone establishes neither point validity nor
  possession. The driver also recovers the four original executable tests
  after removing the new proof annotations.

With `--kamotsu` the version driver separately copies the complete
`iroha_version`, `norito`, `sha2` and `simdutf8` packages from the trial.
Only the root toolchain selection changes to Makoto 0.2 and
`makoto-linear/4`. This run excludes comparison wrappers, verifies the
local `--unreviewed` release, checks a cold locked rebuild and requires
rejection of a readdressed zero-weight proof. The [source controls](controls.py)
reopen 22 distinct obligations with 17 edits in the client. They also
require the original ID order and classes.

The [version](VersionDiagnostic.lean), [block option](BlockOption.lean)
and [peer](CompactPeer.lean) models use the [canonical compact encoding](CompactSignature.lean).
They check the short diagnostic header and span, both short option
lengths and the three peer formats at arbitrary offsets where applicable.
The block model assumes the canonical reader for longer lengths. The
version model allows arbitrary payload bytes. The Makoto copy loop has
its own proof. Run `python3 -B "$diag/wire_models.py" --controls` with
Lean 4.30.0 and `leanchecker` on the path. These independent theorems do
not establish correspondence with the compiler or generated C.

### Compact signatures and transaction nonces

The [signature driver](signature.mkt) runs the linked private decoder
against [491 independent inputs](signature.py). It checks the exact
64 output bytes on success. The canonical field length is 136, encoded
as `88 01` in hexadecimal. Its body starts with the eight-byte
little-endian count 64. All 64 following elements have a one-byte
length marker and one data byte. The cases include every truncation,
surplus bytes, noncanonical lengths and changes at every byte position.
This check stops before cryptographic verification.

The [nonce driver](nonce.mkt) makes 3,318 calls across the fixed, compact
and dense layouts. It compares each of the 256 possible values in every
byte position with a sum of digits. The driver frames the options itself,
without the library's encoder. It checks absent options, present zero,
malformed extents, extra bytes and the unchanged eight-byte TTL path.
A false contract stops both drivers.

The [independent signature model](CompactSignature.lean) proves that
the canonical variable-length field and element relation is equivalent
to the fixed offsets for all byte inputs, lengths and results. It also
proves uniqueness of the output. This is a theorem about the mathematical
relations. The driver and emitted C checks exercise the actual code.

The [nonce model](Nonce.lean) proves the four-byte result equals
the generic little-endian sum and fits in a `u32`. It distinguishes a
missing option from a present zero for every byte sequence, length,
offset and child span. It takes the span from the unchanged layout
decoder as an input. Neither model establishes compiler correctness.

Run the [model check](wire_models.py) with the pinned Lean tools on
`PATH`. It rechecks the compiled modules and inspects the assumptions of
11 theorems for these readers and ten for the
[signer, membership and relay models](#signers-account-membership-and-row-selection).
The [framing checks](#version-diagnostics-block-framing-and-peer-ids) add
13 more theorems. The reader controls change the signature prefix, high-byte weight, child
extent and handling of a present zero.

```sh
python3 -B "$diag/wire_models.py" --controls
```

The [compiled comparison](wire_compare.py) takes the old readers from
the pinned Git revision and the new ones from either linked export.
It checks the two original file digests before extracting the routines.
The temporary `wire` library includes the two original test cases, the
signature lemmas and four public comparison wrappers. The old routines
get distinct names and an empty-input refusal postcondition. Run on
Apple ARM64 from the workspace root with matching compiler binaries.
Kamotsu uses `--unreviewed` for a local rehearsal. The resulting Ofuda
covers only the isolated library and its dependencies.

```sh
sh toolchain/driver/build.sh target/toolchain/makoto-seed target/makoto
python3 -B "$diag/wire_compare.py" "$work/iroha" \
    --makotoc "$PWD/target/makoto/bin/makotoc" \
    --kamotsu "$PWD/target/makoto/bin/kamotsu" --sanitize
```

Pass `--prior PATH` for a local copy of the original pinned `iroha_data_model`
package. Omitting `--kamotsu` and `--sanitize` runs the C comparison alone.
Each implementation sees 39,777 signature and 40,455 option inputs.
The driver compares option tags, values, the input slice and surrounding
bytes. It substitutes all 255 other byte values at every position of a
138-byte signature and varies option widths, tags, lengths and endpoints
in all three layouts. These comparisons check the extracted routines.
The entire client and peer must still pass their separate release checks.

Two [source edits](controls.py) target the resource envelope test while
it still has eight open assertions. One weakens the index invariant and
the other reverses the short-tail check. Both have to preserve the eight
existing gaps and the full ordered inventory. Each has to reopen exactly
its own previously proved obligation.

## Stream and encoding regressions

Run from the workspace root with the two measured exports. Keep the
compiler and the libraries used to build the drivers at one revision.

```sh
diag=libraries/studies/host-callers/diagnostics
kamotsu=target/makoto/bin/kamotsu
python3 -B "$diag/check.py" --stream-regressions --open-goals "$work/streams.tsv" \
    "$work/iroha" "$work/iroha_p2p"
for root in iroha iroha_p2p
do
    python3 -B "$diag/streams.py" "$work/$root"
    python3 -B "$diag/controls.py" --streams --kamotsu "$kamotsu" "$work/$root"
done
for probe in indices ciphers lattice
do
    python3 -B "$diag/$probe.py" "$work/iroha_p2p"
done
```

The [client](streams-iroha.json) and [peer](streams-iroha_p2p.json)
baselines fix the ordered IDs and classes in nine and eighteen modules
respectively. They allow improvements to the listed proof and example
gaps. The hex decoder proves the exact value of every completed pair
and the first invalid digit. It preserves the suffix from the first
incomplete pair. Two lemmas in the all-byte test connect the alphabet
to the inverse nibble calculation and recover the original byte.
The stream runs include all six SM4 examples and four examples of
marked digests for complete and prefix inputs. Clearing the low-bit
marker reopens the postcondition of `iroha_hash::mark`. The [source controls](controls.py)
edit one function at a time in a disposable copy. Every original ID in
that function must replay before the edit. The edited item must keep
the same ordered inventory and reopen exactly the expected IDs with
K0201. The TSV includes the entire linked program.

Each reference script accepts `--driver FILE` for a prebuilt driver.
The driver refuses a source tree other than its own. The scripts require
the expected comparison counts even when a driver exits successfully. The
stream transcript must also report all 19 tests and 60 examples in the
client or 20 tests and 70 examples in the peer. These checks use synthetic
inputs or published test material and need no network services.

* [Streaming and wire checks](streams.py) compare all 25 lanes of five
  initial states for each of the 25 supported Keccak-p round counts.
  For each input, Keccak-f must match the full 24 rounds. Requests for
  25 or `usize::MAX` rounds must fail without changing any lane. These
  140 calls are included in the 2,002 client and 2,101 peer comparisons.
  The suite also covers SHA-3, Keccak-256 and SHAKE.
  The [driver](streams.mkt) checks split writes and reads, invalid ranges
  and output preservation. It tries every byte in both positions of a
  hex pair. A separate BLAKE2b model rebuilds all 68 successive Merkle
  roots by reducing whole levels. Inputs include an empty range with a
  nonzero offset and exact 128- and 256-byte messages. The peer also
  checks all three SoraNet parameter sets, including malformed embedded
  coefficients with a recomputed digest.
* The same driver checks 12 CCM associated-data length prefixes with
  sentinel bytes and 28 parameter selections, including the largest
  fitting payload for every supported nonce width. It compares 175 CCM
  and 37 GCM tag decisions. Cases cover every legal tag width, exact
  extents, insufficient data, the largest offset, low and high bits
  changed at every position and two identical differences that would
  cancel in an XOR reduction.
* [Argon2 addressing](indices.py) uses unbounded integers and the original
  rank formula. The [driver](indices.mkt) checks 63 ranks, 17,808 block
  addresses and 165 little-endian word operations. Large configurations
  exercise address arithmetic without allocating the corresponding memory.
* [Stream and authenticator vectors](ciphers.py) cover 30 ChaCha20 and
  HChaCha20 cases, including counter exhaustion, and 150 multipart
  Poly1305 messages. The [driver](ciphers.mkt) checks five Argon2id
  digests on one to four lanes with exact and spare workspace, plus
  11 refusals. One additional call encrypts a single byte into a
  524,304-byte destination, the size of the peer session scratch space.
  The contract compares the whole unchanged suffix. The interpreter needed
  a raised step limit for this call. The compiled driver has no such limit.
  The retained digests come from the pinned Rust reference, the locked
  project `argon2/conformance` of the export. This repository cannot build
  it. To compare with it again, build it with the tools of that library and
  add `--rust-reference FILE`.
* [Lattice vectors](lattice.py) check the digests of both upstream
  answer files before decoding them. The [driver](lattice.mkt) checks
  packing at widths 1 through 16, independent polynomial evaluation,
  rounding, ML-KEM-768 key and ciphertext operations including implicit
  rejection, and ML-DSA-65 verification including offset ranges.

```sh
python3 -B "$diag/ciphers.py" "$work/iroha_p2p"
```

### Tag comparisons and CCM lengths

The [Lean model](TagComparison.lean) proves that folding byte differences
with OR and testing the final byte accepts exactly matching in-bounds
ranges. A change at any covered position rules out acceptance. For CCM
the width must be valid for the cipher. The model also proves that
shifting away the available length bytes leaves zero exactly when the
payload fits. A separate decoder recovers every 64-bit associated-data
length from its two-, six- or ten-byte prefix and leaves an arbitrary
following sequence untouched. Consequently two different lengths cannot
encode the same byte stream even with different suffixes.

To recheck the model with the toolchain in `formal/lean`, run

```sh
tmp=$(mktemp -d)
cp libraries/studies/host-callers/diagnostics/TagComparison.lean "$tmp/"
(
    cd formal/lean
    export LEAN_PATH="$tmp"
    lean --root="$tmp" -DwarningAsError=true -o "$tmp/TagComparison.olean" "$tmp/TagComparison.lean"
    leanchecker TagComparison
)
```

This mathematical model assumes the stated byte operations and their
correspondence to the Makoto declarations. Native replay checks the actual
source contracts. Six assertions about the RFC 8998 encryption and tag
vectors still require proofs across CCM and GCM.

The runtime comparisons cover finite inputs. The contracts cover
bounds, selected results and preservation properties. General digest
equivalence, constant-time execution and live peer operation remain
outside this measurement.

## Arithmetic, checksum, HTTP and peer regressions

Use the Python interpreter that produced the exports. The byte comparisons
also need SM3 in Python's `hashlib`. Run the following from the workspace root.

```sh
diag=libraries/studies/host-callers/diagnostics
kamotsu=target/makoto/bin/kamotsu
python3 -B "$diag/check.py" --shared-regressions "$work/iroha" "$work/iroha_p2p"
for root in iroha iroha_p2p; do
    python3 -B "$diag/shared.py" "$work/$root"
    python3 -B "$diag/controls.py" --shared --kamotsu "$kamotsu" "$work/$root"
done
python3 -B "$diag/authority.py" "$work/iroha_p2p"
```

The [client](shared-iroha.json) and [peer](shared-iroha_p2p.json)
baselines bind the ordered obligation IDs and classes of the selected
modules. They permit only the listed open assertions. Every public
function must have both forms of example.
They reject any additional gaps, including an old proof that reopened
while a different obligation closed. The full trial still has to pass
`--require-complete`.

The [reference generator](shared.py) and [driver](shared.mkt) compare
the exact linked program with independent expected values. Pass `--driver
FILE` to reuse a driver built with the frozen compiler. The driver checks
the source digest, and its tests program runs all original tests and
checks every example of the linked modules against its contract. A false
contract stops either one.

* Each curve gets 64 boundary pairs and 64 deterministic samples. The
  oracle uses Python integers for comparison, addition, subtraction
  and Montgomery multiplication by the inverse of 2^256 modulo the
  field prime. It also checks offset parsing and a multiply-add whose
  exact result is the largest unsigned 64-bit integer.
* The public verification cases use the generator as both the public
  point and nonce point. Each signature must accept its original input
  and reject a one-bit edit. The SM2 check independently reconstructs
  the identity hash and reads a message between two sentinel bytes.
  SM3 digest comparisons cover both sides of the padding and block
  boundaries through 255 bytes.
* For Bech32 and Bech32m the generator computes padded five-bit groups
  and the six checksum symbols. Cases cover maximal lengths, upper and
  mixed case, damaged checksums and short buffers. Every mutable call
  compares the entire destination, including unused bytes. I105 checks
  the three named networks and decimal prefix width changes.
* The client checks all 256 possible name bytes and the lowercased name
  or unchanged destination on failure. It classifies each value byte
  after both an ASCII and an opaque prefix. The 685 delimiter windows
  include every CR/LF string through eight bytes, invalid starts and
  lengths, overlapping matches and a partial delimiter beyond byte
  1,000. The driver checks status codes 0 through 1000, hexadecimal
  chunk lengths through 17 digits and every truncation of six responses.
  The 338 response cases include conflicting framing, decimal overflow
  and 65,536-byte bodies with 51-, 512-, 513- and 1,075-byte headers.
  The fixed-length digit must lie within the header. All cases run
  with the default specification depth. The comparison rejects older
  drivers that skipped the long windows or the long response.
* The peer compares all five record kinds and two valid credit offers
  byte for byte. It changes counts, capacities and maximum sizes in
  each class and checks the private reservations. Every invalid offer
  has a recomputed CRC so a checksum failure cannot hide acceptance of
  invalid geometry. Additional cases corrupt sealed frames and check
  sorted profile insertion, full capacity, duplicates and dirty padding.
* [Peer authority](authority.py) compares 112 calls including both
  frame sizes, peers differing in each of 48 positions, reversed
  sender and receiver, identical peers and short buffers. The
  [driver](authority.mkt) compares every destination byte. The unit
  tests independently check both published commitment digests.

These comparisons exercise public test data. They
do not run live network sessions, establish constant-time execution,
or certify all inputs. The [source edits](controls.py) separately
check the open proof IDs and diagnostic codes for each changed item.

## Consensus and transfer regressions

Run these commands with the complete client and peer exports. The first
two commands need the corresponding coverage reports. The probes need
only the exported source directories. Use `--driver FILE` with a probe
to reuse its matching driver.

```sh
study=libraries/studies/host-callers/diagnostics
python3 -B "$study/check.py" --consensus-regressions --open-goals "$work/callers.tsv" \
    "$work/iroha" "$work/iroha_p2p"
python3 -B "$study/controls.py" --consensus --kamotsu target/makoto/bin/kamotsu "$work/iroha"
for name in iroha iroha_p2p
do
    python3 -B "$study/consensus.py" "$work/$name"
    python3 -B "$study/epoch.py" "$work/$name"
    python3 -B "$study/transfer.py" "$work/$name"
    python3 -B "$study/genesis.py" "$work/$name"
done
```

The [baseline](consensus.json) checks the ordered IDs and classes in
seven modules and rejects new open goals or example gaps. Each of the
nine [source edits](controls.py) must reopen its recorded obligations
without changing the item's ordered IDs. The edits cover a short JSON
escape, exhausted nesting depth, zero cadence, the next instruction
offset, UUID version, body offset, key width, signature extent and maximum
chunk count. They reopen twelve obligations in total. A separate front-end
control calls the specification-only empty roster from executable
`epoch_boundary::successor` code and requires E0600 at that line.

### Signers, account membership and row selection

Use the same linked exports for the [signer comparison](signer_compare.py),
[account probe](membership.py), [selection probe](selection.py) and
[relay probe](relay.py). Build the release tools from the same frozen
source revision. On Apple ARM64 add `--sanitize` to the signer command to
also run the extracted cases natively and with ASan and TSan.

```sh
sh toolchain/driver/build.sh target/toolchain/makoto-seed target/makoto
diag=libraries/studies/host-callers/diagnostics
python3 -B "$diag/signer_compare.py" "$work/iroha" \
    --makotoc target/makoto/bin/makotoc --kamotsu target/makoto/bin/kamotsu
python3 -B "$diag/signer_compare.py" "$work/iroha" --certificates \
    --makotoc target/makoto/bin/makotoc --kamotsu target/makoto/bin/kamotsu
python3 -B "$diag/controls.py" --committee --kamotsu target/makoto/bin/kamotsu "$work/iroha"
for name in iroha iroha_p2p
do
    python3 -B "$diag/membership.py" "$work/$name"
    python3 -B "$diag/selection.py" "$work/$name"
    python3 -B "$diag/controls.py" --selectors --kamotsu target/makoto/bin/kamotsu "$work/$name"
done
python3 -B "$diag/relay.py" "$work/iroha_p2p"
```

The signer command also works without a trial path. In that mode it
exports the pinned `iroha_sumeragi` revision and applies the trial patch.
Both paths require the same extracted source digest. Six public operations
and their specifications, one policy test and 12 examples form the
isolated library. The [C comparison](signer_compare.c) checks the emitted
code against a separate count of set bits. For 1–16 seats it enumerates
every bitmap of the required width, including nonzero spare bits. For
17–1,024 it builds a quorum, tests wrong lengths and flips every bit in
turn. This exercises 1,581,872 whole bitmaps, 2,111,232 prefix calls
and 9,457,664 seat reads. The optional `--kamotsu` check verifies 148
proofs, compares a clean locked rebuild and changes a bounds witness.
The isolated library excludes roster decoding and signature verification.

With `--certificates`, the same command adds `qc_shape`, `timeout_shape`,
their contracts, the bitmap counting lemma and the original certificate
tests. The resulting library has eight public functions, five tests,
16 examples and 328 proof obligations. The [second C comparison](certificate_compare.c)
changes each of the 80 context bytes and tries both vote kinds with
every one-byte bitmap, three bitmap lengths and three aggregate lengths.
It also enumerates 979,776 timeout cases for a four-seat authority.
Each of three signer positions can name any seat or either of two
out-of-range values. Every presence mask is paired with all triples of
reports drawn from zero, one and the maximum unsigned 64-bit view. The
reference collects the set of present ranks and selects the largest.
Of those inputs 1,620 have the right signer order, time and attachment.
These are structural checks. Authentication still requires the signed
subject, real committee keys and aggregate verification.

The `--committee` controls reverse the original assertions about the
1,024-seat bitmap, context, timeout reports, JSON boundaries, election
policy and streamed blocks. They also perturb the implementation. The
diagnostic checks which obligations were open beforehand, which proofs
the edit invalidated and whether the item kept its ordered IDs and classes.

The linked probes check the contract verdicts and actual return values.

* [Account selection](membership.mkt) compares 169 searches against 32-byte
  chunks of the declared prefix. It tries a difference at each byte,
  truncated input, a match just outside the prefix and a full scan with
  the only matching account in slot 127.
* [Lookup selection](selection.mkt) builds the framed bit string separately,
  with a leading one before each octet, including the zero delimiter.
  It checks 4,739 bit positions and 604 packed requests in both programs.
  Each possible table byte appears on its own and in the second row.
  The oracle uses checked slices and lexicographic order on pairs.
  The client adds three requests whose encoded sizes straddle 65,536.
  Its [700 direct and 831 batch calls](#client-requests-and-header-boundaries) compare the entire destination and returned length
  with a JSON encoding, including the untouched suffix or refused buffer.
* [Relay extraction](relay.mkt) compares the returned Boolean and all 1,088
  destination bytes in 1,107 calls. It tests truncated and extended frames,
  nonzero bytes just outside the interval and one set bit at each payload
  byte. Native replay establishes the copy at offset 214 and refusal for
  short input. The two assertions about the provider's nonzero decision
  remain open.

With the pinned Lean tools, run `python3 -B "$diag/wire_models.py" --controls`.
The [signer model](SignerBitmap.lean) relates the byte count and spare
bit check to a count over in-range seats. The [membership model](AccountSelection.lean)
characterizes the two recursive predicates by an in-bounds matching slot.
The [relay model](Relay.lean) assumes the specified copy and width and
relates the provider's bitwise OR to a nonzero byte in `[214, 1302)`.
These are independent mathematical arguments. They assume the byte
operations and their correspondence with the Makoto source. They do
not supply evidence to the native verifier.

### Committee and epoch readers

The [committee probe](consensus.mkt) executes ten original tests and
58 examples in `sumeragi`, `qc_wire`, `da_manifest` and `epoch_boundary`.
It compares complete returned records, including the unused bitmap bytes.
Both exports gave the same results.

| Input | Cases | Accepted |
| --- | ---: | ---: |
| Signer bitmap prefixes | 2,275 | 99 |
| Global roster prefixes | 261 | 10 |
| Certificate shapes | 615 | 21 |
| Timeout shapes | 1,131 | 100 |
| Compact certificates | 354 | 8 |
| Result transcripts and spans | 55 | 6 |
| Framed votes | 34 | 24 |

The shape cases compare the result with a separate implementation in the driver.
It enumerates the selected seats in roster order and takes the maximum
of present reports. Cases include mismatched column lengths, equal
maxima, reports beyond the current view and changes to each context byte.
A present report of zero requires a prepare certificate for view zero.
With no reports, both attachment slices must also be empty.

The compact cases include every truncation of a representative certificate
and conflicting bitmap lengths inside valid envelopes. The [generator](consensus.py)
builds the frame independently, changes CRCs and schema bytes, and reseals
malformed payloads. It hashes the big-endian vote transcript with Python's
SHA-256 and compares the result after decoding little-endian fields.
For epoch results it also checks independently recomputed BLAKE2b and
SHA-256 commitments and the exact accepted payload range.

The [epoch probe](epoch.py) uses nine pinned Rust fixture files for
activation, cancellation and retention. It checks the incumbent and next
epoch, context hashes, ordering, roster keys, proof bytes and roots. The
[driver](epoch.mkt) exercises 11 malformed epochs, ten malformed rosters,
two unrelated pairs and one oversized context. Changing a proof byte
changes the context hash and returned bytes. These private readers treat
the proof as opaque. The probe stops before BLS admission and the public
`successor` call. The 62 calls per export use a specification depth of
1,400.

### Transfer instructions

The [transfer probe](transfer.py) pins the 285-byte RPC fixture taken
from the linked module. It executes eight tests and 24 examples, then
checks 1,160 instruction and cursor cases, including every truncation and
one low-bit edit per byte. The [driver](transfer.mkt) compares 217 compact
amount encodings, 660 magnitude widths and framing edits, 396 compact
fields and 2,772 tagged variants. It checks returned spans, rejection of
truncations and extra bytes, and the cursor after a failed read. It also
checks all 65,536 possible pairs of UUID version and variant bytes.
Exactly 1,024 pairs passed.

Another 794 cases check public routes, transaction contexts and fee
limits in spans with sentinel bytes on both sides. These include cuts,
trailers, altered tags and compact quantities with recalculated enclosing
lengths. The driver compares 71,535 decisions and results on each linked
export. The runner rejects an incomplete comparison transcript, even
when the supplied driver exits successfully.

### Genesis JSON and the signed block scanner

The [genesis diagnostic](genesis.py) runs five original tests and
16 examples. It checks 41 metadata spans, 57 election spans and 145
extension values, accepting 10, 6 and 69 respectively. It compares all
fields of the accepted handshake and election records, including the
asset UUID and both bond magnitudes. The extension checks compare the
next offset on success and cursor limits on failure.

Inputs exercise duplicate keys, reordered fields, invalid bytes outside
the selected span, integer boundaries, malformed decimals, unpaired
surrogates and the nesting limit. The [driver](genesis.mkt) raises the
specification recursion limit from 1,024 to 2,048 so the UTF-8 predicate
can inspect a 1,066-byte duplicate context fixture.

## BLAKE3 stream checks

Regenerate the 48 [original BLAKE3 1.8.7 outputs](blake3_vectors.txt)
from the repository root with either [bootstrapped compiler](../../../../toolchain/README.md#start-without-rust).
These commands need no library checkout.

```sh
study=libraries/studies/host-callers/diagnostics
sh "$study/blake3-reference.sh" target/toolchain/makoto-seed > reference.txt
sh "$study/blake3-reference.sh" target/toolchain/makoto-checked > reference.txt
```

The independent [Makoto reference](blake3_reference.mkt) processes whole
levels of the tree. It imports no code from the streaming library under
test. The [runner](blake3-reference.sh) checks the module tests and
compares all 18,867 bytes in order before printing the vectors. They
cover three modes, 16 input lengths and 193 bytes per output. Set
`SANITIZE=1` to run both binaries with address and undefined-behavior
sanitizers.

To test the [streaming consumer](blake3_runtime.mkt), set `BLAKE3_PACKAGE`
to the `libraries/blake3` directory of the
[standalone source kit](../../../standalone/README.md) or the patched
`blake3` directory of the host trial.

```sh
export PATH=/usr/bin:/bin
export BIN=$PWD/target/toolchain
sh toolchain/maintainer/vectors.sh --blake3-stream "$BLAKE3_PACKAGE"
```

The runner identifies the exact package by its source lock. It runs
both original tests and all 12 checked examples before adding the
[counter checks](blake3_counters.mkt) to a disposable copy. The
consumer compares 48 prefixes and 480 extended outputs in each compiler
mode, checks the state after 12,291 byte updates and checks the bytes
outside every destination slice. The synthetic states exercise 54 carry
lengths, the final byte and seven refusals without changes to the
stream. The runner also requires rejection of a missing record, a
duplicate and a change to byte 193. Set `SANITIZE=1` for address and
undefined behavior checks.

The [stream study](blake3.py) runs that command on the package of the
trial revision, or on the one in an optional client or peer export, and
checks the SHA-256 of the bundled vectors. It refuses the exports with the
strengthened contracts, whose BLAKE3 source has four more
`contract_model` attributes. Use `--seed PATH` to regenerate
the vectors or `--vectors DIR` to read a saved `reference.txt`. Both
must match the bundled bytes exactly. Proof controls also require
`--controls` and `--kamotsu PATH`. They use the complete patched library
in a Makoto 0.2 consumer and check its tree digest. The runtime check does
not establish the source proofs.

The [streaming consumer](blake3_runtime.mkt) matches 48 digest prefixes
and 480 extended outputs for unkeyed streams and key derivation with
empty and UTF-8 contexts. It starts every destination byte at the complement of the
expected value, checks counters after each input byte and continues each
stream after finalization. Synthetic stack contents exercise 54 carry
lengths, the last permitted byte and seven atomic refusals. Those
synthetic checks concern counters and stack access only.

The consumer replayed 666 of 678 obligations. Both original tests and
12 examples pass. The proof tracks
occupied levels by the population count of completed chunks. Given a
stream state, the contracts specify the final digest and every byte
of the extended output. The specification checks each block together
to avoid recomputing the compression for every byte. Direct byte
clauses for the first two blocks also support callers reading prefixes.

With `--controls`, ten edits must reopen exactly 17 obligations. They
cover flags, stack position, carry and chunk limits, rotation, sibling
selection and final output. Twelve test assertions still need proofs
connecting nonempty prefixes and derived contexts to the final state.
