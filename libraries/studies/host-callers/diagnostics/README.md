# Host trial diagnostics

[Export the trial packages](../README.md#reproduce-the-trials) and produce
their coverage reports first, with the programs of
[trials.sh](../trials.sh) and [core.sh](../../core.sh) in the same `work`
directory. From the workspace root, run

```sh
sh libraries/studies/host-callers/diagnostics/check.sh "$work/trials" "$work/core" \
    "$work/iroha_config" "$work/iroha" "$work/iroha_p2p"
```

The [runner](check.sh) takes the trials program and the directory with
the Makoto front end, goal generator, interpreter and [inspector](inspect.mkt)
that `core.sh` builds from this checkout. [Bootstrap the toolchain](../../../../toolchain/README.md#start-without-rust)
first, and set `BIN` when it is not in `target/toolchain`. Use a fixed
source revision for the compiler and the diagnostic.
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

To turn the TSV into a [file-level report](remaining.sh), give the
exports in the same order used to write the TSV. For example, after
running the command above with `--open-goals "$work/open.tsv"`, run

```sh
sh libraries/studies/host-callers/diagnostics/remaining.sh "$work/trials" \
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

## Comparison programs

Each comparison is a Makoto program that calls the pinned library functions
and checks their results against expected values from a separate source.
[compare.sh](compare.sh) builds it with contracts checked and runs it.

```sh
diag=libraries/studies/host-callers/diagnostics
sh "$diag/compare.sh" signature "$work/iroha"
```

Build the Makoto tools first with `sh toolchain/bootstrap.sh --snapshot`, or
set `BIN` to their directory. A run needs a C11 compiler and no Rust, Python
or network access. Set `SANITIZE=1` to add AddressSanitizer and
UndefinedBehaviorSanitizer. Some client programs call OpenSSL, which
`pkg-config` must find. Programs that sign with BLS need
`MAKOTO_BLST_PREFIX`, a directory with blst's `include/blst.h`,
`include/blst_aux.h` and `lib/libblst.a`.

[comparisons.tsv](comparisons.tsv) lists the exports of each program, the
SHA-256 of its cases and the exact number of calls per function. A run fails
if any result differs, a contract is false, the cases changed or a call is
missing. Packages that the client and peer share have the same bytes, so one
export is enough for a program that lists both.

Expected values come from one of three places. None of them uses the library
under test.

* The program computes them itself, for example from the wire format.
* A generator named `NAME_cases.mkt` writes them. Its output is identical to
  the output of the Python generator it replaced.
* `cases/NAME.txt.gz` holds the output of a Python generator. The generators
  are in the history at revision `924fb0a69`, in this directory. To repeat
  one, check out that revision and call the function in the table.

| Cases | Generator at `924fb0a69` |
| --- | --- |
| `boundaries` | `boundaries.py`, `decimal_cases`, `requests`, `carriers`, `world_windows` in order |
| `challenges` | `boundaries.py`, `challenges` |
| `consensus` | `consensus.py`, `boundary_cases` then `vote_cases` |
| `epoch` | `epoch.py`, `cases`, from nine Rust fixtures in `iroha_data_model/conformance` |
| `formation` | `formation.py`, `epoch_cases` and `pin_cases` |
| `kem` | `streams.py`, `kem_cases` |
| `lattice` | `lattice.py`, from the upstream ML-KEM and ML-DSA answer files |
| `numeric_frame` | `numeric_frame.py`, `cases` |
| `streams` | `streams.py`, all but `kem_cases` |
| `transfer` | the 285-byte RPC vector in `iroha_data_model/src/transfer_input.mkt` |

A comment in a program can name private functions to expose or a file of
accessors to append. [build.sh](build.sh) applies both to a scratch copy of
the export, never to the export itself.

Three programs build some modules [without contracts](../plain.awk):
`committee` leaves out those of `sumeragi`, `operator` those of `toml_reader`
and `operator_profile`, and `decimal` those of `quantity` and `biguint`. The
compiler evaluates a contract at each call and an invariant at each step of a
loop. The recursive models of these modules make that too slow for a regular
run. The table says `calls` without `with contracts checked` for them. Set
`CHECKED=1` to keep the contracts.

The programs [examples](examples.mkt) and [peer_examples](peer_examples.mkt)
run the tests and examples of all linked packages. The compiled test mode
omits examples that pass a fixed array through a reference.
[array_examples](array_examples.mkt) and [peer_array_examples](peer_array_examples.mkt)
call those functions directly, and the table pins the number omitted.

The interpreter counts quoted below, such as "checks held" and steps, come
from the Rust drivers that these programs replaced. A compiled run checks
the same contracts but doesn't count them.

## Reading the results

For each export the runner computes the package tree from the files on
disk. The [inspection script](inspect.sh) compiles the original package to
Core, regenerates every goal and compares the ordered IDs, classes and
goal digests to the report. It uses the recorded replay outcomes for this
diagnostic. Run `proof-coverage` to reproduce those outcomes. The script
cannot certify a release.

## Linked drivers

Some probes use [driver.sh](driver.sh) to compile the driver with the
modules it reaches in the exported package. Each driver lists the modules
to check on its first line. A Python script of the same name or
[keyed.sh](keyed.sh) supplies inputs and independent expected results.

* Every contract of the linked modules becomes a check in the program.
  A false one stops it with status 101. The script first runs the
  program with a false contract and requires that stop.
* NAME`-tests` runs every original test of the linked modules, without
  network access where the system can deny it. For each example it checks
  that the contract admits or forbids the stated outcome. It does not call
  the function. The scripts pin the numbers of both.
* For the client and peer, [check.sh](check.sh) also runs the examples of
  every module listed by a driver in the [case runner](../../cases.mkt).
  It checks the number of examples against the linked sources and compares
  each stated result and final arguments with those returned by the call.
  Repeat this after each change of an export, because the driver scripts
  do not start it.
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
* `makoto-checked` stops a contract that recurses deeper than 1024.
  Drivers that need a higher limit name it in a `Depth` line.
  `shared` ran in the interpreter with the default limit and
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

## Lookup, directory and query drivers

[driver.sh](driver.sh) builds three drivers that are not in the table of
comparisons. [lookup.mkt](lookup.mkt) and [schema.mkt](schema.mkt) replay
the [record vectors](#record-comparisons) that [keyed.sh](keyed.sh) passes to
them. [queries.mkt](queries.mkt) runs the original tests and examples of the
client's query modules alone.

```sh
sh "$diag/driver.sh" "$work/iroha/iroha" "$TREE" "$work/queries" queries
"$work/queries-tests"
```

`TREE` is the `sha256:` source tree of the export. The script links a
driver with the modules of the package that it reaches and compiles both
with `makoto-checked`.

* Every contract of the linked modules becomes a check in the program.
  A false one stops it with status 101. The runners first run the program
  with a false contract and require that stop.
* NAME`-tests` runs every original test and example of the linked
  modules.
* A private function is reached through an accessor that a file in
  [access](access) adds after its module. The original text stays as it is.
* The compiler cannot turn some examples into a check, for example one
  that compares two results of an opaque type. The accessor file of such
  a module lists each of these examples and calls the function in a test
  of its own. The build stops when this list differs from the compiler's.
  For an example with `!=` the call compares the results only. It does
  not show that the contract rules out the refused value.
* `makoto-checked` stops a contract that recurses deeper than 1024. The
  lookup and directory drivers go deeper, for example through every byte of
  a frame, and name the limit in a `Depth` line. It applies to the driver
  only. The original tests and examples keep the default. The runners start a
  driver with the largest stack that the system allows.
* A single program can hold several drivers. Name them all after PROGRAM
  and pass it to each runner. It refuses another source lock or an unknown
  name.

## Configuration regression checks

With the same exported configuration tree and its coverage report, run

```sh
study=libraries/studies/host-callers/diagnostics
sh "$study/check.sh" "$work/trials" "$work/core" --config-regressions "$work/iroha_config"
sh "$study/compare.sh" numeric_frame "$work/iroha"
sh libraries/studies/proofs.sh "$work/proofs"
sh libraries/studies/controls.sh target/makoto/bin/kamotsu "$work/proofs" \
    "$work/iroha_config/iroha_config" "$work/iroha_config/coverage.json" "$study/controls/configuration.tsv"
```

The [baseline](configuration.json) pins the ordered IDs and classes as
the SHA-256 of UTF-8 rows `id<TAB>class<LF>`. The diagnostic checks the
actual goal digests against the current program. A new open ID or example
gap fails the comparison even if another one closed. The check pins
171 public functions separately from the test and example counts, so
removing an entry point while keeping the same case count fails.
Closing a recorded gap is allowed.
`--require-complete` remains the gate for zero gaps.

The [controls](controls/configuration.tsv) change one reader guard, policy boundary,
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
The [runner](../../controls.sh) reads one line per edit from a table and
needs the program of [proofs.sh](../../proofs.sh). All tables of this
study are in [controls](controls). They need exports made with `--original`
and the coverage reports of those exports. The strengthened exports pin
contract models, so the front end refuses most of these edits there with
U0009 before it generates any goal.

To run just the reader boundary checks, use `check.sh --check-paths`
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

The [frame probe](numeric_frame.mkt) replays independently built frames in three wire
formats with a bitwise CRC-64/XZ and minimal signed little-endian
integers. It exercises widths through 64 bytes, both sign boundaries,
scale 28 and rejection of scale 29, redundant sign bytes, negative
quantities, decimal trailing zeroes, altered schemas, individual changed
bytes and invalid offsets. Each of the three exports agreed on 3,288
results with 1,488,239 checks held.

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
sh "$study/check.sh" "$work/trials" "$work/core" --record-regressions "$work/iroha" "$work/iroha_p2p"
sh libraries/studies/controls.sh target/makoto/bin/kamotsu "$work/proofs" \
    "$work/iroha/iroha" "$work/iroha/coverage.json" "$study/controls/records.tsv"
```

The [record baseline](records.json) covers version dispatch, diagnostics,
compact records, keyed lookup and keyed schema. It checks ordered IDs and
classes and rejects newly open goals or missing examples in those modules.
The full diagnostic still reports the other modules. Use `--require-complete`
for the entire export. The client controls change one expression each,
including the version tag, cursor advance, maximum key length, binary search
result, output extent, signed remainder and numeric word prefix. Each must
reopen its recorded obligation and preserve the original ID order.

The inputs of these two tests were first made by Iroha's own Rust data model
and Norito. A [Makoto generator](keyed_vectors.mkt) now writes the same bytes.
It builds the radix tree, the witnesses, the definition identities and the
frames from the documented formats, and imports nothing from the library that
is compared. The runner accepts its output only with the SHA-256 digests of
the original Rust vectors. The same reference data is archived in
[lookup_vectors.gz](lookup_vectors.gz) and [schema_vectors.gz](schema_vectors.gz).
Each command accepts either client or peer.

```sh
sh "$study/keyed.sh" schema "$work/iroha"
sh "$study/keyed.sh" lookup "$work/iroha"
```

Both drivers call the original linked functions. The inputs include the
decisions and directories of the Rust resolver. Add a program that `driver.sh`
built earlier for the same export to skip that build.

* The [directory probe](schema.mkt) checked 97 cases. The 15 successes
  matched the complete directory and every untouched suffix byte. Refusals
  preserved the entire output, including when one byte short of space.
  Inputs include three descriptor orders, initial values up to 65,536 bytes,
  duplicate namespaces, an empty selection, wrong pins, shortened extents
  and changed bytes with fresh checksums.
* The [lookup probe](lookup.mkt) checked 1,172 single-row cases and 60 batches.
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
sh "$diag/check.sh" "$work/trials" "$work/core" --interface-regressions "$work/iroha" "$work/iroha_p2p"
sh libraries/studies/controls.sh target/makoto/bin/kamotsu "$work/proofs" \
    "$work/iroha/iroha" "$work/iroha/coverage.json" "$diag/controls/interfaces.tsv"
sh libraries/studies/controls.sh target/makoto/bin/kamotsu "$work/proofs" \
    "$work/iroha_p2p/iroha_p2p" "$work/iroha_p2p/coverage.json" "$diag/controls/byte_primitives.tsv"
for probe in bytes controllers ed_rfc examples array_examples
do
    sh "$diag/compare.sh" "$probe" "$work/iroha"
done
sh "$diag/compare.sh" field_hash "$work/iroha_p2p"
```

* [Byte operations](bytes.mkt) run all 65,536 ordered byte pairs for
  equality and both selector values. The driver also checks range
  overflow and storage that is too short for the claimed capacity.
  It compares signature components and wire bytes across 256 patterns
  and rejects the wrong lengths. There are 204,872 calls per export.
* [Counter and authority checks](controllers.mkt) compare 144 counter
  blocks and 162 account reads, including offsets, key prefixes,
  changes of length width and refusal on a short destination.
* [Signature cases](ed_rfc.mkt) check key derivation
  and every output byte of the signature for RFC 8032 test 1. The empty
  message is a zero-length prefix of a nonempty buffer. The second vector
  verifies both as a complete message and at an offset between sentinel
  bytes. The [client examples](examples.mkt) include 12 tests and 60
  examples of the query modules. Network operations use inputs rejected
  before connecting.
* [Field vectors](field_hash_cases.mkt) generate 384 GHASH and 384 POLYVAL
  rows using carryless products and polynomial reduction. Each stream
  reproduces the SHA-256 of the corresponding pinned RustCrypto reference
  output, `494a1d6a…` for GHASH and `616eca78…` for POLYVAL. The 3,488 calls include padded segments, empty and
  invalid ranges and doubling. A match checks those inputs only.
* Source edits for the [client](controls/interfaces.tsv) and the
  [peer](controls/byte_primitives.tsv) must preserve the ordered IDs and classes
  in each selected item and reopen the specified goals. One edit relaxes
  the one-shot SM3 bound by a single byte in the specification. The other
  edits change executable operations in disposable copies.

Two separate arithmetic checks use Lean 4.30.0 on the maintainer's path.

```sh
lean "$diag/HexPositions.lean"
sh "$diag/arithmetic.sh" "$work/iroha"
```

[HexPositions](HexPositions.lean) proves the equivalence of the
per-input pair and per-output digit formulas under the same length
condition. [Decimal](Decimal.lean) models two-limb division, recursive
reservation of each low digit, signed magnitude and the exact resulting
buffer. Its unsigned theorem covers every allowed exclusive limit,
including insufficient space. The [runner](arithmetic.sh) checks the
implementation, lemma and specification hashes for a manual correspondence
review and runs Lean and `leanchecker`. The native proof runs independently
of this model.

## Reader boundaries and genesis

Use the two linked exports and their coverage reports. The first command
also writes all open obligations outside the selected modules.

```sh
diag=libraries/studies/host-callers/diagnostics
kamotsu="$PWD/target/makoto/bin/kamotsu"
sh "$diag/check.sh" "$work/trials" "$work/core" --boundary-regressions --open-goals "$work/readers.tsv" \
    "$work/iroha" "$work/iroha_p2p"
sh libraries/studies/controls.sh "$kamotsu" "$work/proofs" \
    "$work/iroha/iroha" "$work/iroha/coverage.json" "$diag/controls/wire.tsv"
sh libraries/studies/controls.sh "$kamotsu" "$work/proofs" \
    "$work/iroha_p2p/iroha_p2p" "$work/iroha_p2p/coverage.json" "$diag/controls/genesis.tsv"
for suite in blocks transactions boundaries challenges signature nonce domain
do
    sh "$diag/compare.sh" "$suite" "$work/iroha"
done
sh "$diag/compare.sh" formation "$work/iroha_p2p"
python3 -B "$diag/peer_bytes.py" "$work/iroha_p2p"
```

The [client](boundaries-iroha.json) and [peer](boundaries-iroha_p2p.json)
baselines check ordered IDs and classes across 21 modules each. Both
include the two keyed readers in the [record baseline](records.json).
The controls for the [client](controls/wire.tsv) and the
[peer](controls/genesis.tsv) change one expression at a time, including
the timestamp digit limit, path and account alphabets, message separators,
challenge length, split point, copy offset, World size limit, compact
signature count, markers and value bytes, verifier state, nonce weights
and sentinel, ChainId prefix transition, allowed quantity scale, upper bound
on the positive single-byte mantissa, empty fee tag, peer key offset,
attachment end and signature range. The three peer edits change two key
strides and a fee cursor guard. Each must preserve the ordered item inventory and reopen its recorded IDs.

The programs compare results and check the dynamic contracts. For the
peer records, an unknown check, unexplored ghost branch or dropped record
also fails the run.

* [Blocks and identifiers](blocks.mkt) compare 1,520 calls per program.
  A separate unsigned LEB128 writer generates the nested lengths for
  every legal label size from 1 through 128. The comparisons include
  truncation, altered lengths, short buffers, untouched bytes and
  Ed25519 peer ID tag and separator changes.
* [Receipts and certificates](transactions.mkt) compare 84 fee sources
  and 84 executed transaction frames per program. A
  [separate generator](transactions_cases.mkt) computes the marked BLAKE2b digests and the compact certificate length and CRC.
  The inputs straddle both compact length changes and hash blocks.
* [Deployment prefixes](domain.mkt) exercise all 256 initial bytes in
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
* [Range checks](challenges.mkt) compare 26 SHA-512 digests
  of the encoded point, key and selected message, with and without
  leading bytes. A synthetic BLAKE3 state at its last block exercises
  20 calls, including empty and reversed ranges, refusal on the first
  byte, and refusal after a single successful byte.
  The probe compares the entire state after each call. Repeat the
  [Rust record comparisons](#record-comparisons) for end-to-end results.
* [Client requests and carriers](boundaries.mkt) check 480 GET and POST messages and
  headers across all timestamp widths, 1,408 signed and unsigned decimal
  writes, 64 split copies, 11 contiguous and 88 split responses,
  67 contiguous World writes and 349 split World writes. The World
  cases cross all 25 pairs of endpoints with all five joins of a
  four-byte input. They include empty and reversed spans, invalid joins,
  maximum offsets, exact and short buffers and a longer interior span.
  Every check compares the complete destination, including unused bytes.
  Malformed responses include ones with recalculated checksums.
* [Genesis](formation.mkt) checks ordering, duplicates, a full roster,
  prefix pins and fee cursors up to `usize::MAX`. Python builds the
  generation and epoch bytes independently. Keys and proofs are opaque
  inputs to a previously authenticated roster. The probe compares
  the complete 1,198-, 1,843- and 7,003-byte frames and context digests
  for 4, 7 and 31 members. Each case includes refusal when one byte
  short. Counts of 32 and `usize::MAX` leave a sentinel output unchanged.
  There are 859 comparison calls. The [peer examples](peer_examples.mkt)
  include the four tests and 18 examples of these modules.

### Client requests and header boundaries

Start with the [linked client export and coverage report](../README.md#reproduce-the-trials).
Use the same compiler build throughout. The sanitizer run requires Apple ARM64.
Omit `--sanitize` for the interpreter and release checks alone.

```sh
diag=libraries/studies/host-callers/diagnostics
bin="$PWD/target/makoto/bin"
for suite in selection subscription boundaries
do
    sh "$diag/compare.sh" "$suite" "$work/iroha"
done
python3 -B "$diag/shared.py" "$work/iroha"
sh "$diag/compare.sh" rows "$work/iroha"
sh "$diag/release.sh" rows "$bin/kamotsu" "$work/proofs" "$work/iroha" --sanitize
sh libraries/studies/controls.sh "$bin/kamotsu" "$work/proofs" \
    "$work/iroha/iroha" "$work/iroha/coverage.json" "$diag/controls/requests.tsv"
sh "$diag/wire_models.sh" --controls
```

* [Row selection](selection.mkt) checks 700 direct calls and 831 batch
  calls. For a single row the output takes `36 + table_len + 2 * key_len`
  bytes. The table uses ASCII letters, digits, underscore and dot.
  The key can contain any byte. An empty key selects a cell.
* [Single rows](rows.mkt) are checked in 35,834 calls against compact JSON.
  The [generator](rows_cases.mkt) writes that JSON itself. The recorded
  digest of its output comes from Python's `json.dumps`. The cases have all
  byte values in three name positions, every key byte, both extents, the
  8,484-byte maximum, exact and short destinations, and unused input and
  output bytes. The comparison also calls the
  [pinned single-row packing algorithm](rows_prior.mkt). Both paths use the
  trial batch writer for row contents. The original unannotated batch and
  copy loops have 17 open obligations and are excluded from this comparison.
  The [isolated library](release.sh) takes an export made with `--original`
  and adds the prior length and refusal contract. It includes the actual
  selectors, the linked validator and eight examples. It excludes network
  calls and the application tests, which run in the linked interpreter. Its
  local `--unreviewed` release verifies 263 obligations and reproduces 266
  files. Changing the row writer's bounds evidence to zero weights and
  updating its address must still fail arithmetic replay.
* [Subscription frames](subscription.mkt) checks a bitwise CRC64-XZ
  against the published check value and constructs all 49 frame bytes
  separately. It checks 363 subscriptions and 318 height paths across
  105 heights, including every one-bit value and decimal transitions.
  The [client examples](examples.mkt) include the six original Torii tests
  and 30 examples.
* [Signed requests](boundaries.mkt) checks all 20 decimal widths at
  short, exact and spare capacities. GET messages and headers add 157
  and 287 fixed bytes respectively. POST adds 150 and 185. Add the
  path or account length and the actual timestamp width in each case.
  A short buffer can contain a partially written message.
* [Source controls](controls/requests.tsv) check the exact effects of 21 edits on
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
drivers include the original routines from the pinned Git revisions. Omit
`--sanitize` outside Apple ARM64.

```sh
diag=libraries/studies/host-callers/diagnostics
bin=$PWD/target/makoto/bin
sh libraries/studies/controls.sh "$bin/kamotsu" "$work/proofs" \
    "$work/iroha/iroha" "$work/iroha/coverage.json" "$diag/controls/framing.tsv"
sh "$diag/compare.sh" block_compare "$work/iroha_p2p"
sh "$diag/compare.sh" peer_compare "$work/iroha_p2p"
sh "$diag/compare.sh" version "$work/iroha"
sh "$diag/release.sh" version "$bin/kamotsu" "$work/proofs" "$work/iroha" --sanitize
```

Each comparison calls the old and new entry points with contracts checked.
The old ones are in [block_prior.mkt](block_prior.mkt),
[peer_prior.mkt](peer_prior.mkt) and [version_prior.mkt](version_prior.mkt),
copied from the pinned Git revisions.
A separate calculation supplies expected values, including malformed inputs.

* [Version diagnostics](version.mkt) build the nested fields from
  the inside out. The reference reader looks for a canonical encoding
  with the supplied total length. At 114 payload bytes the outer field
  has length 127. At 115 it needs two length bytes. The inner length
  changes width at 120. The driver checks 32,592 reads and 1,939 writes
  per implementation, including every header byte substitution at five
  lengths, overlong prefixes, offset and capacity failures, destination
  guards and the next change to three length bytes.
* [Block framing](block_compare.mkt) checks both option readers on 393,589
  spans, including every pair of initial length digits. It checks 5,363
  confidential digests covering all 32 presence masks, truncations and
  substitutions in the ten-byte minimum. The count helper is checked
  on 8,192 inputs against the original shift and bitwise OR, directly and
  through the byte reader that calls it.
* [Peer IDs](peer_compare.mkt) compare 74,040 records including all 66,045
  single-byte substitutions across the three supported widths. The
  decoder checks the count, tag, element lengths, key bytes and compressed
  secp256k1 prefix. A late failure discards the partially filled local
  key. Successful decoding alone establishes neither point validity nor
  possession. The [four original tests](peer_tests.mkt) also run against
  the current readers.

The [release](release.sh) of the version library copies the complete
`iroha_version`, `norito`, `sha2` and `simdutf8` packages from an export
made with `--original`.
Only the root toolchain selection changes to Makoto 0.2 and
`makoto-linear/4`. It excludes the old entry points, verifies the
local `--unreviewed` release, checks a cold locked rebuild and requires
rejection of a readdressed zero-weight proof. The [source controls](controls/framing.tsv)
reopen 22 distinct obligations with 17 edits in the client. They also
require the original ID order and classes.

The [version](VersionDiagnostic.lean), [block option](BlockOption.lean)
and [peer](CompactPeer.lean) models use the [canonical compact encoding](CompactSignature.lean).
They check the short diagnostic header and span, both short option
lengths and the three peer formats at arbitrary offsets where applicable.
The block model assumes the canonical reader for longer lengths. The
version model allows arbitrary payload bytes. The Makoto copy loop has
its own proof. Run `sh "$diag/wire_models.sh" --controls` with
Lean 4.30.0 and `leanchecker` on the path. These independent theorems do
not establish correspondence with the compiler or generated C.

### Compact signatures and transaction nonces

The [signature driver](signature.mkt) runs the linked private decoder
against [491 independent inputs](signature_cases.mkt). It checks the exact
64 output bytes on success. The canonical field length is 136, encoded
as `88 01` in hexadecimal. Its body starts with the eight-byte
little-endian count 64. All 64 following elements have a one-byte
length marker and one data byte. The cases include every truncation,
surplus bytes, noncanonical lengths and changes at every byte position.
This check stops before cryptographic verification.

The [nonce driver](nonce.mkt) makes 3,318 calls across the fixed, compact
and dense layouts. It compares each of the 256 possible values in every
byte position with a direct little-endian sum. It checks absent options,
present zero, malformed extents, extra bytes and the unchanged eight-byte
TTL path.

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

Run the [model check](wire_models.sh) with the pinned Lean tools on `PATH` and
the Makoto tools in `BIN`. The theorems and false edits are in
[wire_models.tsv](wire_models.tsv). It rechecks the compiled modules and
inspects the assumptions of 11 theorems for these readers and ten for the
[signer, membership and relay
models](#signers-account-membership-and-row-selection). The [framing
checks](#version-diagnostics-block-framing-and-peer-ids) add 13 more theorems.
The reader controls change the signature prefix, high-byte weight, child
extent and handling of a present zero.

```sh
sh "$diag/wire_models.sh" --controls
```

The [comparison](wire.mkt) calls the new readers of either linked export
and the [old ones](wire_prior.mkt), copied from the pinned Git revision.
The [release script](release.sh) builds a temporary `wire` library with the
same old routines, the two original test cases, the signature lemmas and
four public wrappers. The old routines have an empty-input refusal
postcondition. Kamotsu uses `--unreviewed` for a local rehearsal. The
resulting Ofuda covers only the isolated library and its dependencies.

```sh
diag=libraries/studies/host-callers/diagnostics
bin="$PWD/target/makoto/bin"
sh "$diag/compare.sh" signature "$work/iroha"
sh "$diag/compare.sh" wire "$work/iroha"
sh "$diag/release.sh" wire "$bin/kamotsu" "$work/proofs" "$work/iroha" --sanitize
```

The release needs an export made with `--original`, and the sanitizer run
needs Apple ARM64. Each implementation sees 39,777 signature inputs, 491 of
them in [signature.mkt](signature.mkt), and 40,455 option inputs. The driver
substitutes all 255 other byte values at every position of a 138-byte
signature and varies option widths, tags, lengths and endpoints in all three
layouts. These comparisons check the extracted routines. The entire client
and peer must still pass their separate release checks.

Two source edits of the [client table](controls/wire.tsv) target the resource envelope test while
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
sh "$diag/check.sh" "$work/trials" "$work/core" --stream-regressions --open-goals "$work/streams.tsv" \
    "$work/iroha" "$work/iroha_p2p"
sh libraries/studies/controls.sh "$kamotsu" "$work/proofs" \
    "$work/iroha/iroha" "$work/iroha/coverage.json" "$diag/controls/digests.tsv"
sh libraries/studies/controls.sh "$kamotsu" "$work/proofs" \
    "$work/iroha_p2p/iroha_p2p" "$work/iroha_p2p/coverage.json" "$diag/controls/primitives.tsv"
sh "$diag/compare.sh" streams "$work/iroha"
for probe in kem indices lattice peer_examples peer_array_examples
do
    sh "$diag/compare.sh" "$probe" "$work/iroha_p2p"
done
python3 -B "$diag/ciphers.py" "$work/iroha_p2p"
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
marker reopens the postcondition of `iroha_hash::mark`. The source controls of the
[client](controls/digests.tsv) and the [peer](controls/primitives.tsv)
edit one function at a time in a disposable copy. Every original ID in
that function must replay before the edit. The edited item must keep
the same ordered inventory and reopen exactly the expected IDs with
K0201. The TSV includes the entire linked program.

These checks use synthetic inputs or published test material and need no
network services.

* [Streaming and wire checks](streams.mkt) compare all 25 lanes of five
  initial states for each of the 25 supported Keccak-p round counts.
  For each input, Keccak-f must match the full 24 rounds. Requests for
  25 or `usize::MAX` rounds must fail without changing any lane. These
  140 calls are included in the 2,002 comparisons.
  The suite also covers SHA-3, Keccak-256 and SHAKE. It checks split writes and reads, invalid ranges
  and output preservation. It tries every byte in both positions of a
  hex pair. A separate BLAKE2b model rebuilds all 68 successive Merkle
  roots by reducing whole levels. Inputs include an empty range with a
  nonzero offset and exact 128- and 256-byte messages.
* [KEM encodings](kem.mkt) make 99 calls for the three SoraNet parameter
  sets in the peer, including malformed embedded coefficients with a
  recomputed digest.
* The stream program also checks 12 CCM associated-data length prefixes with
  sentinel bytes and 28 parameter selections, including the largest
  fitting payload for every supported nonce width. It compares 175 CCM
  and 37 GCM tag decisions. Cases cover every legal tag width, exact
  extents, insufficient data, the largest offset, low and high bits
  changed at every position and two identical differences that would
  cancel in an XOR reduction.
* [Argon2 addressing](indices.mkt) follows the original rank formula in a
  [separate generator](indices_cases.mkt). It checks 63 ranks, 17,808 block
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
  The retained digests came from the pinned `argon2/conformance` reference.
  To compare with an existing reference executable, use the command below.
* [Lattice vectors](lattice.mkt) come from both upstream answer files. The
  program checks packing at widths 1 through 16, independent polynomial evaluation,
  rounding, ML-KEM-768 key and ciphertext operations including implicit
  rejection, and ML-DSA-65 verification including offset ranges.

```sh
python3 -B "$diag/ciphers.py" "$work/iroha_p2p" --rust-reference "$REFERENCE"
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
sh "$diag/check.sh" "$work/trials" "$work/core" --shared-regressions "$work/iroha" "$work/iroha_p2p"
for root in iroha iroha_p2p; do
    python3 -B "$diag/shared.py" "$work/$root"
done
sh libraries/studies/controls.sh "$kamotsu" "$work/proofs" \
    "$work/iroha/iroha" "$work/iroha/coverage.json" "$diag/controls/readers.tsv"
sh libraries/studies/controls.sh "$kamotsu" "$work/proofs" \
    "$work/iroha_p2p/iroha_p2p" "$work/iroha_p2p/coverage.json" "$diag/controls/peer.tsv"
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
or certify all inputs. The source edits of the
[client](controls/readers.tsv) and the [peer](controls/peer.tsv) separately
check the open proof IDs and diagnostic codes for each changed item.

## Consensus and transfer regressions

Run these commands with the complete client and peer exports. The first
two commands need the corresponding coverage reports. The comparisons
need only the exported source directories.

```sh
study=libraries/studies/host-callers/diagnostics
sh "$study/check.sh" "$work/trials" "$work/core" --consensus-regressions --open-goals "$work/callers.tsv" \
    "$work/iroha" "$work/iroha_p2p"
sh libraries/studies/controls.sh target/makoto/bin/kamotsu "$work/proofs" \
    "$work/iroha/iroha" "$work/iroha/coverage.json" "$study/controls/consensus.tsv"
sh "$study/roster.sh" target/makoto/bin/kamotsu "$work/proofs" "$work/iroha/iroha"
for name in consensus epoch transfer
do
    sh "$study/compare.sh" "$name" "$work/iroha"
done
python3 -B "$study/genesis.py" "$work/iroha"
```

The [baseline](consensus.json) checks the ordered IDs and classes in
seven modules and rejects new open goals or example gaps. Each of the
nine [source edits](controls/consensus.tsv) must reopen its recorded obligations
without changing the item's ordered IDs. The edits cover a short JSON
escape, exhausted nesting depth, zero cadence, the next instruction
offset, UUID version, body offset, key width, signature extent and maximum
chunk count. They reopen twelve obligations in total. A separate front-end
control calls the specification-only empty roster from executable
`epoch_boundary::successor` code and requires E0600 at that line.

### Signers, account membership and row selection

Use the same linked exports for the [committee comparison](committee.mkt),
its [isolated release](release.sh), [account probe](membership.mkt),
[selection probe](selection.mkt) and [relay probe](relay.py). Build the
release tools from the same frozen source revision. On Apple ARM64 add
`--sanitize` to the release commands to also run the extracted cases
natively and with ASan and TSan.

```sh
diag=libraries/studies/host-callers/diagnostics
sh "$diag/compare.sh" committee "$work/iroha"
for library in signers certificates
do
    sh "$diag/release.sh" "$library" target/makoto/bin/kamotsu "$work/proofs" "$work/iroha"
done
sh libraries/studies/controls.sh target/makoto/bin/kamotsu "$work/proofs" \
    "$work/iroha/iroha" "$work/iroha/coverage.json" "$diag/controls/committee.tsv"
sh libraries/studies/controls.sh target/makoto/bin/kamotsu "$work/proofs" \
    "$work/iroha/iroha" "$work/iroha/coverage.json" "$diag/controls/selectors.tsv"
sh libraries/studies/controls.sh target/makoto/bin/kamotsu "$work/proofs" \
    "$work/iroha_p2p/iroha_p2p" "$work/iroha_p2p/coverage.json" "$diag/controls/relay.tsv"
sh "$diag/compare.sh" membership "$work/iroha"
sh "$diag/compare.sh" selection "$work/iroha"
python3 -B "$diag/relay.py" "$work/iroha_p2p"
```

The comparison checks the linked bitmap functions against a separate count
of set bits. The build leaves out the contracts of `sumeragi`. For 1–16
seats it enumerates every bitmap of the required width, including nonzero
spare bits. For 17–1,024 it builds a quorum, tests wrong lengths and flips
every bit in turn. This exercises 1,581,872 whole bitmaps, 2,111,232 prefix
calls and 9,457,664 seat reads. For `qc_shape` it changes each of the 80
context bytes and tries both vote kinds with every one-byte bitmap, three
bitmap lengths and three aggregate lengths. It also enumerates 979,776
timeout cases for a four-seat authority. Each of three signer positions can
name any seat or either of two out-of-range values. Every presence mask is
paired with all triples of reports drawn from zero, one and the maximum
unsigned 64-bit view. The reference collects the set of present ranks and
selects the largest. Of those inputs 1,620 have the right signer order, time
and attachment. These are structural checks. Authentication still requires
the signed subject, real committee keys and aggregate verification.

The release takes an export made with `--original` and requires a fixed
digest of the extracted sources. The `signers` library has six public
operations and their specifications, one policy test and 12 examples. The
script verifies its 148 proofs, compares a clean locked rebuild and changes
a bounds witness. The library excludes roster decoding and signature
verification. `certificates` adds `qc_shape`, `timeout_shape`, their
contracts, the bitmap counting lemma and the original certificate tests,
for eight public functions, five tests, 16 examples and 328 proof obligations.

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
  It checks 4,739 bit positions and 607 packed requests.
  Each possible table byte appears on its own and in the second row.
  The oracle uses checked slices and lexicographic order on pairs.
  Three requests have encoded sizes that straddle 65,536.
  Its [700 direct and 831 batch calls](#client-requests-and-header-boundaries) compare the entire destination and returned length
  with a JSON encoding, including the untouched suffix or refused buffer.
* [Relay extraction](relay.mkt) compares the returned Boolean and all 1,088
  destination bytes in 1,107 calls. It tests truncated and extended frames,
  nonzero bytes just outside the interval and one set bit at each payload
  byte. Native replay establishes the copy at offset 214 and refusal for
  short input. The two assertions about the provider's nonzero decision
  remain open.

With the pinned Lean tools, run `sh "$diag/wire_models.sh" --controls`.
The [signer model](SignerBitmap.lean) relates the byte count and spare
bit check to a count over in-range seats. The [membership model](AccountSelection.lean)
characterizes the two recursive predicates by an in-bounds matching slot.
The [relay model](Relay.lean) assumes the specified copy and width and
relates the provider's bitwise OR to a nonzero byte in `[214, 1302)`.
These are independent mathematical arguments. They assume the byte
operations and their correspondence with the Makoto source. They do
not supply evidence to the native verifier.

### Committee and epoch readers

The [committee probe](consensus.mkt) compares complete returned records,
including the unused bitmap bytes. The [client examples](examples.mkt)
include the ten original tests and 58 examples in `sumeragi`, `qc_wire`,
`da_manifest` and `epoch_boundary`.

| Input | Cases | Accepted |
| --- | ---: | ---: |
| Signer bitmap prefixes | 2,275 | 99 |
| Global roster prefixes | 261 | 10 |
| Certificate shapes | 615 | 21 |
| Timeout shapes | 1,131 | 100 |
| Compact certificates | 354 | 8 |
| Result transcripts and spans | 55 | 6 |
| Framed votes | 34 | 24 |

The shape cases compare the result with a separate implementation in the
program. It enumerates the selected seats in roster order and takes the maximum
of present reports. Cases include mismatched column lengths, equal
maxima, reports beyond the current view and changes to each context byte.
A present report of zero requires a prepare certificate for view zero.
With no reports, both attachment slices must also be empty.

The compact cases include every truncation of a representative certificate
and conflicting bitmap lengths inside valid envelopes. The generator of
the archived cases builds the frame independently, changes CRCs and schema bytes, and reseals
malformed payloads. It hashes the big-endian vote transcript with SHA-256.
The program compares the result after decoding little-endian fields.
For epoch results it also checks independently recomputed BLAKE2b and
SHA-256 commitments and the exact accepted payload range.

The [epoch probe](epoch.mkt) uses nine pinned Rust fixture files for
activation, cancellation and retention. It checks the incumbent and next
epoch, context hashes, ordering, roster keys, proof bytes and roots. It
exercises 11 malformed epochs, ten malformed rosters,
two unrelated pairs and one oversized context. Changing a proof byte
changes the context hash and returned bytes. These private readers treat
the proof as opaque. The probe stops before BLS admission and the public
`successor` call. There are 62 calls.

### Transfer instructions

The [transfer probe](transfer.mkt) pins the 285-byte RPC fixture taken
from the linked module. It
checks 1,160 instruction and cursor cases, including every truncation and
one low-bit edit per byte. It compares 217 compact
amount encodings, 660 magnitude widths and framing edits, 396 compact
fields and 2,772 tagged variants. It checks returned spans, rejection of
truncations and extra bytes, and the cursor after a failed read. It also
checks all 65,536 possible pairs of UUID version and variant bytes.
Exactly 1,024 pairs passed.

Another 794 cases check public routes, transaction contexts and fee
limits in spans with sentinel bytes on both sides. These include cuts,
trailers, altered tags and compact quantities with recalculated enclosing
lengths. The program compares 71,535 decisions and results.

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

The [stream study](blake3.sh) runs that command on the package of a client or
peer export and checks the SHA-256 of the bundled vectors.

```sh
sh "$study/blake3.sh" "$work/iroha" --seed "$BIN/makoto-seed"
sh libraries/studies/core.sh "$work/core" makotoc blake3-steps
sh "$study/blake3.sh" "$work/iroha" --steps "$work/core"
sh "$study/blake3.sh" "$work/iroha" --controls target/makoto/bin/kamotsu "$work/proofs"
```

`--seed` makes the vectors again and `--vectors FILE` reads a saved
`reference.txt`. Both must match the bundled bytes exactly. `--steps` runs the
same comparison in the [reference interpreter](blake3_steps.mkt), where every
contract check has to be decided, and prints the steps and the checks held.
`--controls` needs an export made with `--original` and the
[proof tools](../../proofs.sh). It measures a Makoto 0.2 program that only
imports the module and applies the [edits](controls/blake3.tsv). The runtime
check does not establish the source proofs. `sh blake3-test.sh` tests the
refusals.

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
