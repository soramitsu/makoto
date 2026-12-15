# Host trial diagnostics

[Export the trial packages](../README.md#reproduce-the-trials) and produce
their coverage reports first. From the workspace root, run

```sh
python3 -B libraries/studies/host-callers/diagnostics/check.py \
    "$work/iroha_config" "$work/iroha" "$work/iroha_p2p"
```

The [runner](check.py) builds the Rust libraries together from this
checkout in a new Cargo target directory using the locked offline graph.
Use a fixed source revision for the compiler and the diagnostic. The
optional `--driver FILE` takes an already built copy of [trial.rs](trial.rs).
Pass `--require-complete` to fail when a report has open proof obligations
or the package specification check has outstanding requirements.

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
The diagnostic looks up test functions in the compiled Core program and
uses Ukehi's item kind for the other declarations. It checks the order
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
digests, scopes and reasons against each export. The reason table counts
each obligation once in its program. The same ID can have different
goals or reasons in different programs. The report uses the item kinds
and locations from the compiler's TSV and checks that each source
coordinate exists. A caller's precondition obligation can link to
the callee's specification. Keep the Markdown file and exports in
the same relative locations for the source links to work.

## Reading the results

For each export the runner checks the linked inventory on disk. The
Rust driver loads the original package and regenerates every Ukehi goal.
It compares the package tree and the ordered IDs, classes and goal digests
to the report. It uses the recorded replay outcomes for this diagnostic.
Run `proof-coverage` to reproduce those outcomes. The driver cannot certify
a release.

The driver asks the compiler for each public function's example records
and evaluates the package's specification rules over the complete linked
program. O0913 concerns a positive example. O0914 concerns a negative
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
python3 -B "$study/controls.py" --kamotsu target/release/kamotsu "$work/iroha_config"
```

The [baseline](configuration.json) pins the ordered IDs and classes as
the SHA-256 of UTF-8 rows `id<TAB>class<LF>`. The diagnostic checks the
actual goal digests against the current program. A new open ID or example
gap fails the comparison even if another one closed. A changed inventory
or case count needs review. Closing a recorded gap is allowed.
`--require-complete` remains the gate for zero gaps.

The [controls](controls.py) change one reader guard, policy boundary,
default or quantity decision at a time in a temporary copy. The nine edits
must retain the original ordered obligation IDs. Seven reopen one
postcondition each. Both the leading-zero and digit edits reopen two each.
Every failure must have diagnostic K0201.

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

For `iroha_config` the interpreter additionally checks constants, tests
and examples in the original linked program. The driver refuses an open
item outside the executed test list. Every test and example must run
successfully within the default limits. Failed, unknown or ill-defined
checks, unexplored ghost branches and dropped records all fail the run.

The Apple ARM64 trial ran 98 tests and 342 examples in 26,912,582 steps.
The interpreter recorded 2,806,611 held checks. The 30 test bodies
containing the 65 open assertions accounted for 1,024,263 of these checks.
These counts include dynamic checks of contracts, invariants and other
obligations throughout the callees. A passing test can take just one
branch of an assertion's proof context. The native proof obligations
remain open.

## Record comparisons

After exporting the client and peer and generating coverage reports, run

```sh
study=libraries/studies/host-callers/diagnostics
python3 -B "$study/check.py" --record-regressions "$work/iroha" "$work/iroha_p2p"
python3 -B "$study/controls.py" --kamotsu target/release/kamotsu "$work/iroha"
```

The [record baseline](records.json) covers version dispatch, diagnostics,
compact records, keyed lookup and keyed schema. It checks ordered IDs and
classes and rejects newly open goals or missing examples in those modules.
The full diagnostic still reports the other modules. Use `--require-complete`
for the entire export. The client controls change one expression each,
including the version tag, cursor advance, maximum key length, binary search
result, output extent, signed remainder and numeric word prefix. Each must
reopen its recorded obligation and preserve the original ID order.

For the independent tests, point `DEPS` at an Iroha `target/debug/deps`
containing the Rust data model, Norito and matching dependencies. Use the
Rust toolchain that produced those libraries. With the tools built from
different Rust toolchains, supply `--driver FILE` to reuse a diagnostic
built with Makoto's toolchain. Each command accepts either client or peer.

```sh
python3 -B "$study/schema.py" "$work/iroha" --deps "$DEPS"
python3 -B "$study/lookup.py" "$work/iroha" --deps "$DEPS"
```

Both drivers compare the source tree regenerated by the compiler with the
on-disk inventory. They execute the original linked functions in the Makoto
interpreter. The pinned inputs include the expected Rust results. For offline
replay use `--vectors DIR` instead of `--deps` with the corresponding retained
fixture directory. The runners check its hashes before replay.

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

Both drivers enable dynamic contract checking for every case, including
the full 32-row reply and the largest initial value. Each export recorded
1,818,015 successful directory checks and 10,589,186 successful lookup
checks. An older driver reporting a sample fails the comparison.

Norito's checksum specification recurses once per byte. The lookup driver
allows a depth of 16,384 and 16 million steps per specification check.
The directory driver allows a depth of 70,000 and 64 million steps per
check. Both drivers allow 100 million execution steps per call. These
limits apply to the probes only. Finite comparisons do not close source
obligations.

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
* [Client and signature cases](interface_cases.py) exercise the second
  RFC 8032 Ed25519 vector both as a complete message and at an offset
  between sentinel bytes. The client also executes 12 tests and 60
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
kamotsu="$PWD/target/release/kamotsu"
python3 -B "$diag/check.py" --boundary-regressions --open-goals "$work/readers.tsv" \
    "$work/iroha" "$work/iroha_p2p"
for root in iroha iroha_p2p
do
    python3 -B "$diag/controls.py" --boundaries --kamotsu "$kamotsu" "$work/$root"
    for suite in blocks transactions boundaries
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
the timestamp digit limit, split point, initial verifier state, nonce
sentinel, ChainId prefix transition, allowed quantity scale, upper bound
on the positive single-byte mantissa, empty fee tag, peer key offset,
attachment end and signature range. The three peer edits change two key strides and a fee cursor guard. Each
must preserve the ordered item inventory and reopen its recorded IDs.

The drivers compare results and check the dynamic contracts. The
reader drivers also run tests and examples from the linked programs.
An unknown check, unexplored ghost branch
or dropped record fails the run. To reuse a driver from the same
compiler build, pass `--driver FILE` to its Python script.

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
  writes, 64 split copies, 11 contiguous and 88 split responses and
  eight world frame writes. This includes malformed responses with
  recalculated checksums and capacity failures.
* [Genesis](formation.py) checks ordering, duplicates, a full roster,
  prefix pins and fee cursors up to `usize::MAX`. Python builds the
  generation and epoch bytes independently. Keys and proofs are opaque
  inputs to a previously authenticated roster. The probe compares
  the complete 1,198-, 1,843- and 7,003-byte frames and context digests
  for 4, 7 and 31 members. Each case includes refusal when one byte
  short. Counts of 32 and `usize::MAX` leave a sentinel output unchanged.
  The 859 comparison calls use a specification depth of 8,192 and ten
  million steps per check to evaluate the recursive frame checksum.
  The four tests and 18 examples use the default specification limits.

## Stream and encoding regressions

Run from the workspace root with the two measured exports. Keep the
compiler and the libraries used to build the drivers at one revision.

```sh
diag=libraries/studies/host-callers/diagnostics
kamotsu=target/release/kamotsu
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

Each reference script accepts `--driver FILE` for its own prebuilt Rust
driver. The driver checks the loaded tree against the export digest.
The scripts require the expected comparison counts even when a driver
exits successfully. These checks use synthetic inputs or published
test material and need no network services.

* [Streaming and wire checks](streams.py) compare all 25 lanes of five
  initial states for each of the 25 supported Keccak-p round counts.
  For each input, Keccak-f must match the full 24 rounds. Requests for
  25 or `usize::MAX` rounds must fail without changing any lane. These
  140 calls are included in the 1,750 client and 1,849 peer comparisons.
  The suite also covers SHA-3, Keccak-256 and SHAKE.
  The [driver](streams.rs) checks split writes and reads, invalid ranges
  and output preservation. It tries every byte in both positions of a
  hex pair. A separate BLAKE2b model rebuilds all 68 successive Merkle
  roots by reducing whole levels. Inputs include an empty range with a
  nonzero offset and exact 128- and 256-byte messages. The peer also
  checks all three SoraNet parameter sets, including malformed embedded
  coefficients with a recomputed digest.
* [Argon2 addressing](indices.py) uses unbounded integers and the original
  rank formula. The [driver](indices.rs) checks 63 ranks, 17,808 block
  addresses and 165 little-endian word operations. Large configurations
  exercise address arithmetic without allocating the corresponding memory.
* [Stream and authenticator vectors](ciphers.py) cover 30 ChaCha20 and
  HChaCha20 cases, including counter exhaustion, and 150 multipart
  Poly1305 messages. The [driver](ciphers.rs) checks five Argon2id
  digests on one to four lanes with exact and spare workspace, plus
  11 refusals. One additional call encrypts a single byte into a
  524,304-byte destination, the size of the peer session scratch space.
  Checking the unchanged suffix exhausts the default 2,000,000 steps
  in five checks. With 10,000,000 steps per check for that call alone,
  all 470 checks held. Both runs matched the expected byte and unchanged
  suffix. The compiler and interpreter defaults are unchanged.
  To regenerate the retained digests with the pinned
  Rust reference, run the commands below with a populated Cargo cache.
* [Lattice vectors](lattice.py) check the digests of both upstream
  answer files before decoding them. The [driver](lattice.rs) checks
  packing at widths 1 through 16, independent polynomial evaluation,
  rounding, ML-KEM-768 key and ciphertext operations including implicit
  rejection, and ML-DSA-65 verification including offset ranges.

```sh
cargo build --release --offline --locked --target-dir "$work/argon-reference" \
    --manifest-path "$work/iroha_p2p/argon2/conformance/Cargo.toml"
python3 -B "$diag/ciphers.py" "$work/iroha_p2p" \
    --rust-reference "$work/argon-reference/release/reference"
```

The runtime comparisons cover finite inputs. The contracts cover
bounds, selected results and preservation properties. General digest
equivalence, constant-time execution and live peer operation remain
outside this measurement.

## Arithmetic, checksum, HTTP and peer regressions

Use the Python interpreter that produced the exports. The byte comparisons
also need SM3 in Python's `hashlib`. Run the following from the workspace root.

```sh
diag=libraries/studies/host-callers/diagnostics
kamotsu=target/release/kamotsu
python3 -B "$diag/check.py" --shared-regressions "$work/iroha" "$work/iroha_p2p"
for root in iroha iroha_p2p; do
    python3 -B "$diag/shared.py" "$work/$root"
    python3 -B "$diag/controls.py" --shared --kamotsu "$kamotsu" "$work/$root"
done
```

The [client](shared-iroha.json) and [peer](shared-iroha_p2p.json)
baselines bind the ordered obligation IDs and classes of the selected
modules. They permit the listed open assertions and missing examples.
They reject any additional gaps, including an old proof that reopened
while a different obligation closed. The full trial still has to pass
`--require-complete`.

The [reference generator](shared.py) and [interpreter driver](shared.rs)
compare the exact linked program with independent expected values.
Pass `--driver FILE` to reuse a driver built against the frozen compiler
libraries. The driver checks the source digest, all original tests and
every example in the selected modules. It rejects a failed or undecided
contract, a dropped report or an unexplored ghost branch.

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
  after both an ASCII and an opaque prefix. It searches 169 windows of
  overlapping and partial header delimiters, including invalid ranges.
  It also checks status codes 0 through 1000, hexadecimal chunk lengths
  through 17 digits and every truncation of six HTTP responses.
  Cases include conflicting framing and a decimal length one above the
  unsigned 64-bit limit.
* The peer compares all five record kinds and two valid credit offers
  byte for byte. It changes counts, capacities and maximum sizes in
  each class and checks the private reservations. Every invalid offer
  has a recomputed CRC so a checksum failure cannot hide acceptance of
  invalid geometry. Additional cases corrupt sealed frames and check
  sorted profile insertion, full capacity, duplicates and dirty padding.

These comparisons exercise public test data in the interpreter. They
do not run live network sessions, establish constant-time execution,
or certify all inputs. The [source edits](controls.py) separately
check the open proof IDs and diagnostic codes for each changed item.

## Consensus and transfer regressions

Run these commands with the complete client and peer exports. The first
two commands need the corresponding coverage reports. The interpreter
probes need only the exported source directories. Use `--driver FILE`
with a probe to reuse its matching Rust executable.

```sh
study=libraries/studies/host-callers/diagnostics
python3 -B "$study/check.py" --consensus-regressions --open-goals "$work/callers.tsv" \
    "$work/iroha" "$work/iroha_p2p"
python3 -B "$study/controls.py" --consensus --kamotsu target/release/kamotsu "$work/iroha"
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
chunk count. They reopen ten obligations in total.

### Committee and epoch readers

The [committee probe](consensus.rs) executes ten original tests and
54 examples in `sumeragi`, `qc_wire`, `da_manifest` and `epoch_boundary`.
It compares complete returned records, including the unused bitmap bytes.
Both exports gave the same results.

| Input | Cases | Accepted | Checks held |
| --- | ---: | ---: | ---: |
| Signer bitmap prefixes | 2,275 | 99 | 45,392 |
| Global roster prefixes | 261 | 10 | 82,468 |
| Compact certificates | 354 | 8 | 151,623 |
| Result transcripts and spans | 55 | 6 | 204,870 |
| Framed votes | 34 | 24 | 253,490 |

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
[driver](epoch.rs) exercises 11 malformed epochs, ten malformed rosters,
two unrelated pairs and one oversized context. Changing a proof byte
changes the context hash and returned bytes. These private readers treat
the proof as opaque. The probe stops before BLS admission and the public
`successor` call. All 62 calls completed with 365,664 checks held per
export, with a specification depth limit of 1,400.

### Transfer instructions

The [transfer probe](transfer.py) pins the 285-byte RPC fixture taken
from the linked module. It executes eight tests and 24 examples, then
checks 1,160 instruction and cursor cases, including every truncation and
one low-bit edit per byte. The [driver](transfer.rs) compares 217 compact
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
surrogates and the nesting limit. The [driver](genesis.rs) raises the
specification recursion limit from 1,000 to 2,048 so the UTF-8 predicate
can inspect a 1,066-byte duplicate context fixture. It recorded 1,316,752
held checks per export with contracts enabled throughout.

## BLAKE3 stream checks

Run the [BLAKE3 probe](blake3.py) from the pinned Git revision or supply
a client or peer export as a positional argument. The probe copies the
complete patched library into a Makoto 0.2 consumer and checks the tree
digest before executing it.

```sh
study=libraries/studies/host-callers/diagnostics
python3 -B "$study/blake3.py" --controls --kamotsu target/release/kamotsu
python3 -B "$study/blake3.py" "$work/iroha" --deps "$DEPS"
```

The first command uses [retained outputs](blake3_vectors.txt) from the
[Rust reference](blake3_reference.rs) with BLAKE3 1.8.7. The second
regenerates them from the compiled Rust library in `$DEPS`. Alternatively,
use `--vectors DIR` with a saved `reference.txt`. Both alternatives must
match the bundled bytes exactly. The probe also checks the bundled SHA-256.

The [driver](blake3.rs) matched 48 digest prefixes and 480 extended
outputs for unkeyed streams and key derivation with empty and UTF-8
contexts. It starts every destination byte at the complement of the
expected value, checks counters after each input byte and continues each
stream after finalization. Synthetic stack contents exercise 54 carry
lengths, the last permitted byte and seven atomic refusals. Those
synthetic checks concern counters and stack access only.

The consumer replayed 366 of 381 obligations. All 15 remaining assertions
belong to two original tests, which passed at runtime along with eight
examples. The proof tracks occupied levels by the population count of
completed chunks. With `--controls`, changing the initial flags, stack
index, block limit, carry divisor or committed chunk count must reopen
exactly nine obligations across the five edits. The finite comparisons
leave the general digest correctness question open.
