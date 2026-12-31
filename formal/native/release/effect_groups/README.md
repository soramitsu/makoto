# Release effect groups

Run `sh formal/native/release/effect_groups/test.sh` with a Kamotsu built
from this checkout. An optional first argument selects an existing executable.
The tests exercise the same Makoto checker used by the normal-return,
composition and library progress drivers.

Use the [native driver](../normal_effects.sh) to replay the linked
Darwin entry adapter, SHA entries and frame entries, including the closed
calls. The image, Core and lowered Lean definitions must come from the
same release. Collect all eleven proof families in a fresh archive, then
use its receipt to check every retained entry again.

```sh
effects=formal/native/release/normal_effects.sh
sh "$effects" "$image" "$core" "$definitions" "$out"
sh "$effects" "$image" "$core" "$definitions" "$out/rechecked" --replay "$out/normal-effects.json"
```

`--witnesses DIR` selects an optional source of LRAT candidates. With
`--replay`, the old generation supplies those candidates by default. The
[collector](collect.sh) starts at most three independent proof jobs at
once, then uses Makoto’s two inventories of proven entries to check the
container routines and the closed programs in order. It checks input and
proof-source stability before replacing the public receipt. The
[release driver](../verify.sh) also supplies independent, source-bound A2
observations. These are included in its linked inventory and omitted when
comparing an earlier standalone archive.

To check one group, use its subcommand. The frame check accepts older
Core programs without a bounded header operation even if definitions are
omitted. The closed check takes a JSON array of available function names.

```sh
sh "$effects" crc16 "$image" "$core" "$out/crc16"
sh "$effects" text "$image" "$core" "$out/text"
sh "$effects" literals "$image" "$core" "$out/literals"
sh "$effects" closed "$image" "$core" "$out/closed" "$available"
sh "$effects" adapter "$image" "$out/adapter"
sh "$effects" sha "$image" "$core" "$out/sha"
sh "$effects" frames "$image" "$core" "$definitions" "$out/frames"
```

The [checker](src/main.mkt) reads the native observations and
[Saniwa mutation receipts](../../saniwa/verify.sh). The independent
[Core verifier](../../core_verify.py) and [closed interpreter](../../core_closed.py)
provide the symbolic executions. Each Makoto command emits JSON on
success. A failed worker blocks publication.

- `checked-entries` applies `selection` to the exact scalar or encoder entry
  set, preserving producer order and full-width integers. `sha` checks
  that each row follows all its dependencies, and checks the final inventory
  against the Core.
- `sha-prefix` checks the accumulated prerequisite proofs before a dependent
  entry is attempted. `sha-all` checks every name in the completed group
  against the linked Core and returns the original evidence rows.
- `units` and `fixtures` select the closed programs. `literals` checks that
  the three fixtures have no excluded paths and both negative controls ran.
  It attaches the formatting cache requirement and mutation counts.
- `frame-mode` selects the basic or streaming header proof from the Core.
  `frame-report` retains the original rows, measures the linked CRC entry
  and combines the streaming range proof with its source-level theorem.
- `frames` checks coverage, agreement among the streaming image digests,
  and each entry's dependencies on other functions and private helpers.
- `generated REQUEST INVENTORY IMAGE` removes the retained Core addresses
  from the checked image inventory. It binds the CRC routine, the formatter
  cache and the Darwin entry adapter to their unique instruction symbols,
  proof observations and linked byte ranges. A missing proof, ambiguous
  symbol or unaccounted function stops publication.
- `adapter-image` reads the image reader's address and instruction bytes.
  `adapter-report` checks the compiled source digest. The fixture command
  `adapter ADDRESS BODY MODEL TEMPLATE` renders the
  [Unit entry proof](../normal_effects.lean.inc) using the two linked
  instructions and a changed immediate. The host checks both results
  with Lean and `leanchecker` and compares the compiled source digest
  with the proposed receipt.
- `families` checks and orders the eleven normal-effect groups.
  `replay-families` also permits the independent A2 observations and
  leaves them outside this inventory.
- `index REQUEST IMAGE CORE PROOFS CALLEES SOURCES` checks the generated
  helper identities, linked callees and proof coverage. It binds the
  [normal-effect receipt](src/reports.mkt) to the exact input and archive
  bytes. With a previous report it checks the two input digests, both
  inventory digests and the adapter receipt before publication.
- `replay REPORT IMAGE CORE PROOFS CALLEES REGENERATED` checks the archived
  byte digests, then compares both archives with the regenerated proof and
  callee maps. Reordering object keys preserves an observation. Changing
  an array position or a recorded value fails replay.
- `containers` takes the linked code as a separate byte stream. Each
  `[name, address, end]` row in the sorted routine table names a consecutive
  span ending at an exclusive byte offset. Empty spans are import stubs.
  The checker scans every direct B and BL, including fallback code, then
  emits entries in dependency order. A blocked pass fails. The limits are
  512 routines, 64 candidate rows per group and 32-bit linked addresses.
  `complete` requires 39 distinct container entries before the reader-domain
  proof can be published.
- `linked REQUEST CORE RANGES LINKS IMAGE` reconstructs this sorted
  routine table from the checked image and Core. It applies the same
  dependency scan to seven ordered groups from the
  [container driver](../container_entries/README.md). The request names
  already established declarations in `available` and gives each group's
  name-to-word-count map in `groups`. The checker preserves observation
  order within each pass, verifies the required prefix and UTF-8 entries,
  and applies the same completeness check to all emitted rows.

These checks qualify how evidence is combined. The proof observers remain
responsible for the actual source, ABI, execution and memory obligations.

The `crc16` and `text` modes consume the release observers' instruction
counts. They preserve the two complete copy proofs, bind the wrapper
dependencies on the prefix and UTF-8 proofs, and require the ordered Text
and payload copy entries. The linked release produced two CRC16 rows and
seven text rows. The fixture reverses the two copy proofs and removes a
text-object observation to exercise rejection.

## Index and replay

The [archive driver](archive.sh) consumes a JSON object mapping each of
the eleven checker names to its completed rows. The index command also
reads `crc64/helper.json` from the stage directory, proves the C adapter,
binds all three generated functions to the image, and checks the callee
graph before publishing the proof inventory, callee list, source hashes
and report. Add a final report argument to compare a prior run. The
replay command takes a published report with a `proof_directory` and
regenerated observations. It accepts the extra A2 group and compares
the original eleven families against both inventory files.

```sh
sh formal/native/release/effect_groups/archive.sh index "$image" "$core" "$groups" "$stage"
sh formal/native/release/effect_groups/archive.sh replay "$image" "$core" "$groups" "$report"
bash formal/native/release/effect_groups/witnesses.sh "$archive" "$witness_index"
```

The [witness adapter](witnesses.sh) lists regular files without following
directory links. `witness-paths` pairs each retained problem with its LRAT
in the same directory, raw or [compressed](../../proof_store.sh), and sorts
by path component, preserving spaces and line breaks. The `witnesses`
command indexes sorted files by the SHA-256 digest of the complete DIMACS
stream. Only the first retained directory for a digest is selected. This is
an advisory lookup. The [solver adapter](../../core_lrat.sh) compares the
regenerated problem bytes, and Lean and the independent RUP checker replay
the chosen proof.
