# Release effect groups

Run `sh formal/native/release/effect_groups/test.sh` with a Kamotsu built
from this checkout. An optional first argument selects an existing executable.
The tests exercise the same Makoto checker used by the normal-return,
composition and library progress drivers.

Use the [native driver](../normal_effects.sh) to replay just the linked
Darwin entry adapter or the SHA entries, including the closed calls. The
image and Core must come from the same release.

```sh
sh formal/native/release/normal_effects.sh adapter "$image" "$out/adapter"
sh formal/native/release/normal_effects.sh sha "$image" "$core" "$out/sha"
```

The remaining [effect observers](../normal_effects.py) share the Core,
image and Lean interpreters. They pass their outputs to
`effect_groups MODE OBSERVATIONS.json [CODE]`. The checker emits JSON on
success and publishes no rows on rejection.

- `selection` checks the exact scalar or encoder entry set. `sha` checks
  that each row follows all its dependencies, and checks the final inventory
  against the Core.
- `sha-prefix` checks the accumulated prerequisite proofs before a dependent
  entry is attempted. `sha-all` checks every name in the completed group
  against the linked Core and returns the original evidence rows.
- `units` and `fixtures` select the closed programs. `literals` checks that
  the three fixtures have no excluded paths and both negative controls ran.
  It attaches the formatting cache requirement and mutation counts.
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

The `witnesses` command indexes sorted candidate files by the SHA-256
digest of the complete DIMACS stream. Only the first retained directory
for a digest is selected. This is an advisory lookup. The
[solver adapter](../../core_lrat.sh) compares the regenerated problem bytes,
and Lean and the independent RUP checker replay the chosen proof.
