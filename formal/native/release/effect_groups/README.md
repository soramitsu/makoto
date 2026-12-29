# Release effect groups

Run `sh formal/native/release/effect_groups/test.sh` with a Kamotsu built
from this checkout. An optional first argument selects an existing executable.
The tests exercise the same Makoto checker used by the normal-return,
composition and library progress drivers.

The shared host in [normal_effects.py](../normal_effects.py) invokes the
independent Core, image and Lean observers. It passes their outputs to
`effect_groups MODE OBSERVATIONS.json [CODE]`. The checker emits JSON on
success and publishes no rows on rejection.

- `selection` checks the exact scalar or encoder entry set. `sha` checks
  that each row follows all its dependencies, and checks the final inventory
  against the Core.
- `units` and `fixtures` select the closed programs. `literals` checks that
  the three fixtures have no excluded paths and both negative controls ran.
  It attaches the formatting cache requirement and mutation counts.
- `frames` checks coverage, agreement among the streaming image digests,
  and each entry's dependencies on other functions and private helpers.
- `containers` takes the linked code as a separate byte stream. Each
  `[name, address, end]` row in the sorted routine table names a consecutive
  span ending at an exclusive byte offset. Empty spans are import stubs.
  The checker scans every direct B and BL, including fallback code, then
  emits entries in dependency order. A blocked pass fails. The limits are
  512 routines, 64 candidate rows per group and 32-bit linked addresses.
  `complete` requires 39 distinct container entries before the reader-domain
  proof can be published.

These checks qualify how evidence is combined. The proof observers remain
responsible for the actual source, ABI, execution and memory obligations.
