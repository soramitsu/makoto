# Disabled branch recording and profiling

These checks project the three recording and sampling procedures,
four guards and four register reads described in the
[comparison](../branch-profile.md). Run the portable checks from the
repository root with a matching Kamotsu.

```sh
sh formal/native/reconciliation/profiled_branches/test.sh
PROFILE_LEAN_BIN="$LEAN_BIN" sh formal/native/reconciliation/profiled_branches/test.sh
```

The first command checks synthetic headers and programs, both generated
Lean file digests, two parsed views, 24 recorded source edits and 36 refusals. The optional
second run uses Lean 4.30.0 and leanchecker on the closed path definitions,
layout operations and generated theorems. It omits the two `caller`
theorems and `cross`, which require the full trajectory. It checks
33 generated declarations and four helper declarations without adding
any assumptions. Their reported dependencies are drawn from `propext`,
`Quot.sound` and `Classical.choice`.

## Evidence boundaries

* [Source extraction](src/sources.mkt) requires the function headers,
  guard prototypes and named field accessors. It cuts the two Sail guard
  continuations at their explicit boundaries and rewrites only the two
  ordered constructor matches. Each changed program is parsed anew.
* [Lowering](src/lower.mkt) recovers stopped regions using enclosing
  branches, then remaps jumps using `std::forward_edges`. A destination
  inside a stopped region maps to the stop. The supported expressions
  and variables are specific to the seven procedures.
* [The comparison](src/tables.mkt) checks the source digests, body pins,
  register accessors and changes to the projected programs. A compiler
  may omit one unreachable failure instruction in each of two bodies.
  A fall-through or explicit edge into a removed stop is rejected.
* [The Lean emitter](src/witness.mkt) checks the complete canonical path
  and edit digests before using any observed instruction in proof text.
  The two small JSON fixtures contain the pinned projections needed for
  those checks. They contain no generated model or compiled proof object.

The [projection](../regenerated_projection.py) runs these steps and the
[C binding comparison](../helper_bindings/README.md). The `parse` mode
fills in the instructions with the grammar of `std::sail_syntax`, which
does not use the lowering below.
Run the [regeneration flow](../regenerated-sail.md) with the complete
inputs for the full imported proofs. The migration comparison used both
pinned Sail revisions and the archived C model on both sides. The C ledger
bound 56 definitions and 932 static cells. Both reports and Lean files,
including the projections for all 24 changes, matched the earlier readers
byte for byte. The two permitted stop omissions were also checked on
the actual instruction lists with their displacements adjusted. These
tests do not cover the distinct Sail 0.19 C model or the full archive
of supporting trajectory modules.
