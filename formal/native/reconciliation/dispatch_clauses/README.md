# Scattered Arm instruction clauses

Run `sh formal/native/reconciliation/dispatch_clauses/test.sh` with a
Kamotsu built from this checkout. An optional path selects a frozen
checker. The synthetic input contains all 19 declarations, a T16
exception tree, both forms of negative guard and 3,939 numbered
handlers. The fixture compares the resulting bytes with independent
reference hashes and changes individual clauses, routes and tags.

The [packet reader](../dispatch_audit.py) authenticates the complete input
order with [the Sail preflight](../sail-preflight.md) and passes the
file names and bytes to Makoto. The independent C reader sees only the
generated translation unit. [The callee audit](../dispatch_formals/README.md)
reads the original binders and compares actual argument order against
the recovered field slices.

- `read NAMES FILE...` takes a JSON list of relative names and the
  corresponding files in build order. It checks where scattered clauses
  occur and returns the ordered tables, miss locations and selectors.
  All tags from 1 through 3,939 and all handler names must be unique.
- `group GROUP NAME FILE` reads one group in source order for the T16
  condition audit. `clause NAME FILE` consumes exactly one isolated
  clause including its closing brace. Both use NAME for source locations.
- `declarations START END` checks the scattered definitions and their
  catch-all arms, then resolves both entry selectors.
- `pattern WIDTH FILE` and `selector FILE` expose the opcode tests.
  Each triple contains the least significant bit position, width and
  value. A complete binary literal has width zero. Vectors and
  selectors use `std::bit_text::masked_runs` to preserve the order of
  maximal fixed runs.

The [dispatch comparison](../dispatch_tables/README.md) checks the
independently read tables and produces the Lean declarations. See
[the reproduction commands](../dispatch.md#reproduction) for the
pinned model, toolchain and larger proof boundary.
