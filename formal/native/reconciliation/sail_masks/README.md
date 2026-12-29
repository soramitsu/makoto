# A64 clause masks and field reconstruction

Run `sh formal/native/reconciliation/sail_masks/test.sh` with Kamotsu built
from this checkout, jq and shasum. Set `INSTRS64` to the absolute path to
the [pinned instruction source](../README.md) to compare the entire table
digest and exercise the vector selector against an actual instruction.
An optional first argument selects a frozen executable.

- `table SOURCE` reads 1,036 numbered clauses in order, checks both SEE
  numbers and returns the mask, fixed value, tag, ordered field slices
  and decoder name for each. Binary literals and 32-position bit lists
  are accepted. This structural mode can also read test fixtures.
- `extract JSON` checks an individual word against a supplied clause.
  The variable fields and the fixed bits must reconstruct the whole
  word without overlaps. The caller supplies the alias table from
  [spellings.json](spellings.json).
- `decode SOURCE JSON` authenticates the source digest before applying
  the table to the requested words. The request selects the base, caller,
  counter or vector audit and supplies the spellings and words. The
  reader permits only the overlaps recorded for that audit. Clause 661
  has an additional guard and any word reaching it is refused. The base
  report includes the EXT sites and the match counts.
- `ext JSON` checks the 128-bit EXT fields and emits the destination
  and source byte selections in descending destination order. The
  [independent comparison](../isa_crosscheck.py) uses Z3 to check these
  selections against the machine-state expressions.

A successful table comparison establishes the selector and slice data.
The separate execution and effect comparisons still depend on their
own inputs and models.
