# Arm dispatch table comparison and Lean generation

Run `sh formal/native/reconciliation/dispatch_tables/test.sh` with a
Kamotsu from this checkout. An optional argument supplies a frozen
executable. The fixture includes a 130-clause group crossing a chunk
boundary, empty groups, two top-level routes, 26 forced exceptions and
62 retail links. The expected outputs come from an independent reading
of this fixture.

[The audit driver](../dispatch_audit.py) passes ordered observations
from the independent [Sail](../dispatch_clauses/README.md) and [C](../dispatch_decode/README.md)
readers. Both inputs contain group tables, catch-all locations and
selector routes, in that order. The C input appends the number of calls
whose exception flag is checked.

* `compare SOURCE GENERATED` converts masks and shifts to field tests
  before checking tuple order, guards, destinations, exception bits and
  locations. Only the last arm of each selector can be unconditional on
  the C side. `convert FIELDS` translates batches of tests or arguments
  for the audits of individual instruction families.
* `modules SOURCE GENERATED` emits ordered JSON mapping Lean module
  names to source. Both input representations appear independently in
  the generated files. Empty groups get a single empty chunk. Each
  nonempty group is split into at most 128 clauses per chunk.
* `classify TABLES` computes the forced exception tags directly from
  the positive tests. `classification TABLES` emits their Lean check.
* `handlers TABLES FUNCTIONS BINDINGS` compares call lists in the Lean
  text and checks all 62 symbols against the A64 rows before emitting
  the handler interface.
* `bridge TABLES FUNCTIONS BINDINGS` also changes the source tag, the
  generated tag and one decoder symbol separately. All three edits
  must fail the handler check.
* `closure ROOT FILES` follows the last import first and visits each
  reachable module once. A missing dependency on a reachable path
  rejects the input. This traversal selects the required sources.
  The separate build planner checks for import cycles.
* `shared PRIOR DISPATCH` requires the source sets to agree on
  `SailFields` and to share no other module. `retail FILES LOGS COUNT`
  checks the seven retail conclusions and the silent interface module,
  hashes every supplied source and records how many previously checked
  objects were trusted. A fresh run uses zero. The other accepted count
  includes every parent module, excluding the two new modules.
* `controls` lists the 27 generated and three source changes.
  `mutate INDEX REGION` isolates a definition and applies the selected
  edit. The audit driver sends it back through the same readers and
  comparison used for the original dispatch.

`TABLES` is the source group object. Group order and the order of rows
within a group determine the generated import and term order.
[Full replay](../dispatch.md) requires the corresponding archives,
source and generated model, including their original source locations.
The standalone regression checks the native reader and generated text.
Lean and the independent C probe are separate qualification steps.
