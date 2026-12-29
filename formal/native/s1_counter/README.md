# Counter production observations

The [execution audit](../../lean/audit/S1/COUNTER-EXECUTION.md) uses this
reader to compare the production traces with the ordered goal inventory.
The [matrix audit](../../lean/audit/S1/COUNTER-MATRICES.md) regenerates
matrices independently.

Build with a Kamotsu from this checkout. Run
`bash formal/native/s1_counter/test.sh` to check the reader without
an archived release.

* `capture DISPATCH RECOGNIZED` reads four single-member gzip streams.
  It combines the two consecutive parts of the combined release, keeps
  the nested and canonical traces separate, and checks the statements
  and digests in production order. Each coefficient must be a canonical
  integer. All rows of a goal must agree on its width.
* `samples DISPATCH` reads the forwarding and array-length observations
  for the [aggregate audit](../../lean/audit/S1/AGGREGATE.md). It checks
  13 ordered statements and emits the five syntax-only inputs alongside
  the expected declarations, definitions, signed rows and file digests.
  Only the syntax goes to the Lean generator.
* `controls CORE` reconstructs the applicable edits at decoded JSON
  positions. Each output differs from the unmodified canonical Core.
* `write FILES TREE` stages the generated statement and matrix files or
  the goal audit's second set of controls. It accepts only the three
  package names and known fixture paths. Existing files are refused.

The capture packet includes a `files` map of UTF-8 text and a `hashes`
map binding the input files, canonical traces and every generated file.
The Lean audit separately decodes and checks the controls.
