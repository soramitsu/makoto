# Scalar input bindings

Run the standalone regression with a Kamotsu built from this checkout,
`jq`, `gzip` and `shasum`.

```sh
sh formal/native/reconciliation/scalar_bindings/test.sh
```

Set `KAMOTSU` to choose the build tool or supply a checker binary as
the first argument. The script builds in a temporary directory by default.
It reconstructs [two small examples](cases.json) of direct and inlined
locals, compares the inputs and results of each pass with the previous
reader and rejects nine edits. The compressed position and catalog
observations exercise the full population and its ordering. They came
from a reconstructed C input. They are regression fixtures only.

For [the packet run](../execution-sites.md), the [archive host](../operand_proofs.py)
checks the source hashes and the execution and decoder reports before
submitting the original observations. Each mode reads a JSON file and
fails the whole request on an invalid record.

* `select` groups the 2,666 scalar positions by their 1,261 decoders.
  The order of positions for each decoder is significant.
* [`prepare`](src/field_rows.mkt) checks the target, retained and pruned
  Sail calls, opcode pattern, slices, C header and emitted argument slots.
  It constructs the width map and the named and anonymous producer queries
  for [operand_sources](../operand_sources/README.md).
* [`collect`](src/bindings.mkt) checks both producer trees against the
  position record. For a local byte it checks the declaration and uses
  a second observation with its width in scope. Expansion follows each
  local through earlier writes. It checks fields and [constants](constants.json)
  by name, rejects cycles and requires an inlined `scale` to match the
  unique scratch history. It supplies definitions, selectors and position
  types to [scalar_forms](../scalar_forms/README.md). The constants file
  is the second input to `collect`.
* `guarded` emits the 576 ordered decoder, local and C slot triples used
  by the write reader. The fixture modes `sample` and `choices` apply
  the corresponding `select` and `guarded` operations on smaller samples
  without the full population counts.

The reader checks the relation between the supplied syntax observations.
It depends on the authenticated source views and producer readers.
The generated Lean declarations address the typed scalar operations
separately.
