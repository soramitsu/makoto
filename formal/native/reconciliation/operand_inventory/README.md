# SME dimensions and open execution arguments

Run `sh formal/native/reconciliation/operand_inventory/test.sh` with a
matching Kamotsu, `jq` and `shasum`, or supply an existing checker binary
as its only argument.

The [packet reader](../operand_proofs.sh) supplies the inputs for two stages.
For [SME dimensions](../execution-dimensions.md), `:dimension` checks one
Sail decoder, its typed signature, ordered fields and calls, C control
operations and parent shape indices. It emits one row only after checking
all five alternatives and their return edges. For a computed slot it
checks the two divisions and products against the actual integer scratch
bindings. The signature reader independently compares the C tokens.

`:dimension-rows` takes all 39 rows, the [Lean template](DimensionRows.lean.in),
Sail prelude and runtime source. It writes one JSON line with the counts,
followed by the Lean inventory. `:dimension-edits` applies 20 source and
C mutations to unchanged examples. The packet reader also changes one
parent shape. The [local test](test.sh) covers folded and computed calls,
token diagnostics, 39 projected rows and 33 refusals on synthetic inputs.

For the remaining argument inventory the reader supplies six compact
JSON inputs. They describe the report metadata, execution sites, shape
tables, named and anonymous argument orders, and dimension rules.
[The checker](src/main.mkt) subtracts the 195 dimension bindings and
classifies each remaining argument by family. Its output preserves
decoder, call and argument order for [composition](../operand_catalog/README.md).

[The fixture](corpus.jq) covers 5,848 positions in 2,901 calls. The test
compares the complete output against a digest from the independent
reader, checks the effect of reordering the lookup tables and exercises
29 changed inputs. Run the [archive checks](../execution-sites.md) to
authenticate the inputs and replay the proof modules.
