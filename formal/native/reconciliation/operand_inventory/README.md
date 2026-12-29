# Open execution arguments

Run `sh formal/native/reconciliation/operand_inventory/test.sh` with a
matching Kamotsu, `jq` and `shasum`, or supply an existing checker binary
as its only argument.

The [archive reader](../execution_dimensions.py) supplies six compact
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
