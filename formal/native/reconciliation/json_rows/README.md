# JSON rows

The [operand driver](../operand_proofs.sh) composes the requests of the
Makoto readers with this package. A template is a JSON document. It selects
values from one row and from named documents, applies a fixed set of
functions and copies everything else.

| Form | Meaning |
| --- | --- |
| `$/a/0` | A value of the current row. `$^/a` refers to the row around it. |
| `$NAME/a` | A value of a document given as `NAME FILE`. |
| `$x/{/0}`, `$x/{y/1}` | A step taken from the current row or from the document `y`. |
| `$x/*/2`, `$x/#` | One value of every element, and the number of elements. |
| `$@`, `$^@` | The position of the current row and of the row around it. |
| `$$x` | The text `$x`. |
| `["$!NAME", …]` | A function. [functions.mkt](src/functions.mkt) defines them. |

`map` returns an array, `table` an object, `lines` one document for each
line, `select` the rows whose template is true, and `one` a single result. A
missing value, an unknown function and an argument of another type are
refused.

`slice`, `gather` and `unlines` divide and join the requests to one reader.
`cut` copies definitions out of a C model by their spans, or the scratch
state declared above them. `interface`
declares the layouts and external state named in a plan. `python` and
`counter` print a document as the original Python driver did.

Run `sh formal/native/reconciliation/json_rows/test.sh` with `KAMOTSU`
pointing to a compiler built from this checkout, or pass a built executable.
The expected results were recorded from the expressions of
[`operand_proofs.py`](../operand_proofs.py) on the inputs in `cases`.
