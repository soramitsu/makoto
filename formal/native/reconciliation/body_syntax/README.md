# Trees of instruction bodies

This command prints the syntax trees that the retired `decode_syntax.py` gave its Python
callers. The grammar is in [`std::sail_syntax`](../../../../std/sail_syntax.spec.mkt),
and a native checker should call that module. Neither reads the input as code.

```sh
body_syntax FORM c|sail FILE
body_syntax batch REQUESTS
```

| Form | Input | Output |
| --- | --- | --- |
| `tokens` | any text | the words |
| `expression` | one expression | its tree |
| `block` | statements in braces | their trees |
| `indexed` | the same, with targets such as `x[a][b]` in Sail | their trees |
| `code` | statements in braces | a list with relative jumps |
| `definition` | one function | name, parameters and statements |
| `function` | one function | the same, with jumps for C |

A tree is a JSON array whose first element names it, such as
`["assign",NAME,VALUE,LET]` or `["+",LEFT,RIGHT]`. The module lists all of
them. In `code`, `["test",VALUE,TARGET]` goes to the target when the value is
false and `["jump",TARGET]` always does. Targets count statements from zero.

The first refusal goes to stderr with exit status 1. `batch` reads a JSON
array of `[FORM,LANGUAGE,TEXT]`, or `[FORM,LANGUAGE,TEXT,EDITS]`, and prints an array of `[true,TREE]` or
`[false,REFUSAL]` in the same order.

An edit is a pair of phrases that
[`substitute`](../../../../std/sail_syntax.spec.mkt) applies to the words
before the reading. The Python callers extended the grammar with subclasses.
With `["accdesc . ?","accdesc.?"]` the field of a record becomes an ordinary
target, and `["( * ( & ? ) )","& ?"]` reads the returned value of a helper.

## Check

From the checkout, with jq and a Kamotsu built from it, run

```sh
sh formal/native/reconciliation/body_syntax/test.sh
```

The test takes an optional executable path. The answers in
[fixtures](fixtures) come from the Python reader. They reach every
production and refusal of both grammars. Nesting beyond 400 levels is
refused, where Python stopped at its recursion limit.
