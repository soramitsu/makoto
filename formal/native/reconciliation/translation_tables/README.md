# Translation bodies to Lean tables

This package reads the Arm translation wrapper and the TLB context builders,
once in Sail and once in generated C. It runs each body on every input of a
small model and writes the results as tables for two Lean modules. It is
the native form of `translation_flow.py` and `translation_context.py`, which
stay until `regenerated_projection.py` and `regenerated_tokens.py` stop
importing them.

| Part | Bodies | Module |
| --- | --- | --- |
| `flow` | `AArch64_TranslateAddress` in the old and new Sail source, the snapshot and the current model | `AddressInstances` |
| `context` | the regime selector, the four builders, their caller and `AArch64_GetTranslationStartInfo` | `ContextTables` |

```sh
translation_tables flow project OLD_SAIL NEW_SAIL SNAPSHOT_C CURRENT_C >flow.json
translation_tables flow witness flow.json >AddressInstances.lean
translation_tables context project NEW_SAIL CURRENT_C SPANS >context.json
translation_tables context witness context.json >ContextTables.lean
```

`SPANS` is the output of `compiler_views index CURRENT_C`. `project` prints
canonical JSON with both tables, the digests of the bodies and the outcome of
the fixed controls. Each control changes one body. It has to be refused or to
change a table. `observe sail|c BODY` prints the table of one body. For
`context` the argument is a JSON array of the seven bodies in the order of
the call graph.

* [tree.mkt](src/tree.mkt) numbers terms and values for both evaluators.
* [bodies.mkt](src/bodies.mkt) finds the wrapper in a complete source.
* [flow.mkt](src/flow.mkt) runs the wrapper on 384 configurations.
* [context.mkt](src/context.mkt) runs the builders and follows their calls.

The parser is `std::sail_syntax`. A statement, a call or a value outside the
expected set stops the run with a text on the standard error and status 1.
A few malformed bodies ended the Python readers with an internal error. The
package refuses them. It also refuses large integers (from 2^48, or
from 2^44 for a longer decimal spelling) and expressions nested deeper
than 900 levels. A witness is written only for records in which every
row is a list of names.

## Check

From the checkout, with a Kamotsu built from it, run

```sh
sh formal/native/reconciliation/translation_tables/test.sh
```

The test needs jq and takes an optional executable path. It compares both
projections and modules with the output of the Python readers. Each entry of
[cases.json](fixtures/cases.json) changes one word of a body and holds the
digest of the new table or the refusal that those readers gave.

The Sail bodies in the fixture come from Arm v9.4-A `v8_base.sail`. See the
[notices](../REGISTER-SOURCE-NOTICES.txt) for their terms. The C bodies come
from a retained listing of the older model. It has no
`AArch64_GetTranslationStartInfo` and no start or finish of a translation, so
these parts of the C fixture were written by hand after the generator. A run
on the pinned model needs the command in
[the reconciliation report](../regenerated-sail.md).
