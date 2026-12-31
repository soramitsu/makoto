# FPToFixed source and emission checks

Run `sh formal/native/reconciliation/vector_fixed/test.sh` with a
Kamotsu built from this checkout. An optional argument supplies a
frozen executable. The script uses short excerpts which reproduce
the required statements, field names and control flow. They are
inputs to a reader. They are never compiled, linked or executed.

The [trial driver](../fixed_closure/README.md) loads the pinned Sail tree,
runtime and two model variants. It asks `functions` for the names of
the 17 required C definitions, reads those definitions from each model,
then calls the native reader.

```sh
vector_fixed bind generated.json policy.json sail.c v8_base.sail prelude.sail stubs.sail impdefs.sail
```

The two JSON inputs map names to entire C definitions. Both must yield
the same canonical binding object. This includes the hashes of all ten
source and generated functions, seven C helpers and thirteen runtime
operations. Each model must also reject the 17 altered inputs reported
in the controls table.

* [expression](src/expression.mkt) parses Sail arithmetic with explicit
  precedence. Arithmetic is represented as expression trees and decimal
  real constants preserve their spelling.
* [assignments](src/assignments.mkt) resolves C temporaries and conversions
  separately, preserving repeated writes. The unpack, saturation and
  rounding checks compare these terms and their branch predicates with
  the source terms and the expected numerical operations.
* [support](src/support.mkt) checks dispatch, exceptions and exact runtime
  steps. [binding](src/binding.mkt) verifies helper definitions, applies
  the negative controls and collects the hashes and tables.

The `expression`, `writes`, `unpacking`, `signed`, `unsigned`, `rounding`
and `runtime` commands isolate single checks. See [the argument
reader](src/main.mkt) for the file order.

The fixture digest comes from an independent reading of the same
excerpts. The test exercises the source checks and the two-model
comparison. [Full qualification](../closure_vector.md) also requires
the parent decoder receipts, both linked observers, the independent
arithmetic oracle and Lean replay.
