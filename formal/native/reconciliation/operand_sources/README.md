# Local operand producers

This package reads Sail assignments and generated C writes in decoder
order. The [operand packet host](../operand_proofs.sh) authenticates the
inputs, batches the decoders and passes the observations to
[operand_atoms](../operand_atoms/README.md) and
[operand_replay](../operand_replay/README.md).

```sh
sh formal/native/reconciliation/operand_sources/test.sh
```

The script accepts an existing checker as its optional first argument.
Otherwise it builds a temporary package using `KAMOTSU` or the first
`kamotsu` on the path. The tests use `jq`, `shasum` and shell utilities.
The fixture digests come from the previous producer reader. The
[full packet commands](../execution-operands.md) also require the original
Sail and C inputs.

## Reader interface

Each mode reads a nonempty JSON array of requests from a file and emits
one array of results in order. Invalid requests fail the batch.

* `term` parses an argument expression without expanding identifiers.
  `sail` reads a whole decoder. It records widths, initial types, ordered
  bindings, local copies, first definitions, calls and expression trees.
  `predicate` also records the checked two-bit predicate inputs.
* `generated` indexes the writes, scratch initialization, declarations
  and calls in the C body. `target` takes that body and a width table.
  It completes each expression at its last write and records the
  transitive dependencies. A temporary can refer only to producers
  completed before the use, apart from explicit self-references.
  `scalar` permits the additional two-copy replication and six-bit
  zero case used by the scalar reader.
* `bindings` checks each pair of ordered actuals. For a named local it
  checks declaration order, follows the shadow chain and expands one
  definition per emitted name. For an anonymous slot it checks the cast,
  expression and complete sequence of writes to each dependency.
  `query` replays particular pairs for changed calls and downstream
  stages. The source and C expression readers derive their own trees.
* `observation` constructs the atom classifier input from the histories,
  frame positions and original source lines. Unrecognized assignments
  can remain unresolved when unrelated to a checked argument. A comparison
  reaching an unresolved producer fails. The grammar is restricted to
  the pinned emission and bounds recursive expansion.

The checker preserves alternatives in lexical order. It leaves path
reachability, callee implementations and runtime effects to separate
checks. The archive host always reparses the authenticated sources and
replays source edits. It never uses these standalone examples as proof
inputs.
