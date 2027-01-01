# Checking lowering decisions

Run `lake env bash audit/NativeProof/lowering.sh initial_case` from
`formal/lean` with a current Kamotsu on PATH. Each JSON filename here
names a check. Supply its stem as the first argument. Add `--mutations`
after compiling the audit modules with `lake env bash audit/NativeProof/check_modules.sh`.
Use `--write` to refresh a reviewed extraction. The ordinary invocation
compares the generated text with the tracked Lean source.

The [Makoto reader](src/main.mkt) finds the declared ranges of the
production sources in `toolchain/` in order.
For checks with a digest it compares the decisions with their reviewed
spellings and restores the original spelling before checking the SHA-256
digest of each whole region. Some regions join multiple ranges.
A range with `second` comes from the
further modules that [the launcher](../lowering.sh) names for the check.
Unexpected changes to surrounding operations require source review.

Checks with a `.lean.in` template [match source fragments](src/projection.mkt)
and derive named fields from the observed choices and operands. Each
pattern alternates literal text and captures. A capture accepts a number
or maps one of a list of reviewed spellings to Lean text. A helper
such as `and` can refer to an earlier capture. A `block` or an `arm`
[translates the statements](src/arms.mkt) of one arm of a writer, and
`elements` the operands of one arm of an encoder. Both refuse a statement
that they do not know. Templates use `@name@` to insert that text and `@@`
for a literal at sign.

A check can also list `refusals`. These are source edits with a short name
that the reader must refuse, because they change something that no field
of the lift shows.

The [integer reader](src/limits.mkt) derives the well-formedness bounds
from Core's integer declaration, bit widths and signed variants. The
implication check also runs the [production pass](../production/implications.mkt)
of the checkout on seven goals.
Add `--declaration` to `guarded_sum` to check the emitted ledger sum
declaration and replay its Lean module independently.

Run `range_rules --mutations` to check the arithmetic, expression,
learned-fact and verdict consumers.
The two radix checks parse the recursive expressions and apply the original
fingerprints to the surrounding classifier and helper functions. They
restore each inspected field to its reviewed placeholder before hashing.
Run `radix_rules --mutations` and `radix_codec_rules --mutations` to cover
the classifier, lexical range traversal and wrapper checks.

`worklist_table` and `scheduler` use the [runner's gate observer](../runner/src/worklist.mkt).
Both commands support `--write`. Add `--mutations` to `scheduler` for six
changes to the production loop.

Four further checks use the [runner](../runner/src/sources.mkt)
through the same launcher. Run `vector_slice`, `field_slice`, `scoped_render`
and `intern_cases` with `--mutations` to exercise their controls. These
four have no file regeneration mode.

The generated files retain the original banner comments, including
historical tool names, to preserve the bytes of audited modules.
[The launcher](../lowering.sh) stages each changed source in isolation.
[The Lean runner](../run_mutations.sh) requires a successful baseline,
successful compilation of each changed source lift, and a located error
in the intended downstream proof. The sequence constructor audit also
checks three unsupported argument changes with `--source-controls`.

The statement printer lifts use the [restricted write parser](src/printer.mkt).
It accepts only instructions for the current binder, premise or claim and
round-trips the producer's string literals through the UTF-8 string decoder.
The operator table must match the reviewed numbers of the operators, in order.
The recursive descent lift reads the [comparison and bound tables](src/descent.mkt)
of `ob_schemas.mkt`, including both polarities, endpoint order and the move limit.

```sh
bash audit/NativeProof/lowering.sh statement_frame --mutations
bash audit/NativeProof/lowering.sh statement_carriers --mutations
bash audit/NativeProof/lowering.sh recursive_descent --mutations
```

The three commands challenge 11 statement assembly decisions, 12 carrier
and operator decisions, and four recursive decisions. Each altered
recursive lift must fail in the designated consumer.

Three more checks have a command of their own, which starts the launcher.

```sh
bash audit/NativeProof/selector_dispatch.sh --mutations
bash audit/NativeProof/statement_terms.sh --mutations
bash audit/NativeProof/statement_term_syntax.sh --mutations
```

- The selector check derives each dispatch route, the conditions that guard
  it and the messages of its refusals from `np_translate.mkt`, and the list
  of composite selectors from `np_cert.mkt`. The pinned `SelectorDispatch`
  proof checks the result.
- The printer check derives the binder operations, the counters and every
  arm of the term printer from `ob_term.mkt`. Each loop becomes structural
  recursion over a Lean list. The lift contains the printer twice, with its
  nesting limit and without it. `StatementTermLimit` proves that the limit
  refuses some terms and never changes a text. The printer models the three
  unsigned counters with natural numbers. Bounds on actual runs require the
  separate counter and released-statement checks.
- The syntax check derives the JSON encoding of each binder, carrier,
  pattern and term from [`po_json.mkt`](../../../../../toolchain/nativeproof/observe/po_json.mkt).
  The digests also cover the ordered export of the goals and the call that
  prints their statements. The `StatementTerms` and `StatementTermGoal`
  proofs compare both models.

These checks assume the reviewed meanings of the standard library and of
the functions that no lift contains. The [inventory
checks](../runner/README.md) also exercise the compiled countdown walkers,
intrinsic ledger and datatype consumers.
