# Checking lowering decisions

Run `lake env bash audit/NativeProof/lowering.sh initial_case` from
`formal/lean` with a current Kamotsu on PATH. Each JSON filename here
names a check. Supply its stem as the first argument. Add `--mutations`
after compiling the audit modules with `lake env bash audit/NativeProof/check_modules.sh`.
Use `--write` to refresh a reviewed extraction. The ordinary invocation
compares the generated text with the tracked Lean source.

The [Makoto reader](src/main.mkt) finds the declared Rust ranges in order.
For checks with a digest it compares the decisions with their reviewed
spellings and restores the original spelling before checking the SHA-256
digest of each whole region. Some regions join multiple ranges.
The sequence reader places a newline
between its ranges. The pointwise copy reader takes its second range from
the Ukehi unfolding implementation. Unexpected changes to surrounding
operations require source review.

Checks with a `.lean.in` template [match Rust fragments](src/projection.mkt)
and derive named fields from the observed choices and operands. Each
pattern alternates literal text and captures. A capture accepts a number
or maps one of a list of reviewed Rust spellings to Lean text. A helper
such as `and` can refer to an earlier capture. Templates use `@name@` to
insert that text and `@@` for a literal at sign.

The [integer reader](src/limits.mkt) derives the well-formedness bounds
from Core's integer declaration, bit widths and signed variants. The
implication check also compiles the observed function into the Rust probe.
Add `--declaration` to `guarded_sum` to check the emitted ledger sum
declaration and replay its Lean module independently.

The [interval reader](src/interval.mkt) reconstructs fact directions,
strictness and reflexivity from Rust match arms. Run `range_rules --mutations`
to check the arithmetic, expression, learned-fact and verdict consumers.
The two radix checks parse the recursive expressions and apply the original
fingerprints to the surrounding classifier and helper functions. They
restore each inspected field to its reviewed placeholder before hashing.
Run `radix_rules --mutations` and `radix_codec_rules --mutations` to cover
the classifier, lexical range traversal and wrapper checks.

`worklist_table` and `scheduler` use the [runner's finite port probes](../runner/src/worklist.mkt).
Both commands support `--write`. Add `--mutations` to `scheduler` for six
changes to the production loop.

Four further checks use the [runner's Rust reader](../runner/src/rust_source.mkt)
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
The operator table must match the reviewed Rust enum, in order.
The recursive descent lift reads the [comparison and bound tables](src/interval.mkt)
from Ukehi, including both polarities, endpoint order and the move limit.

```sh
bash audit/NativeProof/lowering.sh statement_frame --mutations
bash audit/NativeProof/lowering.sh statement_carriers --mutations
bash audit/NativeProof/lowering.sh recursive_descent --mutations
```

The three commands challenge 11 statement assembly decisions, 12 carrier
and operator decisions, and four recursive decisions. Each altered
recursive lift must fail in the designated consumer. The [inventory
checks](../runner/README.md) also exercise the compiled countdown walkers,
intrinsic ledger and datatype consumers.
