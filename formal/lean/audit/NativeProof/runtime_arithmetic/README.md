# Interpreter word arithmetic

From the repository root run

```sh
bash formal/lean/audit/NativeProof/runtime_arithmetic.sh
```

Use a matching Kamotsu and a Rust compiler supporting edition 2024.
Set `KAMOTSU` to select the compiler or `RUNTIME_ARITHMETIC` to reuse a
prebuilt observer. Add `--write` only when regenerating
[the definitions](../RuntimeWordSource.lean), then recheck
[the independent proof](../RuntimeWord.lean).

The [source projection](src/paths.mkt) extracts the real integer bounds and
specializes the checked add, subtract and multiply arms to the symbolic
[Word interpreter](../runtime_arithmetic.rs). The concrete range methods
execute over Rust integers. The symbolic code must use only
[reviewed names](allowed.txt). The audit requires the six result and
host-safety rows from the u64 and usize paths to agree. A separate execution
replaces addition with subtraction.

[The dispatch check](src/dispatch.mkt) examines the actual value carriers,
word view, ordered comparison arms, equality polarity and binary dispatch.
The two [arbitrary-precision](big_binary.rs.in) [paths](big_shift.rs.in)
are checked as source and have no word interpretation.

The previous audit accepts the [earlier equality path](legacy.rs.in) from
`697841d6`. It rejects the comparison recorder introduced by `c029b223`.
For the latter the Makoto audit checks the two [observation calls](equality.rs.in),
the complete [recorder](feedback.rs.in), default disabled state and
[opt-in runner](runner.rs.in). These checks cover the order of operand reads,
the 32-comparison limit, matching machine types and exclusion of wide words.
[Six changes](feedback.json) exercise those guards. Changing equality
polarity must change the generated definition. [Four further edits](controls.json)
must be refused before an arbitrary-precision operand could reach the
machine-word model.

Both reviewed revisions produced the original Lean definitions. Bounds,
ordinary and mutated symbolic Rust code matched byte for byte. Differential
checks agreed on 21 arithmetic source controls, 23 comparison controls and
428 Rust block projections from the other audits. Ten recorder changes and
twelve altered symbolic rows were rejected.
