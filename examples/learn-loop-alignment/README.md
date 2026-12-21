# Verify a nested loop against an unrolled inner loop

The original makes two visits per row using an inner loop. The candidate
makes those calls explicitly. The number of rows comes from the input.
Each visit can replace the entire mutable byte.

Run from the repository root with the pinned Lean 4.30.0 installation.

```sh
out=$(mktemp -d)
kamotsu --package examples/learn-loop-alignment learn --compare \
    --item walk::original --as walk::optimized --prove-equivalent all \
    --equivalence lean-full-state --out "$out/proof"
kamotsu --package "$out/proof" learn --check-equivalence --equivalence lean-full-state
```

The generated Lean proof expands the two inner visits and checks the final
false guard. It then uses induction on the outer loop. The comparison
quantifies over every initial byte and every sequence of helper writebacks.
Each side must produce the same return value, final byte and sequence of
calls with identical arguments.

Try reversing the two column arguments in the candidate in a temporary
copy. The example outputs stay the same because the concrete visitor adds
the column to the state. An opaque visitor could instead replace the byte
with the column, making the order observable. The Lean comparison rejects
the edit.

See the [proof rules and limits](../../docs/learn.md#check-a-full-state-comparison-in-lean).
