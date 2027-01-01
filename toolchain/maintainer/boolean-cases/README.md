# Replaying Boolean cases

Run these checks from the repository root.

```sh
sh toolchain/cases-test.sh target/toolchain/makoto-seed
sh toolchain/derive-test.sh target/toolchain/makoto-derive
```

The fixture preserves the exact Ukehi statement and certificate for
`expr::type_expression#s1044.postcondition.1` from the compiler release
with Ofuda pin `3304fe149f59de37abbad6d9ad4de8fb78b378c3eb5de9dc956022b1f89af31f`.
Both files omit the final line feed. The first check binds the statement
to its goal identity, regenerates the complete 20-row, 34-column grounded
matrix and checks the seven remaining constant matrices. It mutates every
one of the 27 weights separately. Additional controls include eight false
goals, each false on a different leaf, and a guard that cannot justify an
unconditional conclusion. The second check builds a synthetic package
with three short-circuit operations, pins its Ofuda and exercises the
whole CLI with valid and invalid inputs.

## Scope

`makoto-derive replay-cases OFUDA PIN ARTIFACT EVIDENCE_DIR PACKAGE`
performs the checks of `replay-grounded` and enables
`makoto-boolean-cases/1`. Every statement must be regenerated from the
authenticated package and independently established. The extra rule
handles unprepared `makoto-linear/4` cases envelopes whose ordered
components are either grounded or congruence first, then congruence,
then six bounds components.

For each of three levels the rule finds an unconditional disjunction
equating the same outer Boolean to opposite literals. The right
alternative precedes the left at every level. Each leaf starts from
the original statement. A chosen alternative and earlier positive
hypotheses may simplify later formulas. A guarded equality becomes
available only when its guard has been established. Substitution retains
the original meanings of comparison operators and evaluates only
supported closed operations.

The first leaf may use a [grounded graph](../grounded-data/README.md).
The graph determines exactly how many serialized branches this leaf
consumes. Every other leaf must reduce to a true conclusion or an
explicitly false premise. A congruence component can also close a
disjunctive antecedent by proving the claim under the left disjunct
and again under its negation together with the right disjunct.
The unchanged arithmetic kernel checks the full reconstructed matrix
for each grounded branch and the signed row `[-1]` for every other leaf.

An unsupported shape, incomplete specialization or exhausted budget
earns no additional replay count. A malformed envelope, mismatched
matrix or invalid weight on a recognized proof fails the check. Decoded
envelopes are counted separately. These checks do not establish the
correctness of generated native code.
