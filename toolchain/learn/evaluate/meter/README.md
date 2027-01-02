# Execution limits for saved calls

The [evaluator](../README.md) runs the selected function with up to
10,000,000 execution steps and 2,000 active calls per input row. A
comparison gives the original and the learned function separate budgets.
If either one fails, the launcher discards the whole report.

Each contract clause also has its own budget of 2,000,000 specification
steps and 1,000 active specification calls. Reaching either limit
exactly is allowed.

## How the counters work

The [launcher](../evaluate.sh) first checks both the locked source and
the generated call with the same reader. It then gives the exact call
bytes to a private checked compiler. Only the instrumented program
executes the supplied rows.

The [linker](../link.mkt) reserves `learn_saved_call` and inserts one
binding for the selected result. The [emitter](meter.mkt) resets the
counters at that binding. The selected function occupies the first
frame. Its body starts the execution counter after the entry
preconditions. Each nested call consumes one step and pushes a frame
after its arguments finish. Returning releases that frame. Row parsing,
result formatting and the bridge itself consume no execution steps.

The [compiler changes](compiler.patch) insert charges in the emitted
control flow. Untaken branches cost no body steps. A loop charges its
last guard on normal exit. The compiler's own magnitude arithmetic
implements wide integer operations, so its internal loops and calls
do not count toward the source program's budget. Checked arithmetic
stays enabled.

Each reached precondition, postcondition, assertion or invariant starts
a fresh specification counter. The meter counts expression nodes,
including implicit integer conversions, and each binding visited by a
bounded quantifier. A nested specification function shares its caller's
budget across its own preconditions and body. The private build preserves
logical recursion even for a prefix calculation the checked compiler
would turn into a loop. It checks the original decreasing measure.

For `exists`, one witness settles the result. For `forall`, one
counterexample suffices. The runner stops every enclosing loop belonging
to that quantifier once it knows the answer. It releases temporary
integer storage after each iteration. A typed binder without a range
produces an unknown result, even for a guard the native compiler can
enumerate.

The [decision logic](decide.mkt) lets another operand settle a
partially known expression. If `p` is unknown, `p && false` is false,
and both `p || true` and `p ==> true` are true. While trying the right
operand under an unknown guard, an out-of-domain operation such as
division by zero gives another unknown. In a ranged quantifier, a later
binding can supply a witness or counterexample. Its domain checks still
apply even if an earlier binding was unknown.

The runner restores the call depth, decreasing measures and temporary
integer storage when it resumes a check. Steps already spent stay spent.
After the step budget runs out the clause remains unknown. A false
entry precondition takes priority over an unknown one. Otherwise the
first unknown entry clause stops the call before the function body.

The [build](build.sh) checks the source hash in `seed.qualification`,
applies the [named constant changes](../../../maintainer/learner-examples/constants.patch)
in a temporary directory and checks the resulting input hash. It then
applies the meter changes, links the emitter, selects `compile_checked`
and verifies the final input hash before compiling. Changes to any of
these inputs require a review of the corresponding diff and a fresh
run of the checks. The installed compiler and seed remain unchanged.
The launcher checks for the current meter version in the generated
program before compiling it. Rebuild older `EVALUATE_PARTS` directories.

## Coverage

Run from the repository root after [bootstrapping](../../../README.md#start-without-rust).
The [evaluator checks](../README.md#checks) show how to reuse the build.

```sh
sh toolchain/learn/evaluate/meter/check.sh target/toolchain
sh toolchain/learn/evaluate/failure-check.sh target/toolchain
```

The [meter check](check.sh) compiles fixed, finite cases with the
unmodified checked compiler and compares their result bytes with the
metered runs. Test builds define `MAKOTO_TEST_STEPS` for the execution
count or `MAKOTO_TEST_SPECS` for the step count and peak call depth
of each check. The [fixtures](cases/src/counts.mkt) give independent
counts for these boundaries.

* `range(n)` costs `8 + 8*n` steps. At 1,249,999 iterations it reaches
  exactly 10,000,000. Another iteration exceeds the budget.
* For the binary call tree, `T(0) = 1` and `T(n) = 2*T(n-1) + 4`.
  Seven subtrees in `fanout` give two consecutive rows at the exact
  limit. Executing one extra assertion on the next row must fail, even
  when the other side of the comparison has already finished.
* `descend(1999)` occupies 2,000 frames. The
  [companion](cases/src/counts.spec.mkt) supplies the same measure for
  `down`. In `sibling(1998)` the outer function stays active and the two
  calls to `descend` run in succession. Adding one to each input must
  exceed the depth limit.

The [specification fixtures](specifications/src/limits.spec.mkt)
exercise the separate limits.

* In `exact(n)`, the quantifier, two endpoints and conversion of `n`
  cost four steps. Each binding adds one iteration, one equality and two
  reads of the bound variable. The total is `4 + 4*n`, exactly 2,000,000
  at `n = 499999`. Parentheses do not change it. The second clause of
  `one_more` adds a negation. At that input it must fail with an unknown
  entry precondition. In `two`, three consecutive checks reach the
  limit independently.
* `pair` has two binders with a dependent upper bound. Its cost is
  `4 + 3*n + 2*n*(n-1)`. The equivalent nested spelling adds one
  quantifier node per outer binding. In `outer` the first pair already
  provides a witness for any positive input.
* `ladder(n)` calls `ready` at depth `n+1` and costs `8 + 8*n` steps.
  The extra wrapper in `through` takes another frame and two steps.
  The [implementation](specifications/src/limits.mkt) also calls
  `ready` inside an assertion and a loop invariant.

The tests also cover dynamic range bounds, a decreasing loop with a
break, Boolean match arms, implicit returns, projections, arrays,
records and wide integers. The [refusal cases](refusals.mkt) exercise
missing measures, calls inside range bounds and recursive arguments,
mutual recursion and a measure that fails to decrease at run time.
They also check that the linker refuses a function that reaches
`f64_to_bits`, a call the meter would not count.
The [failure reader](../failure.mkt)
validates row indices, coordinate types and check identifiers before
printing a diagnostic.

The [decision fixtures](decisions/src/logic.spec.mkt) check the order
of failures and the cost of reaching a decision. In `again` the first
call reaches the depth limit. The second call starts at depth zero and
uses the remainder of the same step budget. In `eager(0)` the ordinary
checked runner enumerates the guard in `unresolved` and fails the
precondition of `positive`. The metered runner follows the
[interpreter](../../../interp/int_eval.mkt).
It charges both sides of the equality, keeps the first unknown and
settles the disjunction with `n == 0`. The test checks the ordinary
failure and the metered result independently.

These tests establish counts for the exercised paths. The emitter does
not reconstruct every Core statement or site. In particular, complex
pattern bindings, ownership operations, proof blocks and the mapping of
nested faults to Core sites are incomplete. Native stack and memory limits
can stop a call earlier.

The evaluator withholds the report if a check remains unknown, even
outside the entry preconditions. A later failed assertion or
postcondition can still supply a more specific diagnostic. The package
[evaluator](../../evaluate_command/leval_execute.mkt) checks undecided entry
preconditions separately and can return a value when a different check
remains unknown. The evaluator supplies no proof or release evidence.

The [contract comparison](contract-check.sh) runs as part of the meter
check. Its [test program](observe.mkt) reads the same fixture through
the package front end and calls the interpreter after Core validation.
This lets the test inspect failures in deliberately unproved examples.
The [installed command check](../../evaluate_command/linked-check.sh)
separately requires `K0208` for the [nested calls](nested/src/calls.mkt)
even on an input that would return a value.

Of 43 cases, both paths returned the expected values in five and refused
32. They gave identical diagnostics in 21 refusals. The other 11 cover
differences in site information. For example, dividing by zero in
`calls::indirect` identifies `calls::divide#s0.div_zero.1` in Core and
the failing input row in the meter. In six cases the interpreter returned
a value while the meter withheld the report because a check outside the
entry preconditions remained undecided. The tests check each status and
both output streams independently, including failures after a valid row.

## Measure early exit

The [recorded comparison](../../../../docs/rust-retirement.md#remaining-inventory)
uses a finite input with an immediate witness for `limits::outer`.
On macOS, run the following from the repository root. Compare the
median `instructions retired` for each runner. The timed region excludes
compilation. Each run must return the eight original inputs unchanged.

```sh
(
    set -eu
    t=target/toolchain
    src=toolchain/learn/evaluate
    d=$(mktemp -d)
    trap 'rm -rf "$d"' EXIT
    sh "$src/build.sh" "$t/makoto-seed" "$d/parts"
    pkg="$src/meter/specifications"
    "$t/makoto-package" lock "$pkg" > "$d/lock"
    "$t/makoto-package" locked "$pkg" "$d/lock" > "$d/source"
    "$d/parts/link" limits::outer "$d/parts/runner.mkt" < "$d/source" > "$d/link"
    sed 1,2d "$d/link" > "$d/program"
    "$t/makoto-checked" < "$d/program" > "$d/ordinary.c"
    "$d/parts/meter" < "$d/program" > "$d/measured.c"
    for name in ordinary measured; do
        cc -std=c11 -O1 -fwrapv -fno-strict-aliasing "$d/$name.c" -o "$d/$name"
    done
    seq 4096 4103 > "$d/rows"
    for round in 1 2 3; do
        for name in ordinary measured; do
            echo "$round $name"
            /usr/bin/time -lp "$d/$name" < "$d/rows" > "$d/result"
            cmp "$d/rows" "$d/result"
        done
    done
)
```
