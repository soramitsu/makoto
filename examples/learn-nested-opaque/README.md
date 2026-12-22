# Compare nested loops with an opaque visitor

Both functions walk two columns per row. Each call to `walk::visit`
receives the row, column and current state. Its Boolean result controls
a branch and its mutable loan can replace the state. The optimized
function reverses the branch, changes the outer guard and removes a
redundant write in the inner loop.

Run these commands from the repository root with Kamotsu on your path.

```sh
out=$(mktemp -d)
kamotsu --package examples/learn-nested-opaque learn --compare \
    --item walk::original --as walk::optimized --prove-equivalent all \
    --equivalence full-state --out "$out/state"
kamotsu --package "$out/state" learn --check-equivalence --equivalence full-state
kamotsu --package examples/learn-nested-opaque learn --compare \
    --item walk::original --as walk::optimized --prove-refinement pareto \
    --metric steps --metric writes --out "$out/pareto"
kamotsu --package "$out/pareto" learn --check-refinement \
    --prove-refinement pareto --metric steps --metric writes
```

The first proof checks the return value and final mutable byte on all
inputs. At each matched visit the comparison allows any shared reply and
any shared writeback, even if they change between iterations. The normal
package checks still verify the concrete visitor.

The second proof also checks that neither Core steps nor writes increase.
One row with an initial state of zero gives a strict saving regardless of
the visitor's answers. With zero rows both versions skip the inner loop.
Inspect `$out/pareto/learn.json` for the witness and `max_loop_depth`.
The metrics describe Core execution and make no wall-clock guarantee.

With the pinned Lean 4.30.0 installed, use the same package to check
termination and full-state equivalence in Lean. Each command regenerates
the two loop proofs and replays them with `leanchecker`.

```sh
out=$(mktemp -d)
kamotsu --package examples/learn-nested-opaque learn --compare \
    --item walk::original --as walk::optimized --prove-equivalent all \
    --equivalence lean-full-state --out "$out/lean"
kamotsu --package "$out/lean" learn --check-equivalence --equivalence lean-full-state
```

See the [proof boundary and limits](../../docs/learn.md#check-a-full-state-comparison-in-lean).
