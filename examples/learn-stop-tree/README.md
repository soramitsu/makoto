# Learn when two tree totals meet

The [teacher](src/tree.mkt) adds supply and demand across the tree and
clips each total to 255. While supply exceeds demand, it emits the pair,
decreases supply by one and increases demand by one. A caller can also
limit the number of steps.

For example, a root with readings `[3, 2]` and a child with `[4, 0]`
starts at `[7, 2]`. A budget of 9 produces `[[7, 2], [6, 3], [5, 4]]`.
The next pair would be `[4, 5]`, which fails the condition for emission.
With a budget of 1 the result is `[[7, 2]]`. If supply and demand start
equal, the result is empty. The returned `Vec<[u8; 2]>` contains at most
128 pairs. Allocation failure yields an empty vector.

## Train and replay

Run from the repository root with the Makoto 0.2 toolchain, Clang and `jq`.

Use `kamotsu` and `makotoc` from the same [installation](../../README.md#build-from-source).
For a [local build](../../docs/learn.md#try-an-example), put its `bin` directory
first on `PATH`.

```sh
tools=$(command -v kamotsu) && tools=${tools%/*}
pkg=examples/learn-stop-tree
out="$(mktemp -d)"
"$tools/kamotsu" --package "$pkg" learn \
    --item tree::labels --as tree::both --architecture fold \
    --hidden-width 2 --inputs "$pkg/inputs.json" \
    --output-length stop --max-error 0 --selection native \
    --prove-equivalent all --out "$out/fitted"
"$tools/kamotsu" --package "$out/fitted" learn --check-equivalence
"$tools/kamotsu" --package "$out/fitted" test --native
cat "$out/fitted/learn.json"
```

The [20 training cases](inputs.json) supply a tree and a step limit.
The learner observes 179 output pairs across these examples, including
six empty results. The cases cover both even and odd gaps, early stops,
saturated totals and budgets that run out before the totals meet.

Inspect `model.stop` in the report. It selects channel 0 for the left
operand and channel 1 for the right operand, with the comparison `<=`
before emission. Both updates in `model.decoder.transition` read the
preceding pair and apply biases of −1 and +1. The learner receives no
per-node labels or annotations about when to stop.

## What the proof covers

The [contract](src/tree.spec.mkt) bounds the result by `steps`.
The all-input proof additionally compares the learned function with
the teacher. The teacher performs its first step under a separate
guard before entering the loop. This transformation is called loop
peeling. The generated code uses a single loop. The `core-loop-v1`
checker validates the guard and the duplicated step, including early
returns and allocation, before comparing the remaining operations.
It covers all well-typed trees and step counts with matching allocation
outcomes. The report records `teacher_peels` equal to 1.

For a finite proof, replace `--prove-equivalent all` with
`--prove-equivalent "$pkg/domain.json"` and choose a fresh output
directory. This lets native selection consider a candidate that computes
the number of emitted pairs from the initial gap. The
[domain](domain.json) covers all 528 ordered binary trees with one or two
nodes and both readings independently chosen from `[0, 3, 4, 130]`.
Each tree is checked at budgets 0, 1 and 257. All 1,584 combinations are
absent from training. The interpreter compares lengths, order and
contents of 10,517 pairs under successful allocation. This proof only
covers the enumerated inputs.

## Native benchmarks

```sh
sh "$pkg/benchmark.sh" --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/tree.json"
sh "$pkg/benchmark.sh" --all-inputs --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/tree-all.json"
```

The [driver](benchmark.sh) checks all 65,536 possible leaves at a budget
of 257. It computes the expected length independently by rounding half
the positive supply gap upward and applying the step limit. The eight
timed workloads include 172 trees, with step budgets up to 131,073.
Both implementations also run on a 64 KiB worker stack, including a
zigzag chain of depth 262,144.

The [Makoto validator](../learn-fold/bench/src/validation.mkt) checks
the stopping rule and proof scope. The launcher also verifies native
selection and replays the proof. Each report preserves 16 randomized
timing pairs per workload, including allocation, length checks, copying
and freeing the vector. Ratios above one favor the fitted code. See the
[graph example](../learn-stop-graph/README.md) for a constant threshold
and an unrolled loop.
