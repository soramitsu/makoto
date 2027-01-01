# Learn a recursive tree fold

[`tree::score`](src/tree.mkt) adds the byte readings in a binary tree and
saturates at 255. A missing child contributes zero. The learner fits a rule
for combining a node's value with its children's results. At prediction time
it applies the same rule at every level. The number of model parameters is
independent of tree depth.

The [32 training trees](trees.json) have one to three levels. They include
leaves, missing siblings, both orientations of one-sided branches, and
sums above 255. For example, a root of 19 with a left subtree of weight 15
and a right leaf of weight 50 yields 84. A root of 1 with a child of 255
yields 255.

## Learn and inspect the result

Run from the repository root with Clang available.
Use `kamotsu` and `makotoc` from the same [Makoto 0.2 installation](../../README.md#build-from-source).
For a [local build](../../docs/learn.md#try-an-example), put its `bin` directory first on `PATH`.

```sh
tools=$(command -v kamotsu) && tools=${tools%/*}
out="$(mktemp -d)"
"$tools/kamotsu" --package examples/learn-fold learn \
  --item tree::score --as tree::preview --architecture fold \
  --inputs examples/learn-fold/trees.json --max-error 0 \
  --selection native --out "$out/fold"
cat "$out/fold/src/tree.mkt" "$out/fold/learn.json"
"$tools/kamotsu" --package "$out/fold" test --native
```

The 32 inputs contain 108 nodes. The fitter runs the teacher on each
subtree, then learns a shared rule from the node's reading, its left and
right child scores, and two presence bits. The affine rule has weights
`[1, 1, 1, 0, 0]` and saturates to the byte range. The fitter can recover
the weights from sums strictly inside the range, where clipping has not
hidden the true total. It checks the composed predictions on every subtree,
including saturated cases. The preview uses its own child predictions.

The [sealed contract](src/tree.spec.mkt) requires the score to be at least
the root reading and to be exact on leaves. It permits more than one
result for other trees. The examples include two unseen six-level inputs
with sums of 100 and 315, the latter saturating at 255. The native benchmark
independently checks the full sum on deeper trees.

The private recursive helper starts with `u64::MAX` and decrements that
counter on each child call. The compiler checks termination and the
arithmetic at each call. Training depth imposes no inference cutoff.
The [native compiler](../../toolchain/cgen/cg_fold.mkt) translates
the self-calls of both the teacher and the learned rule into jumps.
Before descending to a child it saves the resume point and the values
still needed when that child returns. The input remains borrowed. The
first 32 frames fit in local storage. Deeper trees allocate pages of 256
frames, released as the traversal returns. This uses constant call stack
space and additional memory proportional to the current depth.

This optimization applies to the checked and release C backends. It
covers direct folds over borrowed records with scalar locals, a `u64`
counter and no loops or calls to other functions. Training still has
JSON nesting and subtree observation limits.

## Benchmark the interpreter

The Rust test `benchmark_tree_inference` timed both functions on the fitted
package from the commands above. Its assertions about them are now a case
of the interpreter check, which takes no times.
If `target/toolchain/makoto-seed` is missing,
[bootstrap the seed](../../toolchain/README.md#start-without-rust) first.

```sh
sh toolchain/check-tools.sh target/toolchain/makoto-seed interp
```

The [interpreter](../../toolchain/interp/int_exec.mkt) borrows each
subtree and saves the pending values and return position in heap frames.
For [eligible direct folds](../../toolchain/interp/int_body.mkt), it skips
the default call-depth check on recursive calls. An explicit depth limit
still counts child calls. The step budget, decreasing measures and contract
checks still apply.

An [interpreter case](../../toolchain/interp/cases/folds.txt) checks the
deepest leaf on chains of 64, 2,048 and 262,144 levels, each in two equal
runs. The earlier Rust benchmark also timed five runs on a worker with a
128 KiB stack.
The teacher and learned helper have different internal postconditions.
The [interpreter heap](../../toolchain/interp/int_heap.mkt) releases nested
values iteratively, so dropping a deep tree also uses constant call stack
space.

## Benchmark unseen shapes

The tree benchmarks use the current Makoto toolchain, Clang, a POSIX
shell and `jq`. Run the launcher from a checkout with those tools on
your path or pass the compiler paths explicitly.

```sh
sh examples/learn-fold/benchmark.sh \
  --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" \
  --report "$out/fold-timings.json"
```

The [benchmark](benchmark.sh) refits the preview in a temporary package.
The tree examples share a [Makoto validator](bench/src/validation.mkt)
that checks the training data digest, model shape and proof assumptions.
The launcher compiles the verified release C with a [private driver](bench.c)
in the same translation unit. The driver owns the tree arena and passes
shared borrows to the two Makoto functions.

Before timing, a worker with a 64 KiB stack checks both functions on a
262,144-level tree with a single nonzero reading at its deepest node.
The report records the probe under `small_stack`.

The first four workloads contain 64 trees each. Balanced trees have 5
and 11 levels. Chains alternating left and right have 64 and 2,048 levels.
The final workload uses four chains with 262,144 levels each. The last
node always contributes. Some trees have only that node set, so missing
the deepest node changes the result. Half the totals exceed 255.
The [Makoto oracle](bench/src/main.mkt) computes the expected bytes
directly from the flat input buffers.
Every warm-up and measured batch must match them on both implementations.

The default run records 40 pairs with balanced execution order. The timer
excludes learning, proof replay, tree construction and result comparisons.
The report includes the fit, batch timings, median nanoseconds per tree
and the median of the paired teacher-to-preview ratios. A ratio below one
means the original function was faster on that workload.
