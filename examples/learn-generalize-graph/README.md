# Learn a periodic graph stop and test unseen totals

A single vertex with reading 39 and a self-loop produces **335 copies of
39** when the step budget is 768. With reading 17 the output is empty.
Neither total appears in training. The difference comes from a periodic
test before the first byte is emitted.

The [teacher](src/flow.mkt) sums incoming readings at each vertex, clips
the sums to 255 and clips their pooled sum again. Call this byte `C`.
If `C % 7 == 3`, decoding stops immediately. Otherwise the output is
`min(steps, 2 * C + 257)` copies of `C`. A valid graph with no edges
can emit up to 257 zero bytes. A malformed graph or failed reservation
gives an empty vector.

## Fit and replay

Run from the repository root with Clang available.
Use `kamotsu` and `makotoc` from the same [Makoto 0.2 installation](../../README.md#build-from-source).
For a [local build](../../docs/learn.md#try-an-example), put its `bin` directory first on `PATH`.

```sh
tools=$(command -v kamotsu) && tools=${tools%/*}
pkg=examples/learn-generalize-graph
out="$(mktemp -d)"
"$tools/kamotsu" --package "$pkg" learn \
    --item flow::incoming --as flow::amounts --architecture gnn \
    --hops 1 --hidden-width 1 --inputs "$pkg/inputs.json" \
    --output-length generalize --max-error 0 --selection native \
    --prove-equivalent all --out "$out/fitted"
"$tools/kamotsu" --package "$out/fitted" learn --check-equivalence
"$tools/kamotsu" --package "$out/fitted" test --native
cat "$out/fitted/learn.json"
```

The [24 training inputs](inputs.json) yield 21 distinct positive even
totals, 5,275 output bytes and eight empty results. Each emitted byte
records a decision to continue. A result shorter than the budget also
records a decision to stop. Exhausting the budget leaves that next
decision unknown.

The `generalize` setting requires a symbolic stopping rule and disallows
the terminal-state table fallback. In `model.function.tree`, the first
test checks the current byte modulo seven. The second compares the full
zero-based `usize` position with twice the context plus 257. The decoder
copies its previous output. A symbolic fit alone gives no correctness
guarantee for unseen inputs.

## Distinguish proof from held-out checks

The [contract](src/flow.spec.mkt) bounds the output length by `steps`.
The separate `core-identity-v1` proof checks identical executable Core on
all well-typed inputs with matching allocation outcomes.

For a finite proof, replace `--prove-equivalent all` with
`--prove-equivalent "$pkg/domain.json"` and choose a fresh output
directory. The [domain](domain.json) has 88 graphs of one or two
vertices with at most one edge. Their totals are 0, 1, 3, 39 and 251,
all absent from training. Applying budgets of 0, 2, 259 and 768 yields
352 cases and 46,632 output bytes. This interpreter proof covers only
these cases with successful allocation.

## Native benchmarks

Use jq and the Makoto tools built from this checkout. The POSIX launcher
links the fitted library into a temporary benchmark executable.

```sh
"$pkg/benchmark.sh" --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/graph.json"
"$pkg/benchmark.sh" --all-inputs --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/graph-all.json"
```

After proof replay the [Makoto driver](../learn-function-table/bench/src/main.mkt)
checks the learned rule and compares both native functions with a separate
oracle. The oracle sums the senders with saturation at 255.
It checks all 65,536 pairs of senders, 768 cases around stopping
boundaries and eight malformed or oversized inputs. These checks reach
all 256 totals, including 235 absent from training and **230 absent
from both training and the finite proof domain**.

The eight timed workloads cover 128 graphs whose totals never occur in
training. Reports include 16 randomized timing pairs per workload.
Ratios above one favor the fitted function. Inspect `fit.attempts` for
candidate timings and proof rejections. Computing the output length up
front can reduce allocation costs but changes the reservation schedule.

The [tree example](../learn-generalize-tree/README.md) learns an
independent coefficient for each of two context channels.
