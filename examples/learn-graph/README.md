# A two-hop graph neural network

[`paths::signal`](src/paths.mkt) scores a selected vertex in a directed
multigraph. Each vertex starts with a byte reading. In the first round it
adds all incoming readings to its own, subtracts 32, then clamps the result
to 0–255. In the second round it sums incoming first-round values and clamps
again. Every occurrence of a parallel edge contributes. A self-loop uses the
vertex's value from the previous round.

The first two [training graphs](graphs.json) illustrate why the model needs
two hops. Both have readings `[75,12,0,5]`, root 2, and a single edge from
vertex 1 to the root. In the first graph vertex 0 sends 75 to vertex 1,
which emits `75 + 12 - 32 = 55`. In the second graph vertex 3 sends 5
instead. Vertex 1 now emits zero. A one-hop model sees the same neighborhood
at the root in both cases.

## Train and inspect the generated function

Run from the repository root with Clang available.
Use `kamotsu` and `makotoc` from the same [Makoto 0.2 installation](../../README.md#build-from-source).
For a [local build](../../docs/learn.md#try-an-example), put its `bin` directory first on `PATH`.

```sh
tools=$(command -v kamotsu) && tools=${tools%/*}
out="$(mktemp -d)"
"$tools/kamotsu" --package examples/learn-graph learn \
  --item paths::signal --as paths::preview \
  --architecture gnn --hops 2 --max-error 0 --selection native \
  --inputs examples/learn-graph/graphs.json --out "$out/fit"
cat "$out/fit/learn.json" "$out/fit/src/paths.mkt"
"$tools/kamotsu" --package "$out/fit" test --native
```

The learner only observes the teacher's answer for the selected root.
For each layer it searches integer weights and a bias shared by all vertices.
Every vertex applies the same update to its own state and its neighbors'
states from the preceding round.

```text
incoming(v) = sum(state(u) for each edge u → v)
next(v) = clamp(own × state(v) + incoming_weight × incoming(v) + bias, 0, 255)
```

An affine output layer combines the original root value with its value
after each round. Inspect `model.layers` and `model.readout` in the
[report](../../docs/learn.md). For this data, the fitted layer weights
`(own, incoming, bias)` are `(1, 1, -32)` and `(0, 1, 0)`, and the output
layer takes the last state. Use `--hops 1` with a fresh output path to
exercise the rejection case. The [eight-hop walk counter](../learn-deep-graph/README.md)
exercises the maximum supported depth.

The generated body computes earlier messages with a single pass over the
edge list per round. In the last round it only gathers messages sent to
the root. The standard version uses a 64-entry workspace for small graphs and a 4,096-entry
workspace for larger inputs. For this readout an isolated root always
returns zero. On larger graphs the generated function checks for an
incoming edge before clearing the workspace. Invalid endpoints, inconsistent slice lengths,
and graphs with more than 4,096 nodes or edges go to the original teacher.
Malformed training graphs are rejected.

The [specification](src/paths.spec.mkt) enforces zero for edgeless graphs,
invalid roots, mismatched lengths and oversized inputs. Exact agreement on
the supplied examples is a measured result. These postconditions do not
specify the full scoring rule.

## Benchmark unseen graphs

The [Makoto workload](bench/src/main.mkt) generates the input graphs and
reference outputs. The [launcher](bench/run.sh) requires a POSIX shell,
Clang and `jq`. It builds a temporary executable from the fitted package
and [times the batch calls](bench/timer.c). Makoto checks the selection
and computes the paired timing summaries.

```sh
examples/learn-graph/benchmark.sh \
  --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" \
  --report "$out/graph-results.json"
```

The [benchmark](benchmark.sh) checks that a single hop is insufficient,
trains the two-hop model, and runs the native examples. It then builds a
[batch harness](bench.c) with the release compiler. It checks seven
invalid or oversized inputs and 224 additional graphs against an independent
Makoto calculation, including both workspace sizes and 4,096-edge graphs.
Each timed batch reuses 32 distinct graphs. The report includes the raw
paired times, medians and paired speedups.

For this two-hop model the native selector also tries gathering just
the root's two-hop neighborhood on graphs with at most 16 edges. The
`optimization_comparison` field records the timing of both implementations
and the selected one.

The driver then repeats selection with `--architecture auto`, `--hops 2`
and `--max-error 28`. Any one-hop model has to give the same answer on the
first two graphs. Their correct answers differ by 55, so at least one
error must be 28 or more. At this budget the driver checks that both a
one-hop approximation and an exact two-hop network pass verification.
It recomputes the winner from the raw native batches. See
`architecture_comparison` in the report for both timings and errors.
The unseen workload measurements above always use the zero-error fit.

The teacher scans all edges for each incoming neighbor of the root. The
learned code shares those scans, which can pay off on high-degree roots.
On a large graph with no incoming edges to the root, both versions can
finish after one scan. On small graphs the cost of the workspace can
outweigh the savings. Compare with the [four-hop relay](../learn-relay/README.md)
to see how an extra pair of rounds changes the generated code.
