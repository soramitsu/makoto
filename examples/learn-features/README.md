# Learn from node and edge features

[`features::signal`](src/features.mkt) predicts one byte at a chosen vertex.
Each node has two readings, `base` and `extra`. Each directed edge has two
attributes, `gain` and `loss`. The teacher sends messages for two synchronous
rounds. In the following equations `clip` limits a value to 0–255.

```text
initial(u) = clip(base(u) + 2 × extra(u))
message(u → v) = clip(state(u) + 2 × gain(u → v) − loss(u → v))
next(v) = clip(sum(message(u → v) for every incoming edge))
```

Each step reads the preceding round's states. Parallel edges can have
different attributes and each contributes its own clipped message. A
self-loop reads the previous state of the same vertex. Every isolated
vertex receives a sum of zero in this example.

The [eight-hop relay](../learn-deep-features/README.md) uses the same
feature layout and learns to propagate messages through eight rounds.

## Supply feature matrices

The [32 training graphs](graphs.json) store one row per vertex in `nodes`
and one row per directed edge in `edge_features`. For example, this unseen
graph is a chain from vertex 0 to vertex 2.

```json
{
  "nodes": [[12,4],[1,3],[0,0]],
  "edges": [[0,1],[1,2]],
  "edge_features": [[5,3],[7,9]],
  "root": 2
}
```

Vertex 0 starts at 20. Its first message is `20 + 10 − 3 = 27`. In the
second round vertex 1 sends `27 + 14 − 9 = 32` to the root. Changing just
the first edge's loss to 40 clips the first message to zero. The answer
then becomes 5. Both cases appear in the [specification](src/features.spec.mkt).

Kamotsu passes one shared byte slice per node channel, then two shared
`u32` slices for sources and destinations, one shared byte slice per edge
channel, and a `u32` root. The example above becomes
`signal([12,1,0], [4,3,0], [0,1], [1,2], [5,7], [3,9], 2)`.
Feature graphs support up to eight channels on nodes and eight on edges.
Omit the `edge_features` key and edge feature parameters when all attributes
belong to the nodes. See [learn-graph](../learn-graph/README.md) for the
single-channel form without edge attributes.

## Fit and inspect a model

Run from the repository root with Clang available.
Use `kamotsu` and `makotoc` from the same [Makoto 0.2 installation](../../README.md#build-from-source).
For a [local build](../../docs/learn.md#try-an-example), put its `bin` directory first on `PATH`.

```sh
tools=$(command -v kamotsu) && tools=${tools%/*}
out="$(mktemp -d)"
"$tools/kamotsu" --package examples/learn-features learn \
  --item features::signal --as features::preview \
  --architecture gnn --hops 2 --max-error 0 --selection native \
  --inputs examples/learn-features/graphs.json --out "$out/fit"
cat "$out/fit/src/features.mkt" "$out/fit/learn.json"
"$tools/kamotsu" --package "$out/fit" test --native
```

To generate a repeatable training set, replace
`--inputs examples/learn-features/graphs.json` with `--samples 128`.
Use a fresh output directory for each fit.

The learner sees only the root answer per graph. In the report,
`model.node_weights` should be `[1,2]` and `model.edge_weights` should be
`[2,-1]`. Each of the two layers uses a unit weight for the incoming
messages and zero for the prior state and bias. The first two training
graphs have the same immediate neighborhood at the root, but return 23
and 62. Those outputs require a second hop.

The contract requires zero on empty edge sets, oversized graphs, invalid
roots and inconsistent slice lengths. These guarantees leave other answers
open. The generated preview delegates malformed or oversized inputs to the
teacher. The benchmark separately checks the full prediction on unseen
graphs.

## Benchmark unseen workloads

The [Makoto workload](../learn-graph/bench/src/main.mkt) generates the input graphs and
reference outputs. The launcher requires a POSIX shell, Clang and `jq`.

```sh
examples/learn-features/benchmark.sh \
  --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" \
  --report "$out/features.json"
```

The [benchmark](benchmark.sh) checks that one hop fails the zero-error
budget, then fits two hops and recomputes selection from the raw native
timings. It checks all eight native examples, including the five stated
preview predictions, and 12 malformed or oversized inputs. For each of eight
workloads, a Makoto implementation predicts 32 new graphs with different
values, degrees and clipping behavior. Every warm-up and measured batch
of both implementations must match all 32 results. The [C driver](bench.c)
runs the checked release code, with compilation and result comparisons
outside the timed interval.

The teacher searches for incoming edges separately for each sender. The
preview shares this work across senders, which helps on high-degree roots.
The standard version uses a 64-entry workspace on small graphs. Above
64 vertices it checks for incoming edges at the root before clearing
the 4,096-entry workspace. On tiny graphs, workspace setup can cost more
than the repeated scans it saves. Native selection also tests a version
that gathers the required messages directly on inputs with at most 16
edges. See `optimization_comparison` for the selected implementation.
The workload list includes graphs with 16 and 17 edges to check both sides
of that boundary.

The `small_graph_profile` section repeats the fit on 64 eight-node graphs
with 12 edges and a single edge entering the root. It compares the same
two implementations on that distribution and checks the winner against
32 unseen graphs. `speedup_over_standard` compares the implementations
on the selection batch. The independent workload compares the selected
one against the teacher. These ratios can differ.
