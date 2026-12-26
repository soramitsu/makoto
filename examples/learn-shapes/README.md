# Learning from sequences and graphs

This package contains three pairs of public functions. Each `preview` starts
by calling the teacher. Kamotsu learns an integer implementation from the
teacher's outputs, checks it against the sealed specification, and writes
a new package. See the [learning guide](../../docs/learn.md) for limits and
the selection protocol.

The [order-sensitive fold benchmark](../../docs/learn-ordered-trees.md#sequences)
uses [temporary teachers](ordered.py) to learn adjacent comparisons and
run lengths, then tests the generated loops on longer sequences.

| Teacher | Training data | What to look for in the generated code |
| --- | --- | --- |
| [`samples::energy`](src/samples.mkt) | [Variable-length slices](sequences.json), including empty and repeated values | One sum over the readings, followed by `3 × sum + 2 × length` |
| [`network::influence`](src/network.mkt) | [Directed graphs](graphs.json), including cycles, self-loops and repeated edges | Twice the value at the root, plus its outgoing degree and the sum of incoming neighbors |
| [`channels::brightest`](src/channels.mkt) | Three independent bytes | Two learned ReLU layers implementing successive pairwise maxima |

The sequence and graph postconditions specify bounds and boundary cases.
A zero error on the supplied rows does not establish equality everywhere.
The [channel contract](src/channels.spec.mkt) requires the result to be
one of the channels and at least as large as every channel, which uniquely
specifies the maximum.

## Fit all three functions

Start in the repository root with [the native tools](../../README.md#build-from-source)
and Clang installed.

```sh
export CARGO_TARGET_DIR="$PWD/target/learn-demo"
cargo build --locked --release -p kamotsu -p makotoc
k="$CARGO_TARGET_DIR/release/kamotsu"
out="$(mktemp -d)"

"$k" --package examples/learn-shapes learn \
  --item samples::energy --as samples::preview --max-error 0 \
  --inputs examples/learn-shapes/sequences.json --architecture affine \
  --out "$out/samples"

"$k" --package "$out/samples" learn \
  --item network::influence --as network::preview --max-error 0 \
  --inputs examples/learn-shapes/graphs.json --architecture affine \
  --out "$out/network"

"$k" --package "$out/network" learn \
  --item channels::brightest --as channels::preview --max-error 0 \
  --samples 1024 --architecture auto --selection native --out "$out/all"

"$k" --package "$out/all" test --native
cat "$out/all/src/channels.mkt" "$out/all/learn.json"
```

Use `--samples 128` in place of either file to generate variable-size
training arguments. To search only networks with two to four hidden layers,
pass `--architecture deep`. The report lists each layer's weights and bias.
Generated inference uses ordinary Makoto arithmetic and branches.

## Read a graph input

```json
{"nodes":[10,20],"edges":[[0,1],[1,0]],"root":0}
```

Node 0 has value 10 and one outgoing edge. The returning edge carries
20 from node 1. The score is `2 × 10 + 1 + 20 = 41`. The learner calls
`influence` with arguments `[10,20]`, `[0,1]`, `[1,0]` and `0`.
Indices retain identity even when two nodes store the same value.
This encoder aggregates a single hop around one root. For longer paths,
see the [two-hop network](../learn-graph/README.md) and
[four-hop relay](../learn-relay/README.md). For owned recursive data,
see [linked histories](../learn-recursive/README.md),
[binary trees](../learn-tree/README.md) and [recursive folds](../learn-fold/README.md).

## Check native selection

```sh
python3 -B examples/learn-shapes/benchmark.py \
  --kamotsu "$k" --report "$out/shapes.json"
```

The [driver](benchmark.py) trains all six structured and neural examples.
It also fits [channel conversion](../learn/README.md) across competing
model families on all 65,536 input values. It independently recomputes
timing medians, paired speedups and the winning attempt from the raw
native batches. The report's `optimization_comparisons` compares the
standard implementation with direct field access, vector endpoint reads
or combined graph reductions where applicable. Every composed package
runs through `test --native`.
The measured baseline is the teacher. Small functions can be faster than
their learned versions, especially when a model checks the input shape
before choosing a fast path.
