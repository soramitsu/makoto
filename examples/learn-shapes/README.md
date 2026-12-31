# Learning from sequences and graphs

This package contains three pairs of public functions. Each `preview` starts
by calling the teacher. The learner fits an integer implementation to the
teacher's outputs, checks the result and writes a new package. All three
can be fitted with the self-hosted tools. You can also
[inspect sequence and graph features and check the generated loops](../../docs/learn.md#inspect-sequence-and-graph-features-in-makoto)
independently.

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

Start in the repository root with the [self-hosted tools](../../toolchain/README.md)
and a C11 compiler. For channels, the learner fits 1,024 of the 16,777,216
inputs and runs the result and the original on all of them.

```sh
sh toolchain/bootstrap.sh --snapshot
out="$(mktemp -d)"
sh toolchain/learn/general/learn.sh examples/learn-shapes \
  --item channels::brightest --as channels::preview \
  --samples 1024 --compare --out "$out/channels"
cat "$out/channels/src/channels.mkt" "$out/channels/learn.json"
```

Each of the next two fits uses 16 observations. The interpreter replays
the original arguments against both functions and runs the package tests
and examples. Static selection uses the cost model. These checks provide
no native timing or proof of agreement on other inputs.

```sh
sh toolchain/learn/general/learn.sh "$out/channels" \
  --item samples::energy --as samples::preview --max-error 0 \
  --inputs examples/learn-shapes/sequences.json --architecture affine \
  --out "$out/samples"

sh toolchain/learn/general/learn.sh "$out/samples" \
  --item network::influence --as network::preview --max-error 0 \
  --inputs examples/learn-shapes/graphs.json --architecture affine \
  --out "$out/all"

cat "$out/all/src/network.mkt" "$out/all/learn.json"
```

Use `--samples 128` in place of either file to generate variable-size
training arguments. To search only networks with two to four hidden layers
for the channels, pass `--architecture deep`. The report lists each layer's weights and bias.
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

This separate benchmark needs the legacy tools and Clang. Set `k` to the
path of an existing native Kamotsu executable.

```sh
examples/learn-shapes/benchmark.sh \
  --kamotsu "$k" --report "$out/shapes.json"
```

The [driver](benchmark.sh) trains all six structured and neural examples.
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
