# Learning a Makoto function

`kamotsu learn` runs a checked function on typed inputs, fits several models
to its outputs and emits a replacement body for a second function. The output
is a new source package with a `learn.json` report. You can inspect the code,
run the ordinary test suite and use the function without an inference library.

## Try an example

Build the tools in the same checkout and run from the repository root.

```sh
export CARGO_TARGET_DIR="$PWD/target/learn-demo"
cargo build --release --locked -p kamotsu -p makotoc
tools="$CARGO_TARGET_DIR/release"
out="$(mktemp -d)"
"$tools/kamotsu" --package examples/learn-general learn \
    --item contrast::distance --as contrast::preview \
    --architecture auto --max-error 0 --out "$out/contrast"
cat "$out/contrast/src/contrast.mkt" "$out/contrast/learn.json"
"$tools/kamotsu" --package "$out/contrast" test --native
```

The two arguments of `distance` are bytes. The learner queries all 65,536
pairs. The result first falls, then rises as one argument crosses the other.
One rectified linear unit (ReLU) and a linear term are enough to capture this
turn. You can force an affine model by passing `--architecture affine` and
a fresh output path. No single affine model can meet the zero-error budget.

The [photometry examples](../examples/learn-general/README.md) also cover
thresholds, a record and approximate sensor calibration. The
[channel and index examples](../examples/learn/README.md) show a power-of-two
divisor and a guarded lookup over a variable-length slice. Try the
[structured examples](../examples/learn-shapes/README.md) for sequences,
directed graphs, linked records, binary trees and a two-layer network.
Try the [two-hop network](../examples/learn-graph/README.md),
[four-hop relay](../examples/learn-relay/README.md) and
[eight-hop walk counter](../examples/learn-deep-graph/README.md) to see
how the distance to the root affects a prediction. The
[attributed graph](../examples/learn-features/README.md) uses two readings
per vertex and two per edge. The [eight-hop relay with features](../examples/learn-deep-features/README.md)
combines all four channels over eight rounds. The
[supply example](../examples/learn-hidden/README.md) keeps two hidden
values per vertex and learns when to subtract them.
The [recursive tree sum](../examples/learn-fold/README.md)
learns one rule that applies at every depth.

## Run the native benchmarks

With the same shell variables as above, run the suites one at a time.
Each driver learns and checks the functions before timing them. Reports
include the fit and raw timing pairs.

```sh
for suite in learn learn-general learn-graph learn-features learn-deep-graph learn-deep-features learn-hidden learn-fold; do
    python3 -B "examples/$suite/benchmark.py" \
        --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" \
        --report "$out/$suite.json" || break
done
for suite in learn-shapes learn-relay; do
    python3 -B "examples/$suite/benchmark.py" \
        --kamotsu "$tools/kamotsu" --report "$out/$suite.json" || break
done
```

The graph and fold drivers also check unseen workloads with an independent
calculation. The graph benchmark varies size and root degree. The fold
benchmark checks balanced trees and alternating chains up to 262,144 levels.
It also runs a worker with a 64 KiB stack and a nonzero reading only at
the deepest node.
The relay driver checks unseen examples separately from the timing batch.

To measure the Rust learner separately from compilation and proof replay,
run the [structured benchmark](../crates/makoto-learn/examples/structured.rs).

```sh
cargo run --locked --release -p makoto-learn --example structured
cargo run --locked --release -p makoto-learn --example hidden_graph
```

Both report the median of nine runs after one warm-up. Each sparse graph
fit uses 48 graphs with 9, 1,024 or 4,096 vertices. Only nine vertices can
reach the root in eight hops. A second fit combines eight hops with two
node and two edge features and checks 80 unseen chains. The last measurement
times iterative prediction over 262,144 linked tree nodes.
The [hidden state benchmark](../crates/makoto-learn/examples/hidden_graph.rs)
tests widths two through four, including signed readouts, an update
that mixes channels before clipping and large disconnected graphs.
The [interpreter benchmark](../examples/learn-fold/README.md#benchmark-the-interpreter)
runs learned Makoto code on a small worker stack with contracts enabled.

## Define what a replacement may do

Start with an editable standalone package without dependencies, a source pin
or a generator. Choose two distinct public, total, pure functions in the same
module with matching signatures and sealed postconditions. Both functions and
their positive and negative contract examples must already pass the compiler.
The `--item` function is the teacher. The `--as` function can initially call it.
Write the behavior callers can rely on in the latter's specification.

For example, the [calibration specification](../examples/learn-general/src/calibration.spec.mkt)
defines the ideal response in mathematical integers. The teacher promises
exact equality. The preview explicitly permits a one-level error.

```makoto
pub fn preview(level: u8) -> u16
    ensures result <= response(level as int) + 1
    ensures response(level as int) <= result + 1;
```

Run with `--max-error 1`. A larger command-line budget cannot weaken either
postcondition. A contract example that admits a value says the value is
allowed. The teacher's actual execution supplies the training label.

## Describe the input domain

Numeric learning accepts values and shared references with no preconditions.
It handles `bool`, signed and unsigned integers of 8, 16 and 32 bits, nonempty
fixed arrays and named, nonempty Copy records, including nested records.
The implementation accepts 1–16 input coordinates, 1–8 output coordinates
and up to 32 levels of nesting. It flattens arguments in declaration order,
record fields in field order and arrays in index order. Each output coordinate
gets its own model. The emitter reassembles the declared result type.
Booleans use 0 and 1 and require exact agreement on observed rows.

| Choice | Inputs used to enforce `--max-error` |
| --- | --- |
| Default | Every combination of the declared input values, up to 65,536 rows |
| `--samples N` | A repeatable set of N distinct rows, including boundary cases, or the entire domain if smaller |
| `--inputs FILE` | A JSON array of distinct rows of integer coordinates in the order above, up to 16 MiB |

For larger domains specify one of the last two options. Both take 2–65,536
rows. The teacher still supplies every label. For example, a two-field
`Pixel` input can use `[[0,0],[0,255],[255,0],[255,255],[80,120]]`.
Include likely inputs as well as rare boundaries. A sample can miss a change
in behavior. **A sampled error bound applies only to the observed rows.**
The separately checked postconditions apply to all legal inputs.

## Train on variable-sized arguments

For ordinary regression Kamotsu runs the teacher on each complete typed value
and trains on a fixed list of features. The output uses the scalar, fixed
array or record layout above. Here `T` is a boolean or an 8-, 16- or 32-bit
integer.

| Input signature | Example JSON row | Features |
| --- | --- | --- |
| `&[T]` or Makoto 0.2 `&Vec<T>` | `[7,0,3]` | Length, first, last, minimum, maximum, nonzero count and sum. Empty sequences use zero for each. |
| `&[T], &[u32], &[u32], u32` | `{"nodes":[7,3],"edges":[[0,1],[1,0]],"root":1}` | Node and edge counts, root value, outgoing and incoming degrees, self-loop count, outgoing and incoming neighbor sums |
| Makoto 0.2 `&Node`, `&Box<Node>` or `&Option<Box<Node>>` | `{"value":7,"tail":{"value":3,"tail":null}}` | Scalar fields and presence bits along each observed path through one or two direct `Option<Box<Node>>` links |

Supply an array of 2–4,096 rows using `--inputs FILE`. Repeated dynamic
observations are allowed. The 16 MiB limit applies. Sequences and graphs
also support `--samples N` for repeatable generated workloads. Use your own
rows to cover realistic lengths, neighborhoods and edge cases. A sequence
can have up to 4,096 elements. A graph can have up to 4,096 nodes and 4,096
edges. A data set may contain up to 262,144 sequence elements or graph
values and endpoints in total. Sums are omitted for 32-bit elements so the
running totals fit in a signed 32-bit accumulator.

Graphs use zero-based vertex indices. The runtime arguments are node
values, source indices, destination indices and a root index. A repeated
edge contributes once per occurrence. A self-loop counts in both directions.
Only immediate neighbors contribute to the sums in this table. Two different
graphs can have identical features. Use a [multi-hop network](#learn-a-multi-hop-graph-network)
when those graphs need different answers.
Similarly a sequence reduction can lose information about interior order.

The [linked history](../examples/learn-recursive/README.md) and
[binary tree](../examples/learn-tree/README.md) examples use explicit JSON
objects for nodes and `null` for missing links. Only `--inputs` is supported
for these records. The union of paths across all rows must fit 16 columns,
including one presence bit per optional node. The guarded version delegates
to the teacher for unobserved paths, oversized sequences or graphs, mismatched
endpoint lengths and invalid graph indices. Malformed or oversized training
inputs are rejected. Inspect `model.encoder`, `model.features` and
`model.active_features` in the report.

For functions with matching exact result contracts, Kamotsu can also try
reading fields or sequence endpoints directly. Proof replay checks the
result on the full contract domain, including deeper nodes or longer inputs.
For some graph scores the generator can combine degree and neighbor sums
in one accumulator. In native mode the guarded version competes with these
variants. See `attempts[].optimization` and the
[comparison driver](../examples/learn-shapes/benchmark.py).

## Learn a multi-hop graph network

For `fn(&[u8], &[u32], &[u32], u32) -> u8`, use `--architecture gnn`.
The [two-hop example](../examples/learn-graph/README.md) contains a pair of
graphs with identical immediate neighborhoods and different answers. In the
[four-hop relay](../examples/learn-relay/README.md) changing one reading
four edges away changes the answer at the root.

Each vertex starts with its input byte. Every layer simultaneously updates
all vertices using the previous layer's states. Parallel edges contribute
separately and a self-loop uses the old state.

```text
next(v) = clamp(own × state(v) + incoming × sum(state(u) for u → v) + bias, 0, 255)
```

A learned affine readout can combine the initial root value and all its
subsequent states. The fitter observes only the teacher's root outputs.
A deterministic beam search tries integer weights from −2 to 2 and bounded
biases. `--hops N` sets the maximum depth from 1 to 8, defaulting to 3.
The search uses up to 512 stratified rows and stops at the first exact
fit on those rows. Every proposal must meet the error budget on **all**
observed graphs. Automatic selection also considers the one-hop features
above. Inspect `model.layers`, `model.hops` and `model.readout` for a
scalar GNN. For example, the [walk counter](../examples/learn-deep-graph/README.md)
adds the contributions of walks of lengths seven and eight. Seven layers
cannot see a change in a reading eight edges away. Fitting first finds
the vertices that can reach each root within the requested depth.

Generated code uses separate workspaces for graphs with up to 64 and
4,096 vertices. It computes the final update only at the requested root.
The same graph limits and fallback rules apply as in the table.

### Multiple node and edge channels

For node feature vectors of width 1–8 and edge vectors of width 0–8,
give the function one shared `&[u8]` per node channel, then `&[u32]`
sources and destinations, one `&[u8]` per edge channel and a `u32` root.
The result is a `u8`. The two endpoint slices delimit the channel groups.
The original one-channel, no-edge-feature signature keeps its scalar
input format. Otherwise each JSON row contains matrices.

```json
{"nodes":[[12,4],[1,3],[0,0]], "edges":[[0,1],[1,2]],
 "edge_features":[[5,3],[7,9]], "root":2}
```

Each row of `edge_features` belongs to the edge at the same position,
including parallel edges. Omit that key for zero edge channels. The input
budget counts every feature and endpoint. All channel lengths are checked
even if a fitted weight is zero. The [feature example](../examples/learn-features/README.md)
shows the Makoto arguments corresponding to this JSON row.

The fitter learns signed projections for the two feature matrices.
At width one, each vertex keeps one byte of state. Each edge adds a learned offset
to the sender's previous state before clipping the individual message.

```text
state₀(v) = clamp(dot(node_weights, nodes[v]), 0, 255)
message(e) = clamp(state(source(e)) + dot(edge_weights, edge_features[e]), 0, 255)
next(v) = clamp(own × state(v) + incoming × sum(messages into v) + bias, 0, 255)
```

The feature network returns the last root state. The projections are
shared across rounds. Each round learns its own update. Use either
`--architecture gnn` or `auto` with `--inputs FILE` or `--samples N`.
The bounded search uses up to 128 graphs sampled across the answer range
to fit projections and hidden layers. It refits the last update on all
rows and checks all final predictions. The bounded search can miss valid models.
See `model.node_weights`, `model.edge_weights` and `model.layers`.

For two-hop models returning only the final incoming update, native
selection also times a version that gathers the required neighborhoods
directly on graphs of at most 16 edges. The `small-graph-gather` attempt
and the standard version must each pass the same checks before timing.

For networks with a scalar state and three or more hops, the
`saturating-scatter` variant can skip the update pass over all vertices.
It applies when each intermediate layer is a clipped sum of nonnegative
messages and the network reads the final root state. Clipping after each
addition gives the same result. The code alternates two byte buffers.

### Vector hidden states

The number of input features and the number of hidden values per vertex
can differ. Use either graph input format above with `--architecture gnn`
or `--architecture auto`. The output remains a single byte at the root.

| Width option | Search |
| --- | --- |
| Omitted | Try the existing scalar candidates first. If none meet the error budget, try widths 2, 3 and 4 until one succeeds |
| `--hidden-width 1` | Fit the scalar GNN only |
| `--hidden-width 2`, `3` or `4` | Fit vector GNNs of that width only |
| `--hidden-width auto` | Compare all widths using the same teacher observations and selection policy |

Native selection reserves room within its 16 attempts for the proposal
with the lowest maximum observed error at each width and for one ordinary
reducer when applicable. This includes optimized versions when available.
Ties and remaining slots follow the original latency ranking.

For width W, each vertex holds W bytes. In the equations below, clip
acts independently on each component, limiting it to 0–255. N and E
are the learned node and edge projections. A and B are W-by-W matrices
that can change at each layer.

```text
h₀(v) = clip(N × nodes[v])
m(e) = clip(h(source(e)) + E × edge_features[e])
h_next(v) = clip(A × h(v) + B × sum(m(e) for e entering v) + b)
answer = clip(dot(readout, h_final(root)) + bias)
```

A row of B can subtract two large sums. Clipping the sums before
applying that row would lose the difference. The generated code keeps
wide accumulators when signed terms can cancel. Self-loops and parallel
edges use the same prior states as all other edges. For a four-channel
model with three or more hops and wide sums, allow 80 KiB for the full
graph buffers alone (four byte arrays and four `u32` arrays of length
4,096). The small-stack tree benchmark measures a separate code path.

The [fitter](../crates/makoto-learn/src/hidden_graph/search.rs) tries
propagation, residual updates and a channel that stores another channel's
previous value. It refines projections and layer coefficients using the
root labels. Weights range from −2 to 2, biases from −255 to 255.
The search uses up to 128 graphs for the hidden layers, refits the
readout on every observation and checks the error budget on every row.
It can miss valid models. Inspect `model.hidden_width`, `model.layers`,
`model.readout` and the width and hop count on each GNN trial.

In the [supply example](../examples/learn-hidden/README.md) two hidden
channels keep supply and demand separate until the last step.
In the [walk counter](../examples/learn-deep-graph/README.md), a single
input reading feeds two channels that track different path lengths.

## Learn a recursive tree function

Use `--architecture fold --inputs FILE` on a function taking a shared
`&Node` and returning an 8-, 16- or 32-bit integer. The node can contain
integer or boolean payload fields and one or two direct `Option<Box<Node>>`
links. Automatic selection tries this approach when the teacher or a
function it calls declares a decreasing measure.

The [recursive tree example](../examples/learn-fold/README.md) learns a
saturating sum from trees with at most three levels. Kamotsu runs the
teacher on each subtree. A local model learns to combine the payload, the
children's results and a presence bit for each child. A missing child has
result zero. The learner evaluates the entire tree again using its own
child predictions, rejecting rules that exceed the error budget at any
subtree. See `model.rule`, `model.training_nodes` and `model.subtree_max_error`.

The 16-column limit applies to one node, independent of depth. Training
allows up to 8,192 total nodes and 131,072 node visits across the subtree
queries, subject to the input size and JSON nesting limits. Inference
uses a private recursive helper when the rule depends on child results.
Its decreasing counter starts at `u64::MAX`. There is no training-depth
cutoff. Both checked and release C lower these calls to an explicit stack
of pending work. The first 32 frames use fixed local storage. Additional
frames use heap pages and are released during traversal. Native call stack
usage is independent of depth. The [interpreter](../crates/makoto-interp/NOTES.md)
borrows subtrees and saves pending work on the heap for direct child
folds. Use `TreeInput` to release very deep inputs iteratively. The
default interpreter retains its step budget. Explicit `with_limits`
call-depth limits still count every recursive call.
Use the native proof profile for recursive records.
Proof replay establishes the sealed postconditions.
Test deeper trees independently because a rule that fits every training
subtree can still make errors on larger inputs.

## Choose an architecture

`--architecture auto` compares the applicable families below. Pass a family
name to restrict the search. A `u16 -> u8` command with default sampling and
latency retains the original `scale` behavior when `--architecture` is omitted.
Other numeric signatures default to automatic selection.

| Family | Candidate calculation |
| --- | --- |
| `constant` | Midpoint of the observed minimum and maximum, minimizing the worst absolute error for a constant |
| `affine` | Weighted sum of inputs plus a bias, divided by a positive integer |
| `tree` | Axis-aligned regression tree with depth limits 1, 2, 3, 4, 6 and 8. The last depth can use balanced splits to fit an arbitrary one-coordinate mapping of up to 256 distinct inputs |
| `relu` | A linear term plus a weighted sum of up to 1, 2, 4 or 8 rectified affine functions, followed by integer division |
| `deep` | Two to four hidden layers with one learned ReLU per layer, skip connections from the inputs and an integer output layer |
| `gnn` | One to eight rounds of incoming messages with one to four hidden bytes per vertex and optional node and edge projections |
| `fold` | One shared regression rule applied bottom-up to a recursive record |
| `scale` | The special unsigned channel model `x / d` with a divisor between 256 and 65,535 |

The [regression fitter](../crates/makoto-learn/src/regression.rs) adds one
hidden unit at a time. It tries individual coordinates, pair sums and pair
differences, learns a threshold, then refits the output weights by least
squares. Floating-point training proposes integer coefficients and divisors.
The learner scores the quantized models using checked integer arithmetic,
division toward zero and saturation to the output type. The generated code
uses integer operations. For a single unit, the emitter can combine the
linear terms on each side of the threshold and remove redundant clamps.

The [deep fitter](../crates/makoto-learn/src/regression/deep.rs) grows a
network one layer at a time. After the first layer each unit depends on
the previous activation. It tests thresholds learned from the data and
thresholds fixed at zero, refitting the output weights across all available
activations. An unused final layer is discarded. The search is bounded
and can miss valid models. The `channels::brightest` example learns two
successive maxima and checks their result against the original contract.

The separate `--keys FILE` mode learns a guarded rank predictor for sorted
slices. It accepts `--optimize latency` and uses its own
[training and fallback rules](../examples/learn/README.md).

## Compare two objectives on the same function

Use the `tools` and `out` variables from the first example. Both commands
allow the same one-level error and explore the same families.

```sh
for goal in latency accuracy; do
    "$tools/kamotsu" --package examples/learn learn \
        --item tone::exact --as tone::preview --max-error 1 \
        --architecture auto --optimize "$goal" --out "$out/$goal"
    cat "$out/$goal/src/tone.mkt"
done
```

The latency objective often selects division by 256. The accuracy objective
can recover the rounding formula with bias 128 and divisor 257. Look at
`model.trials` to see the error and cost of each proposal, then check
`attempts` to see which candidates reached proof replay.

## Read the selection report

The first three steps below describe ordinary regression. Graph networks
use the bounded search above and folds score composed subtree predictions.
For those structured proposals the initial ordering uses capacity for
latency, emitted source length for size, or maximum then total error for
accuracy. The same verification and native timing steps follow.

1. Kamotsu deterministically shuffles the rows, takes up to 4,096 and sets
   aside one fifth (rounded up) for validation. Each trial records its
   `validation_before_refit` errors on those excluded rows when available.
2. It refits each model with the validation rows included. Explicit or
   default `scale` fitting uses all rows for this pass. Every refitted model
   is scored over **all** observed rows. Infeasible, duplicate or unsafe
   candidates are marked in `trials`. The refit score includes training rows.
3. It orders feasible proposals according to `--optimize`. The default
   `latency` first estimates arithmetic and branch cost along a longest path.
   `size` uses the byte length of a model expression with standardized input
   names. Both use validation error and final error to break ties.
   `accuracy` prioritizes maximum error, then total error, validation error
   and cost. This ordering determines which proposals reach verification.
4. In rank order the command emits a body and runs ordinary compilation,
   proof replay, tests and contract examples. It verifies the teacher and
   sealed specification are unchanged and compares the candidate's actual
   interpreter results against both the integer model and teacher on every
   observed row. Failure can advance to the next candidate. For multiple
   outputs it tries combinations by increasing sum of ranks, up to 16
   attempts. If none pass, no output package is published.
5. The default for latency is `--selection native`. Kamotsu compiles each
   passing proposal and the teacher with the release C backend and Clang
   at `-O3`. The lowest median candidate time per call wins, with ties
   resolved by the initial order. The teacher is a baseline. The best
   learned model can still be slower. Use `--selection static` to take the
   first verified proposal without timing. This is the only mode for
   `--optimize size` and `--optimize accuracy`.

Native selection requires Clang on macOS or Linux. Each candidate uses the
same deterministic subset of observations, up to 256 fixed inputs or 64
variable-sized inputs. Lookup uses its own key probes. The runner compares
both implementations against their respective interpreter results, warms
up, and alternates which implementation runs first over 16 pairs. If a batch
is too short for the clock to register, it restarts all pairs with twice as
many repetitions, up to 262,144 calls per implementation per batch. Compilation
and correctness checks are outside the timed region. A native error stops
publication. The measured time is **batch throughput** in nanoseconds per
call and can include vectorization and inlining. It varies with host load and
input distribution. Check production workloads separately before deploying.

The `makoto.learn.v1` report records source and teacher identities, proof
counts, selected model parameters, trial scores and rejection reasons. For
structured output, `model.outputs` follows the flattened result layout.
`attempts[].ranks` gives the zero-based model rank per coordinate for each
verification attempt. `validation.exact` counts completely matching output
values. Maximum error is the largest absolute coordinate error.
`validation.exhaustive` states whether the observations cover the full domain.
For variable inputs `validation.inputs_digest` identifies the JSON observations
and `rows_digest` identifies the feature matrix. `selected_attempt` is a
zero-based index into `attempts`. In native mode each passing attempt has a
`native` object with the compiler, host, batch dimensions, raw
`paired_batch_ns` in teacher/candidate order, and median `teacher_ns` and
`candidate_ns`. The `speedup` field is the median of the paired ratios.

Relative file arguments use the working directory. Without `--out` the
command writes to `target/learn/M-G` under the package for `--as M::G`.
Each output path must be new. The new package contains the source inventory
and the current fit report. It omits the old proof lock, so the manifest or
default selects the proof profile. Use `--expect-review DIGEST` to pin the
reviewed specification on both sides. A report is informational. The
compiler independently checks the emitted source even if the report is removed.
