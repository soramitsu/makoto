# Learning a Makoto function

To find an input with a sufficiently low measured output, use
[`kamotsu learn --minimize`](../examples/learn-minimize/README.md).
It can search the full `u128` range, hold selected fields fixed or choose
among supplied data. The [literature review and measurements](learn-minimize.md)
explain when a small evaluation budget works.

To synthesize code, `kamotsu learn --as` runs a checked function on typed inputs, fits several models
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
values per vertex and learns when to subtract them. The
[graph outputs example](../examples/learn-outputs/README.md) returns both
values at a root or at every vertex.
The [recursive tree sum](../examples/learn-fold/README.md)
learns one rule that applies at every depth. The
[vector tree fold](../examples/learn-hidden-fold/README.md) learns to carry
two totals through the tree in a single traversal.
Use the [variable-length graph](../examples/learn-variable-graph/README.md)
and [tree output](../examples/learn-tree-outputs/README.md) packages to
learn one result row per node without padding. To infer how many rows
to return, try [filtering graph vertices](../examples/learn-length-graph/README.md)
or [expanding tree nodes](../examples/learn-length-tree/README.md).
Both examples demonstrate [equivalence checks](#prove-equivalence-to-a-teacher)
that cover inputs outside the training file.

## Run the native benchmarks

With the same shell variables as above, run the suites one at a time.
Each driver learns and checks the functions before timing them. Reports
include the fit and raw timing pairs.

```sh
for suite in learn learn-general learn-graph learn-features learn-deep-graph learn-deep-features learn-hidden learn-outputs learn-variable-graph learn-fold learn-hidden-fold learn-tree-outputs learn-length-graph learn-length-tree; do
    python3 -B "examples/$suite/benchmark.py" \
        --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" \
        --report "$out/$suite.json" || break
done
for suite in learn-length-graph learn-length-tree; do
    python3 -B "examples/$suite/benchmark.py" --all-inputs \
        --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" \
        --report "$out/$suite-all.json" || break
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
cargo run --locked --release -p makoto-learn --example structured_outputs
cargo run --locked --release -p makoto-learn --example tree_outputs
cargo run --locked --release -p makoto-learn --example learned_length
```

The [learned length benchmark](../crates/makoto-learn/examples/learned_length.rs)
times fitting, filtering, repetition and empty results separately.
The [tree output benchmark](../crates/makoto-learn/examples/tree_outputs.rs)
checks up to eight outputs per node on balanced trees and deep chains.
The Rust drivers report median times after a warm-up. Each sparse graph
fit uses 48 graphs with 9, 1,024 or 4,096 vertices. Only nine vertices can
reach the root in eight hops. A second fit combines eight hops with two
node and two edge features and checks 80 unseen chains. The last measurement
times iterative prediction over 262,144 linked tree nodes.
The [hidden state benchmark](../crates/makoto-learn/examples/hidden_graph.rs)
tests widths two through four, including signed readouts, an update
that mixes channels before clipping and large disconnected graphs.
The [structured outputs benchmark](../crates/makoto-learn/examples/structured_outputs.rs)
measures fitting and predicting three graph outputs at the root and at
every vertex, then tests two to four hidden channels on a deep tree.
The [interpreter benchmark](../examples/learn-fold/README.md#benchmark-the-interpreter)
runs learned Makoto code on a small worker stack with contracts enabled.

To run the learner, code generation and command-line regression tests
without the full benchmark sweep, use these commands.

```sh
cargo test --locked --release -p makoto-learn
cargo test --locked --release -p kamotsu --lib commands::learn
cargo test --locked --release -p kamotsu --test learn
```

## Define what a replacement may do

Start with an editable standalone package without dependencies, a source pin
or a generator. Choose two distinct public, total functions in the same
module with matching signatures and sealed postconditions. Both functions and
their positive and negative contract examples must already pass the compiler.
The `--item` function is the teacher. The `--as` function can initially call it.
Write the behavior callers can rely on in the latter's specification.

For ordinary return types the entire call graph must be pure. For owned
node results, Makoto 0.2 code may also allocate and build local vectors.
Declare `uses alloc` and enable `alloc = true` under `[capabilities]` in
the manifest. Kamotsu checks the teacher's executable identity before and
after editing, including vector intrinsics and their effects. Host I/O,
concurrency and scratch arguments remain ineligible.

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

## Choose inputs adaptively

Use `--probes N` when the teacher is expensive and nearby inputs may have
similar responses. Kamotsu prepares the input pool as above and fits the
model using only the measured responses. It queries N distinct row indices
unless [geometry](#learn-coordinates-for-generated-code) or
[conic](#learn-a-curved-boundary) stops early. The source package needs
no geometry library.

```sh
"$tools/kamotsu" --package examples/learn-general learn \
    --item exposure::band --as exposure::preview --max-error 0 \
    --architecture tree --probes 32 --selection static --out "$out/bands"
cat "$out/bands/src/exposure.mkt" "$out/bands/learn.json"
```

This example starts with all 256 possible byte values and follows changes
in the exposure band. The tree must still satisfy every band in the sealed
specification. Two probes leave too little information and verification
rejects the candidate. For a larger example, `--samples 2048 --probes 32`
uses 32 responses from a generated pool of up to 2,048 rows. With
`--inputs FILE` the pool is the entire file in its original order.

* N must be 2–256 and fit in the pool. Each probe returns **all** output
  coordinates. Every pool row is type checked and encoded. This can cost
  more than evaluating a cheap teacher directly.
* Probes support numeric inputs and the [fixed feature encoders](#train-on-variable-sized-arguments)
  below. With probes, `auto` searches numeric models on those features.
  Explicit `gnn`, `fold`, `--hops`, `--hidden-width` and `--keys` are
  incompatible. The ordinary input limits apply before selection.
* The budget covers training queries. Contract checks, package tests and
  native timing may execute the teacher separately. Use `--selection static`
  to skip timing. The pre-refit split is drawn from adaptively selected
  rows and cannot measure accuracy on an independent population.

The [default sampler](../crates/makoto-learn/src/geometry.rs) scales each feature
to its observed range in the pool. It begins near the low corner, then
visits the farthest row. For multiple varying features it compares three
ways to predict the next response, initially giving each a third of the weight.

1. Use the two nearest measured inputs in the full space, weighted by
   inverse squared distance.
2. Interpolate between measured neighbors along each varying coordinate.
   These coordinates share one third of the initial weight.
3. Learn a projection from the input and output covariances and interpolate
   along it. With several outputs the strongest covariance vector defines
   the shared direction. A zero direction uses the full space.

With one varying coordinate, interpolation along that axis suffices. Each
new label reduces the relative weight of poor predictions. The next probe
maximizes the variance of the resulting mixture of neighboring responses,
with a small bonus for distance to the nearest measured input. Every eighth
probe goes to a farthest remaining row. Equal scores prefer earlier rows.
This strategy can miss a narrow spike entirely. The weights describe
predictive performance within this search and carry no coverage guarantee.

Inspect `validation.probes` for the ordered zero-based `indices`, original
pool size, sampling method, feature matrix digest and final `views`.
Axis numbers and projection coefficients use normalized feature order.
`validation.rows_digest` covers the selected rows in measurement order.
For variable inputs `validation.inputs_digest` identifies the original
JSON pool. `validation.exhaustive` is true only if every input in the
finite domain was observed. [Compare equal budgets](../examples/learn-general/README.md#compare-probe-budgets).

## Learn coordinates for generated code

Choose `--architecture geometry` for thresholds on combinations of readings.
For example, the following command learns a tolerance band from byte pairs.
The generated function computes the two signed differences `5*a - 3*b` and
`3*b - 5*a`, takes their maximum and compares it to 70. The slopes, choice
of coordinates and thresholds come from the observations. The contract is
checked separately before publication.

```sh
"$tools/kamotsu" --package examples/learn-geometry learn \
    --item band::classify --as band::preview --max-error 0 \
    --architecture geometry --probes 24 --selection static --out "$out/band"
cat "$out/band/src/band.mkt" "$out/band/learn.json"
```

The [fitter](../crates/makoto-learn/src/oblique.rs) builds a tree on integer
coordinates. It considers individual readings, weighted sums and differences
of pairs, their absolute values and pairwise maxima or minima. With two
features, two distinct labels and up to 256 observations it also infers a
separating direction. For a straight cut, every pair from opposite classes
must be ordered by the same projection. The learner intersects these
constraints for integer coefficients up to 64 in magnitude. For a band
through the origin it tests whether the absolute projections of the two
classes have disjoint ranges, with coefficients up to 16 in magnitude.
Different branches can use different coordinates. Only the coordinates
needed by the selected tree appear in the generated source.

With `--probes N`, N is a cap. The [sampler](../crates/makoto-learn/src/oblique/queries.rs)
starts at the lexicographically smallest row and looks for a second response.
It then queries rows where competing cuts disagree, favoring roughly even
splits. Before stopping in two dimensions it also checks other directions
consistent with the observed labels. A third response or a lack of viable
cuts switches to the default sampler, keeping all previous observations.
Omit `--probes` to fit on the ordinary input set without adaptive selection.
The extra work scales with the size of the pool and the number of directions.

In `learn.json`, tree feature indices refer to `model.coordinates`. Each
entry is one linear form (`first`) or the maximum of `first` and `second`.
With probes, `validation.probes` records the budget, indices, stopping reason
(`agreement`, `budget` or `interpolation`) and number of extra queries for
inferred directions (`refinements`). The `remaining` counts track the initial
set of oriented cuts only. A zero can still leave other directions to test.
Agreement covers the surviving cuts on the pool. An isolated exception can
still be missed. Use a sufficiently strong contract or an independent check
for unseen inputs. See the [examples and exhaustive checks](../examples/learn-geometry/README.md).

## Learn a curved boundary

Use `--architecture conic` when two sensor readings jointly determine a
binary decision. The [examples](../examples/learn-conic/README.md) include
a disk, two ellipses and a saddle. Each run infers the center, orientation,
curvature and cutoff from observed values. It receives no shape name.

```sh
"$tools/kamotsu" --package examples/learn-conic learn \
    --item rotated::classify --as rotated::preview --max-error 0 \
    --architecture conic --probes 48 --selection static --out "$out/rotated"
cat "$out/rotated/src/rotated.mkt" "$out/rotated/learn.json"
```

For the rotated ellipse the generated function subtracts 101 and 146 from
the readings, then compares `2*u*u + u*v + v*v` with 6,241. The cross term
tilts the ellipse. The output on the lower side, including equality, is
`model.below`. The other output is `model.above`.

The [fitter](../crates/makoto-learn/src/conic.rs) requires two integer
features with at most 256 values per declared range, one scalar output
and at most two observed responses. One response yields a constant fit.
It searches for an integer center inside the declared box. For centered
readings `u` and `v` the score is `a*u*u + b*u*v + c*v*v`. The weights are
coprime integers with sum of absolute values at most six. The search
excludes singular forms with `4*a*c == b*b`. The score difference for two
observations is linear in the center coordinates. Opposite labels therefore
restrict the possible centers without testing every threshold at each center.
The fitter favors circles, simple coefficients and the midpoint of the box
when several coordinates fit. It uses the largest observed score on the
lower side as the threshold.

The [sampler](../crates/makoto-learn/src/conic/queries.rs) starts near the
midpoint and spreads out until it observes a second response. It tries
radial symmetry around the midpoint first, then probes where feasible
curves disagree. On large sets it samples candidate curves and inputs to
choose the next query. Early `agreement` requires checking every remaining
curve and threshold over the complete pool. A third response or an
inconsistent set of measurements rejects the conic search.

The report records `model.center`, `model.weights` in square, product,
square order and `model.threshold`. With probes, `validation.probes.remaining`
counts feasible signed weight triples and centers after each observation.
One remaining center can still allow several cutoffs. `budget` means the
probe limit was reached without establishing agreement.

Agreement is conditional on this family. A ring needs two cutoffs. A
fourth-power boundary can match every query and still differ between
queries. Use a strong contract or check unseen inputs independently.
Fitting saves teacher evaluations only when the input processing, search
and separate verification costs are acceptable.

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
sources and destinations and one `&[u8]` per edge channel. For a single
`u8` result, finish with a `u32` root. For other signatures, see
[multiple and per-node outputs](#predict-multiple-values-or-every-vertex).
The two endpoint slices delimit the channel groups.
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
or `--architecture auto`. The hidden width and the number of output
channels are independent.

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
observed outputs. Weights range from −2 to 2, biases from −255 to 255.
The search uses up to 128 graphs for the hidden layers, refits the
readout on every observation and checks the error budget on every row.
It can miss valid models. Inspect `model.hidden_width`, `model.layers`,
`model.readout` and the width and hop count on each GNN trial.

In the [supply example](../examples/learn-hidden/README.md) two hidden
channels keep supply and demand separate until the last step.
In the [walk counter](../examples/learn-deep-graph/README.md), a single
input reading feeds two channels that track different path lengths.

### Predict multiple values or every vertex

The signature determines where the GNN reads its final state. Keep the
node, endpoint and edge feature slices in the order described above.

| Last argument after the slices | Return type | Prediction |
| --- | --- | --- |
| `root: u32` | `u8` | One byte at the root |
| `root: u32` | `[u8; K]` or a record of K bytes | K values at the root |
| None | `[u8; N]` | One value at each vertex |
| None | Record of K fields of type `[u8; N]` | K values at each vertex |
| None | `Vec<u8>` or `Vec<[u8; K]>` | One byte or K bytes per vertex, with exactly as many rows as vertices |

K ranges from 1 to 8. Records must be ordinary, non-generic `Copy`
structs defined in the function's module. Each field names one channel,
in declaration order. N is the capacity, from 1 to 4,096. Graphs may have
different vertex counts in the same file. For per-node results, omit
`root` from each JSON row and leave all array slots beyond the vertex
count zero in the teacher. Kamotsu rejects training graphs larger than
the capacity and teachers with nonzero padding. The emitted code defers
to the teacher for unsupported input shapes or invalid endpoints.

The [graph outputs example](../examples/learn-outputs/README.md) shows
all three new signatures. All channels share a single message-passing
network. Each output has its own row of signed weights and bias applied
to the final state. The learner scores their combined squared error and
checks `--max-error` on every active byte. One graph counts toward
`validation.exact` only when all its predictions match. Inspect
`validation.exact_coordinates` and `validation.coordinates` to count
individual bytes. Padding is excluded from these counts.

In `learn.json`, look for `model.output_scope` (`root` or `nodes`),
`output_channels`, `output_fields`, `node_capacity` and `readout`.
When the last layer sums nonnegative messages and reads those sums
unchanged, native selection can compare writing directly into the
output arrays with a separate final pass. For an edgeless graph the
emitter can skip propagation if it can establish a constant answer.

In Rust, pass `Scope::Root` or `Scope::Nodes` to
[`hidden_graph::fit_multi`](../crates/makoto-learn/src/hidden_graph/search.rs)
and `MultiNetwork::predict`. Labels are grouped by graph, then by
vertex, then by channel. Use a single row per rooted graph and one
row per active vertex in index order for all-node prediction.

### Return an owned vector

The [variable-length graph example](../examples/learn-variable-graph/README.md)
returns a `Vec<[u8; 2]>` of supply and demand. Inputs may vary in length
from one to 4,096 vertices, with up to 4,096 edges. By default a row is required
for a vertex with no incoming edges. Vertex i always maps to row i. The
input determines the length, so the network learns only the row contents.
There is no array capacity in the signature and no padding in the output.

For graph and tree vector results, Kamotsu checks the length separately
from `--max-error`. A missing or extra row rejects the observation.
An allocation failure returns an empty vector for a plain `Vec` result.
The learner also recognizes `Result<Vec<u8>, AllocError>` and
`Result<Vec<[u8; K]>, AllocError>` and propagates allocation failure as
`Err(AllocError)`. Only successful results can serve as training labels.
Native selection compares lengths and every active byte, then releases
the owned storage. Spare capacity is excluded from scoring.

Look for `model.variable_length` and `model.output_scope` in `learn.json`.
The `compact-node-buffers` candidate uses smaller temporary arrays for
up to 64 vertices. It can also fuse the final sum into byte buffers when
the model reads them unchanged, and copy a scalar prefix in one operation.

## Learn a recursive tree function

Use `--architecture fold --inputs FILE` on a function taking a shared
`&Node`. The scalar rule returns an 8-, 16- or 32-bit integer.
Other supported outputs are described below. The node can contain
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

### Carry multiple hidden values through a tree

The [two-total example](../examples/learn-hidden-fold/README.md) has
two leaves that return the same score but produce different scores
when put under the same parent. A parent that sees only each child's
score cannot distinguish them. A vector fold can retain the two
quantities needed to compute the parent score.

Use `--architecture fold --hidden-width 2`, `3` or `4` with a `u8`
result and one to sixteen boolean or integer payload fields of up to
32 bits each. Width 1 selects the scalar rule. Omitting the width tries
the scalar rule first and widens as needed. Use `--hidden-width auto`
to compare every eligible width. The tree determines the number of
steps. The graph option `--hops` does not apply.

```text
state(node) = clip(P × payload(node) + sum(C[j] × state(child[j])) + b)
score(node) = clip(dot(readout, state(node)) + bias)
```

An absent child contributes zero. Each child position has its own
matrix. Every node uses the same matrices, with each channel clipped
to a byte. Only the teacher's scalar score on each subtree is observed.
The [bounded search](../crates/makoto-learn/src/hidden_fold.rs) can miss
valid models. Check `model.payload_weights`, `child_weights`, `readout`
and `subtree_max_error` in the report. Generated code packs the hidden
bytes into a single `u32` so one call per child supplies every channel.
The Rust API takes `fold::Node` rows in postorder, with child indices
strictly smaller than the parent index.

### Return multiple tree scores or a row per node

| Return type | Location | Source of training labels |
| --- | --- | --- |
| `[u8; K]` or a local `Copy` record of K byte fields | Root | Invoke the teacher on each subtree |
| `Vec<u8>` | Every node | One scalar per node in postorder |
| `Vec<[u8; K]>` | Every node | One row of K bytes per node in postorder |

K ranges from 1 to 8. For these signatures `--hidden-width` selects
one to four shared state channels. Each output has its own readout and
bias. The [tree-output example](../examples/learn-tree-outputs/README.md)
uses the same two hidden totals to learn either one score or a pair.
The tree teacher can return every node's label in one traversal. Children
are visited in field declaration order, then their parent. Absent links
produce no row. The final row belongs to the root.

The generated helper appends to one shared output vector and returns the
packed state to its parent. A separate failure value above the largest
packed state prevents a partial result from escaping. Both the interpreter
and the C backend can execute these direct child calls with explicit
stacks. The training depth does not constrain inference depth.

Native selection can also time `reserve-tree-output`. This candidate
requests space for the mean number of nodes per training tree, rounded
up and capped at 64 rows. If the request fails, normal growth still
applies. The emitter skips unused hidden channels only after following
dependencies through every child matrix. It also simplifies identity
readouts and positive differences of two byte channels.

In Rust, [`hidden_fold::fit_multi`](../crates/makoto-learn/src/hidden_fold.rs)
takes one row per postorder node. Use `predict_root` for the last node,
`predict` for a vector of rows, or `predict_flat` for contiguous bytes.
The flat layout keeps each node's channels together.

### Depth and training limits

The scalar rule's 16-column limit applies to one node, independent of depth. Training
allows up to 8,192 total nodes and 131,072 node visits across the subtree
queries, subject to the input size and JSON nesting limits. Per-node
teachers skip the separate subtree queries. Inference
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

## Learn how many rows to return

Add `--output-length learned` to an unrooted graph or tree model returning
an owned byte vector, a vector of byte arrays, or its fallible equivalent.
Provide ordinary inputs. The learner obtains the sequence of output rows
from the teacher. No masks, node labels or lengths need to be supplied.

The [graph example](../examples/learn-length-graph/README.md) has three
vertices with readings 4, 5 and 9. Its edges are 0→1, 0→1 and 2→0. The
learned function returns `[8, 0]`. Vertex 0 sends two messages while
emitting no row. Vertex 2 emits a row even though its incoming total is
zero. If every reading is below five, the result is empty. In the
[tree example](../examples/learn-length-tree/README.md), a node with
enough supply emits two copies of its pair of subtree totals. The result
can therefore be longer than the input tree.

Using the shell variables from [the setup](#try-an-example), run the
following commands to learn the graph filter and replay its proof.

```sh
pkg=examples/learn-length-graph
"$tools/kamotsu" --package "$pkg" learn \
    --item flow::incoming --as flow::amounts --architecture gnn \
    --hops 1 --hidden-width 1 --inputs "$pkg/inputs.json" \
    --output-length learned --max-error 0 --selection native \
    --prove-equivalent "$pkg/domain.json" --out "$out/filter"
"$tools/kamotsu" --package "$out/filter" learn --check-equivalence
```

Read `model.emission` in `learn.json`. The learned rule tests a single
raw input feature at each vertex or tree node. Feature indices start at
zero and exclude tree links and graph edges. A value below `threshold`
emits `below` copies of the readout. Every other value emits `above`
copies. Each count can range from zero to four. All nodes still contribute
to message passing or the recursive state. Rows preserve vertex order or
tree postorder, including repetitions.

For each pair of counts, the learner computes how many features must
fall below the threshold to account for every training length. It
intersects those constraints across inputs, then fits the state and
readout weights to the aligned rows. Every length must match exactly
even if the byte error budget is positive. If several thresholds fit,
an unseen value between observations can expose a wrong choice. An
all-empty training set yields a constant zero count. Check
`validation.exact_lengths`, `output_rows` and `empty_outputs` as well as
the individual byte errors.

This model cannot generate arbitrary sequences. In particular, two
copies at one node contain the same bytes. A length depending only on
an aggregate across distant nodes may require a different model.
The [Rust API](../crates/makoto-learn/src/length.rs) exposes
`length::fit_graph` and `length::fit_tree`. Both accept sequences grouped
by input and provide `predict` for rows or `predict_flat` for contiguous
bytes. For trees, pass the final postorder index of each tree in the forest.

## Prove equivalence to a teacher

The normal source proof establishes the declared contracts. To require
an additional equivalence proof before publication, use `--max-error 0`
and choose one of the following scopes. Kamotsu checks each proposal
before native timing and refuses to publish if none qualify.

| Option | What the checker establishes |
| --- | --- |
| `--prove-equivalent domain.json` | Equal lengths, row order and values for every valid input in the specified finite graph or tree domain |
| `--prove-equivalent all` | The canonical executable Core of both functions is byte-for-byte identical on matching signatures |

For a finite proof use a [graph domain](../examples/learn-length-graph/domain.json)
or a [tree domain](../examples/learn-length-tree/domain.json). The checker
runs both functions with contract checking enabled and no injected
allocation failures. It ignores spare capacity and requires successful
returns for fallible functions. A discrepancy prints the input and first
different length or row. The training file plays no part in enumeration.

* Graphs include every vertex count from 1 to `max_nodes` and edge count
  from 0 to `max_edges`. Every endpoint and edge order is enumerated,
  including self-loops and repeated edges. Every node and edge feature
  independently takes each byte in `values`.
* Trees include every ordered shape from 1 to `max_nodes` nodes. Every
  integer payload independently takes each value in `values`. Boolean
  fields take both values. All declared integers must fit each field.
* Bounds are at most 16 nodes and 16 graph edges, with 1–256 distinct
  values. Enumeration stops before execution if the domain exceeds
  65,536 cases. Failure, unknown contract checks, exceeding one million
  interpreter steps per call or exceeding 100 million combined steps
  leaves the claim unproved.

The all-input check compares the entire executable call graph, including
recursive back edges, constants, vector operations and effects. It
renumbers local references and erases source locations and ghost code.
The conclusion covers all well-typed inputs with the same allocation
outcomes. This is a sufficient condition. Different executable programs
can be mathematically equivalent and still fail the check. For example,
reserving output storage early changes the executable operations. For
a graph filter the all-input synthesis path can propose a self-contained
invalid-input branch. The full comparison must also match that branch.
Neither check proves a machine-code refinement theorem.

To repeat the proof, point `--package` at the emitted directory and run
`learn --check-equivalence`. Kamotsu checks the source inventory, compiles
the package, regenerates the claim from the two checked functions and
compares it with `learn.json`. Check the recorded domain when reviewing
a report. A finite proof says nothing about inputs outside those bounds.

## Choose an architecture

`--architecture auto` compares the applicable families below. Pass a family
name to restrict the search. A `u16 -> u8` command with default sampling and
latency retains the original `scale` behavior when `--architecture` is omitted.
Other numeric signatures default to automatic selection. The `geometry`
and `conic` families require explicit selection and are excluded from `auto`.

| Family | Candidate calculation |
| --- | --- |
| `constant` | Midpoint of the observed minimum and maximum, minimizing the worst absolute error for a constant |
| `affine` | Weighted sum of inputs plus a bias, divided by a positive integer |
| `tree` | Axis-aligned regression tree with depth limits 1, 2, 3, 4, 6 and 8. The last depth can use balanced splits to fit an arbitrary one-coordinate mapping of up to 256 distinct inputs |
| `geometry` | Tree with the same depth limits over learned integer projections and maxima of two linear forms |
| `conic` | Threshold on one learned quadratic coordinate of two centered integer readings |
| `relu` | A linear term plus a weighted sum of up to 1, 2, 4 or 8 rectified affine functions, followed by integer division |
| `deep` | Two to four hidden layers with one learned ReLU per layer, skip connections from the inputs and an integer output layer |
| `gnn` | One to eight rounds of incoming messages, one to four hidden bytes per vertex and up to eight outputs at a root or each vertex |
| `fold` | A shared bottom-up rule over child results or two to four hidden bytes per subtree |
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
   observed row. It then checks any requested equivalence proof.
   Failure can advance to the next candidate. For independent
   regression outputs it tries combinations by increasing sum of ranks.
   A GNN with multiple outputs is evaluated as one candidate. Up to 16
   attempts are allowed. If none pass, no output package is published.
5. The default for latency is `--selection native`. Kamotsu compiles each
   passing proposal and the teacher with the release C backend and Clang
   at `-O3`. The lowest median candidate time per call wins, with ties
   resolved by the initial order. The teacher is a baseline. The best
   learned model can still be slower. Use `--selection static` to take the
   first verified proposal without timing. This is the only mode for
   `--optimize size` and `--optimize accuracy`.

Native selection requires Clang on macOS or Linux. Each candidate uses the
same deterministic subset of observations, up to 256 fixed inputs or 64
variable-sized inputs. Graph arrays also limit this batch to 65,536
output bytes per implementation, including padding. Lookup uses its own
key probes. The runner compares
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
