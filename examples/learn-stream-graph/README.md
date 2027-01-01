# Generate a graph signal for a requested number of steps

Give the program readings `[2, 9]`, two directed edges from vertex 0 to
vertex 1 and `steps = 5`. Both edges carry the reading 2. The result is
`[4, 0, 4, 0, 4]`. Requesting one step gives `[4]`, and zero gives `[]`.

The [teacher](src/flow.mkt) sums incoming messages at each vertex,
clips each sum to a byte, then adds the vertex states and clips again.
Call the pooled byte `C`. The first output is `C`. Each later output
is `clamp(C - previous, 0, 255)`, which produces the alternating signal.

The step count is a `usize` input. The learner fits a rule connecting
that input to the number of rows. The returned `Vec<u8>` holds all rows
in memory, so a longer request needs more space. Invalid graph inputs
and allocation failures return an empty vector.

## Fit the signal and check its proof

Run from the repository root with the Makoto 0.2 toolchain, Clang and jq.

Use `kamotsu` and `makotoc` from the same [installation](../../README.md#build-from-source).
For a [local build](../../docs/learn.md#try-an-example), put its `bin` directory
first on `PATH`.

```sh
tools=$(command -v kamotsu) && tools=${tools%/*}
pkg=examples/learn-stream-graph
out="$(mktemp -d)"
"$tools/kamotsu" --package "$pkg" learn \
    --item flow::incoming --as flow::amounts --architecture gnn \
    --hops 1 --hidden-width 1 --inputs "$pkg/inputs.json" \
    --output-length stream --max-error 0 --selection native \
    --prove-equivalent all --out "$out/fitted"
"$tools/kamotsu" --package "$out/fitted" learn --check-equivalence
"$tools/kamotsu" --package "$out/fitted" test --native
cat "$out/fitted/learn.json"
```

The [16 training inputs](inputs.json) supply the graph and a step count
in each case. For example, `{"nodes":[130],"edges":[[0,0]],"steps":3}`
produces `[130, 0, 130]`. The learner runs the teacher to obtain 1,859
output bytes in total. Training includes lengths 255, 256, 257 and 1,025.

In the fitted report, `model.count` selects `steps` with scale 1 and bias
0. The transition in `model.decoder` has weights `[1, -1, 0]` on the
context, previous output and low byte of the row index. The recurrence
ignores the index, so wrapping it has no effect on this signal.

## What the proof covers

The [contract](src/flow.spec.mkt) permits an empty result or exactly the
requested number of bytes. The all-input proof additionally checks the
generated function against the teacher with matching allocation
outcomes. The teacher narrows an integer when `sum <= 255` and saturates
otherwise. The generated loop saturates when `sum > 255` and narrows
otherwise. The `core-control-v1` checker matches the complementary
conditions and exchanged branches across distinct executable Core
digests. The comparison includes the rest of both programs.

For a finite proof, replace `--prove-equivalent all` with
`--prove-equivalent "$pkg/domain.json"` and use a fresh output directory.
The [domain](domain.json) combines all 90 graphs of one or two vertices,
readings from `[0, 130]`, and up to two ordered directed edges with
step counts of 0, 1 and 257. Loops and duplicate edges are included.
The interpreter compares lengths, order and all 23,220 bytes on these
270 inputs under successful allocation. Of those, 268 are absent from
training. This proof applies only to the listed domain.

## Native benchmarks

```sh
sh "$pkg/benchmark.sh" --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/graph.json"
sh "$pkg/benchmark.sh" --all-inputs --kamotsu "$tools/kamotsu" \
    --makotoc "$tools/makotoc" --report "$out/graph-all.json"
```

The [driver](benchmark.sh) checks five steps for all 65,536 pairs of
byte-valued senders. Eight additional cases test malformed or oversized
graphs, including a bad destination after saturation. The eight timed
workloads include 128 graphs with up to 4,096 vertices, 4,096 edges and
131,073 steps. A separate calculation uses a full-precision sum and
the parity of the row number to check each output.

The [shared checks](../learn-sequence-graph/bench/run.sh) verify native selection and replay the
proof. Each report includes the proof replay duration and 16 randomized
timing pairs per workload. Timings include allocation, length checks,
copying and freeing the vectors. Ratios above one favor the fitted
implementation. See also the [tree stream](../learn-stream-tree/README.md).
