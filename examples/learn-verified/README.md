# Prove an optimized sequence model in Makoto

This library implements the pooled states and stop rules from the
[graph](../learn-generalize-graph/src/flow.mkt) and
[tree](../learn-generalize-tree/src/tree.mkt) learning examples.
Import `verifiedmodels` as a local dependency, as in the
[benchmark manifest](bench/Kamotsu.toml). The [public contracts](src/model.spec.mkt)
describe the result for every input, including invalid shapes and
`usize::MAX` budgets.

## Use a lossless run

Each model emits a constant row up to its first stop. A `Run` stores
the two bytes `a` and `b` and the exact number of rows. Call
`model::graph_fast` or `model::tree_fast` for this allocation-free
representation. The fast implementations replace the per-position
scan with a cutoff.

| Input | Row | Number of rows on a valid input |
| --- | --- | --- |
| Graph node bytes, senders and destinations | `a`, the clipped sum of sender contributions, with `b = 0` | Zero when `a % 7 == 3`, otherwise `min(steps, 257 + 2*a)` |
| Preorder supply and demand bytes | `[a,b]`, the two clipped totals | `min(steps, 263 + 3*a + 2*b)` |

[Graph pooling](src/graph.mkt) accepts 1 to 4,096 nodes and 0 to
4,096 edges. Both endpoint lists must have equal length and contain
valid indices. Every repeated edge contributes separately. The fast
loop validates and pools in a single traversal. After saturation it
skips feature loads but still checks for malformed edges. For example,
`graph_fast([2,3], [0,1], [1,1], 999)` yields 267 copies of 5.

The [tree fold](src/forest.mkt) takes two equally long, nonempty slices
of preorder payloads. It processes both channels together and stops
only after both reach 255. This representation suits a fold whose
nonnegative contributions can be regrouped. The [regrouping and
saturation lemmas](src/forest.proof.mkt) state the arithmetic laws.
The [recursive traversal](traversal/README.md) proves the scan agrees
with a reference that visits both children for every encoded shape.
For a comparison on boxed trees
directly, see [recursive forest readout](../learn-verified-fusion/README.md).

## What the checker proves

* `model::graph_equal` and `model::tree_equal` establish equality of
  every field of the full and optimized runs. The public functions have
  no input preconditions. Invalid shapes yield the all-zero run.
* `deadline::same_count` proves [scanning and direct counting](src/deadline.mkt)
  agree for every fixed Boolean veto, cutoff and budget. A predicate
  depending on an evolving state needs its own proof.
* For materialized results call `graph_values`, `tree_values` or
  `tree_pairs` with `optimized` set to `true` for the fast implementation.
  Both paths choose their run before calling the same [writer](src/repeat.mkt).
  A zero count allocates nothing. A nonempty request makes one fallible
  reservation. A refusal yields an empty vector of capacity zero.
* The scalar contracts prove every emitted graph byte and every packed
  tree word. Supply occupies the low byte and demand the high byte.
  For `Vec<[u8;2]>` the source proof covers length and capacity. The
  [owned-output benchmark](owned/README.md) checks both array elements
  over every supply and demand combination at length 17.

The comparison covers the full and optimized Makoto functions in
[this package](src/model.mkt). It does not equate a single reservation
with the incremental allocations in the earlier training examples, or
prove that a caller serialized an arbitrary tree correctly. These are
source proofs. To produce a `learn.json` for an applicable Core
rewrite, use [the paired graph and tree models](../learn-verified-fusion/README.md).

## Run from the repository root

Put the Makoto 0.2 tools on your path. The commands use a disposable
package so release locks and local review policy stay outside the source
directory.

```sh
set -e
out="$(mktemp -d)"
pkg=examples/learn-verified
mkdir -p "$out/lib/bench"
cp -R "$pkg/Kamotsu.toml" "$pkg/src" "$out/lib/"
cp -R "$pkg/bench/Kamotsu.toml" "$pkg/bench/src" "$out/lib/bench/"
kamotsu --package "$out/lib" check
kamotsu --package "$out/lib" proof-coverage --report "$out/coverage.json"
kamotsu --package "$out/lib" test --native

b="$out/lib/bench"
bin="$b/target/release/verifiedbench"
printf '%s\n' '[capabilities]' 'allow = ["io", "time", "alloc"]' > "$b/Kotowari.toml"
kamotsu --package "$b" build --release --native-proofs --unreviewed
kamotsu --package "$b" verify --policy "$b/Kotowari.toml" --unreviewed "$bin.ofuda" "$bin"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
"$bin" > "$out/timings.txt"
cat "$out/timings.txt"
```

The [inference benchmark](bench/src/main.mkt) varies features, lengths
from 769 through 1,024 and budgets on every batch. Sparse inputs delay
saturation. Dense inputs hit it early. The checksum consumes every
field of each run. For each of the four patterns take the median of
16 alternating `full_ms / fast_ms` ratios. Measure allocation and filling
[separately](owned/README.md).

To check that the proofs catch errors, try these changes one at a time
in a disposable copy. Run `kamotsu --package "$out/lib" check` after
each change and expect `K0201`.

| Change | Expected open obligation |
| --- | --- |
| Use a demand coefficient of 3 in `deadline::tree_fast` | Exact cutoff postcondition |
| Stop when either channel reaches 255 in `forest::fast` | Saturation lemma precondition |
| Return 255 even when a later endpoint was invalid in `graph::validated_fast` | Invalid-input postcondition |
| Reverse the byte order in `repeat::packed` | Per-word postcondition |
