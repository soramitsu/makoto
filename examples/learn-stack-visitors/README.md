# Stack-safe depth-first traversal of indexed trees

Use this package when the nodes must remain available for another
prediction. It takes the same [`walk::Node`](../learn-inductive-visitors/src/walk.spec.mkt)
slice as the recursive reference. Each visitor returns clipped supply
and demand bytes. All five execute iteratively and allocate nothing.

| Entry point | Schedule |
| --- | --- |
| `dfs::full` | Visit the complete depth-limited tree, left first |
| `dfs::pruned` | Visit left first and stop when both bytes reach 255 |
| `dfs::reverse` | Visit right first and apply the same stopping rule |
| `dfs::compact` | Traverse a unary prefix in local variables, then choose a child order at the first fork |
| `dfs::stream` | Follow paths in locals even after forks, saving only the deferred sibling |

Pass the array, root index, depth and two equal-length, zero-filled
`usize` buffers. Each needs at least `depth` entries. On return the
buffers are zero-filled again, even after an early stop. A small
[example](src/dfs.mkt) uses fixed arrays. Use heap-backed buffers for
large depths as in the [benchmark](bench/src/main.mkt). A million levels
require about 16 MB for the two buffers on a 64-bit machine. The call
stack stays constant.

```makoto
use walk::Node;

let nodes = [
    Node { supply: 2, demand: 4, left: 1, right: 1 },
    Node { supply: 9, demand: 7, left: 2, right: 2 },
];
let mut indices = [0usize; 2];
let mut depths = [0usize; 2];
let result = dfs::compact(&nodes, 0, 2, &mut indices, &mut depths);
```

Here the shared leaf contributes twice and the result is `[20, 18]`.
A zero depth or out-of-range root contributes nothing. Each traversed
edge consumes one level. Cycles have finite depth-limited semantics,
and the number of distinct paths can still be exponential.

## Proof

The [contracts](src/dfs.spec.mkt) refer directly to the earlier
`walk::value` specification for every index, depth and input shape
with the stated workspace. `dfs::equivalent` runs all five schedules
and proves the two output bytes and post-state of both buffers agree.

- `mass` measures the raw sum of each channel. Its third mode counts
  unprocessed node visits using mathematical integers. This count is
  erased from execution. A step consumes exactly one even if it pushes
  two children.
- A frame at stack index `j` has at most `capacity - j` levels left.
  This reserves room for a pending sibling on each descent.
- The [lemmas](src/dfs.proof.mkt) prove that clipping the raw sum
  matches clipping after each addition. The processed total plus the
  pending frames retains the same clipped value. Any remaining
  contribution is nonnegative, so either traversal can stop at
  `[255, 255]`.
- `compact` preserves the same invariant before the first fork.
  It passes its partial totals to the stack traversal. It tries the
  right child first if the partial result, current node and that
  child's payload already close both channels.
- `stream` shares the unary prefix with `compact`. At a fork it keeps
  the next child in a local cursor. It pushes the other child only if
  it is present and in range. With `t` siblings saved and `d` remaining
  levels, `d + t` never exceeds the buffer length. The termination
  measure is twice the number of outstanding nodes plus `t`. A visit
  removes a node while adding at most one sibling. A pop reduces `t`
  without changing the outstanding node count. Both visitors use
  the same cleanup loop, which clears one saved frame per iteration.

See [the native frame check](../learn-stack-bound/README.md) for the
generated ARM64 dispatch, including both scratch-clearing loops.

## Run from the repository root

Put the Makoto 0.2 tools on your path. The commands use a disposable
package so release locks and local review policy stay outside the source
directory.

```sh
set -e
out="$(mktemp -d)"
pkg=examples/learn-stack-visitors
mkdir -p "$out/lib/bench" "$out/learn-inductive-visitors"
dep=examples/learn-inductive-visitors
cp -R "$dep/Kamotsu.toml" "$dep/src" "$out/learn-inductive-visitors/"
cp -R "$pkg/Kamotsu.toml" "$pkg/src" "$out/lib/"
cp -R "$pkg/bench/Kamotsu.toml" "$pkg/bench/src" "$out/lib/bench/"
kamotsu --package "$out/lib" check
kamotsu --package "$out/lib" proof-coverage --report "$out/coverage.json"
kamotsu --package "$out/lib" test --native

b="$out/lib/bench"
bin="$b/target/release/stackbench"
printf '%s\n' '[capabilities]' 'allow = ["io", "time", "alloc"]' > "$b/Kotowari.toml"
kamotsu --package "$b" build --release --native-proofs --unreviewed
kamotsu --package "$b" verify --policy "$b/Kotowari.toml" --unreviewed "$bin.ofuda" "$bin"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
(ulimit -s 512 && "$bin") > "$out/timings.txt"
cat "$out/timings.txt"
```

The benchmark runs 16 alternating pairs per shape and checks results
and scratch restoration separately. It includes a 131,073-node path
with a distinctive final contribution, a one-million-step cycle,
mirrored early exits and a handoff from a unary path to a fork.
The ratio `baseline_ms / candidate_ms` favors the candidate above one.
The stack limit applies to the release executable. The compiler and
interpreter can use their normal limits.

## Choosing a traversal

The driver also measures `compact` against `stream` for each shape.
On the measured ARM64 release, the median paired ratios and number of
strict wins for `stream` across 16 alternating pairs were as follows.

| Input | Compact time / stream time | Stream wins |
| --- | ---: | ---: |
| 131,073 nodes, one fork per 1,024 levels | 2.15× | 13 |
| 131,071 deferred siblings erased at saturation | 1.22× | 9 |
| 131,071 deferred siblings visited | 0.95× | 8 |
| 131,073 nodes, no forks | 1.00× | 4 |
| Million-step unary cycle | 1.00× | 6 |
| Complete tree, one saturated channel | 0.79× | 5 |

Both variants return identical results on these cases and on the
mirrored fork tests. The driver checks the entire scratch space outside
the timing window. Timings were noisy on the shared host. Start with
`stream` for sparse forks, and measure both options on a representative
batch before changing a dense-tree deployment.
