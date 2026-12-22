# Proving complete cleanup of boxed trees

A visitor can stop accumulating when both channel totals reach 255.
It still owns every box, including subtrees beyond the requested depth.
This example proves that a second, iterative loop finishes releasing
those boxes without a fixed limit on its iterations.

The [visitors](src/forest.mkt) consume a `Box<Tree>`. The three scoring methods return
`[supply, demand]` with the two sums capped independently at 255.

| Entry point | Traversal |
| --- | --- |
| `forest::full` | Visit both children in range, left first. |
| `forest::fast` | Start with the left child at a fork. Move a sole right child into the left slot to avoid a separate sibling transition. Stop accumulating when both sums reach 255. |
| `forest::right_first` | Prefer the right child at forks and apply the same stopping rule. |
| `forest::dispose` | Release the entire input without computing either sum. Return true on completion. |

## Two different depths

The runtime `depth: u64` controls which nodes contribute to the output.
Zero selects no nodes and one selects the root. The independent
`ghost bound: int` certifies a height that covers **all** nodes. It can
overestimate the height and is erased before execution. The [contract](src/forest.spec.mkt)
requires `cost(n, bound) >= 0`. A short bound gives a cost of −1, even
when the runtime depth is zero.

For a three-level tree with a checked height of three,
`forest::fast(tree, 1, 3)` reads the root's features and releases all
three levels. The caller proves the height as it builds the tree.
The [benchmark constructor](bench/src/main.mkt) maintains
`forest::work(q, i as int) >= 0` for each prefix. It calls
`forest::wrap_node` to certify a new parent from both child bounds.
This supplies the witness without a preliminary traversal.

## What the proof covers

A descent puts the previous frame in the current box's left link.
The right link holds the deferred sibling. A frame with a right child
hands that child to the next iteration. An exhausted frame detaches
its predecessor and checks that both child slots are empty before
the box goes out of scope.

For a covered subtree with `N` nodes and `R` nonempty right links,
the recursive cost definition counts `2*N + R` transitions. Each node
is entered and released once. Each right link adds one sibling
transition. During cleanup the [proof](src/forest.proof.mkt) accounts
for the active subtree and the pending frames separately. Every step
reduces their combined cost by exactly one. The loop exits only with
both roots empty. The optimized visitor can also eliminate a sibling
transition when it exchanges a sole right child with an empty left slot.

The mathematical measure and stack-height reconstruction are proof
data. Inference and cleanup allocate no auxiliary stack. Releasing the
input takes linear work even when the model saturates at its root.
The proof concerns Makoto source and its ownership operations. Native
stack behavior also depends on the trusted stage S0 backend. The
reduced-stack run below tests that behavior on Apple ARM64.
The [native frame checker](../learn-stack-bound/README.md) also checks
the compiled scoring visitor, the empty-link destructor and the
alignment-eight path through Makoto’s heap release wrapper. The bound
ends at the macOS `_free` stub. For a stack bound including allocation and reclamation while keeping
`Box<Tree>`, use [a reusable box pool](../learn-stack-reuse/README.md).
The [arena visitor](../learn-stack-arena/README.md)
includes allocator internals by reserving and releasing space in a
caller-supplied pool.

For a small test, `forest::audit(tree, depth, mode, bound)` first runs
a recursive reference, then compares both bytes with the selected
visitor. Modes 0 and 1 choose `full` and `fast`. Other modes choose
`right_first`. The audit uses call stack proportional to the visited
depth. Use the iterative entry points directly for deep inputs.

## Reproduce from the repository root

Place the Makoto 0.2 tools on the path. The temporary copy keeps local
policy, locks and release output outside the example.

```sh
set -e
out="$(mktemp -d)"
pkg=examples/learn-stack-drain
lib="$out/lib"
b="$lib/bench"
mkdir -p "$b"
cp -R "$pkg/Kamotsu.toml" "$pkg/src" "$lib/"
cp -R "$pkg/bench/Kamotsu.toml" "$pkg/bench/src" "$b/"
kamotsu --package "$lib" check
kamotsu --package "$lib" proof-coverage --report "$out/coverage.json"
kamotsu --package "$lib" test --native --sanitize

printf '%s\n' '[capabilities]' 'allow = ["io", "time", "alloc"]' > "$b/Kotowari.toml"
bin="$b/target/release/stackdrainbench"
kamotsu --package "$b" build --release --native-proofs --unreviewed
cp "$bin" "$out/first.bin"
cp "$bin.ofuda" "$out/first.ofuda"
kamotsu --package "$b" verify --policy "$b/Kotowari.toml" --unreviewed "$bin.ofuda" "$bin"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
cmp "$out/first.bin" "$bin"
cmp "$out/first.ofuda" "$bin.ofuda"
for trial in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$out/timings-$trial.csv"
done
wc -l "$out"/timings-*.csv
```

The library replayed **382 of 382** obligations under `makoto-linear/4`.
All 15 examples agreed across the interpreter, native build, AddressSanitizer
and ThreadSanitizer. The benchmark release replayed **433 of 433** obligations
in independent verification with search and cache disabled. The locked
rebuild matched both the executable and Ofuda byte for byte. These are
local unreviewed releases.

For negative controls, make one change at a time in a fresh temporary
copy and run `kamotsu check` on that copy. Each change was rejected
with `K0201`.

- Set the bound in the first `dispose` example to zero for its one-node tree.
- In `advance`, replace `q = mem_replace(&mut (*n).left, None);` with
  `q = None;`. The assertion that the released frame has no left child fails.
- In `cutoff`, allow either channel alone to authorize stopping.

## Native measurements

Each run checks 16 pairs per case, alternating which visitor runs first.
Every arm receives its own tree, built before the clock starts. Timings
include disposal. The driver checks the expected two bytes and compares
the packed results. All 432 pairs completed under a 512 KiB shell stack
limit across three runs. Trees have 524,288 levels. The two mirrored
cases add a saturating leaf opposite the long branch.

The table reports the median of the 48 paired `baseline_ms / candidate_ms`
ratios for each case. Values above one favor the candidate.

| Case | Baseline | Candidate | Median ratio |
| --- | --- | --- | ---: |
| Left chain | full | fast | 1.000 |
| Right chain | full | fast | 1.000 |
| Alternating sides | full | fast | 1.033 |
| Supply saturated | full | fast | 0.905 |
| Both saturated at root | full | fast | 1.167 |
| Depth limited to three | full | fast | 1.167 |
| Cleanup alone | full at depth zero | dispose | 0.944 |
| Saturating leaf on left | fast | right_first | 0.882 |
| Saturating leaf on right | fast | right_first | 1.225 |

These wall-clock measurements varied under concurrent load. The shorter
path for a sole right child saved a transition per link, with a median
ratio of 1.000 in this run. The largest measured gain came from visiting
the saturating right leaf first.
