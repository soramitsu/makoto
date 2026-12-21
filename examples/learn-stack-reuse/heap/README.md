# Timing the complete box lifecycle

The [native driver](src/main.mkt) measures the cost of allocating and
dropping `Box<Tree>` values as well as constructing, scoring and
reclaiming each tree. Both clocks surround the complete schedule.

- **Fresh** provisions an exact-size pool with `box_try_new` for every
  query, performs one turn and dismantles the pool.
- **Reuse** provisions once per batch, performs all turns and dismantles
  the same pool once. A failed provision triggers iterative cleanup of
  the boxes already obtained. A failed check invalidates the run.

Each turn fills the pool, attempts one extra allocation while the tree
is live, then consumes the tree with the [parent library](../README.md).
The unpruned traversal scores all nodes. The pruned traversal recycles
unary nodes early and skips scoring once both channels saturate. It
still reclaims every node. The benchmark verifies both bytes on every
query against the known leaf and root values. It also compares rolling
checksums and checks both traversal modes on the same input.

## Reproduction

Run from the repository root with Makoto 0.2 on your path.

```sh
set -e
out="$(mktemp -d)"
src=examples/learn-stack-reuse
b="$out/heap"
mkdir -p "$b"
cp -R "$src/Kamotsu.toml" "$src/src" "$out/"
cp -R "$src/heap/Kamotsu.toml" "$src/heap/src" "$b/"
kamotsu --package "$b" check
kamotsu --package "$b" proof-coverage --report "$out/coverage.json"
kamotsu --package "$b" test --native --sanitize
printf '%s\n' '[capabilities]' 'allow = ["io", "time", "alloc"]' > "$out/timing.toml"
bin="$b/target/release/heapbench"
kamotsu --package "$b" build --release --native-proofs --unreviewed
kamotsu --package "$b" verify --policy "$out/timing.toml" --unreviewed "$bin.ofuda" "$bin"
cp "$bin" "$out/first"
cp "$bin.ofuda" "$out/first.ofuda"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
cmp "$bin" "$out/first"
cmp "$bin.ofuda" "$out/first.ofuda"
for run in 1 2 3; do
    (ulimit -s 512 && "$bin") > "$out/timings.$run"
done
wc -l "$out"/timings.*
```

All 521 proof obligations replayed. The 15 tests and examples agreed
with the interpreter in ordinary native, AddressSanitizer and
ThreadSanitizer runs. Three new tests exercise an empty pool, repeated
use of a single slot and recovery after saturation. In a scratch copy,
passing zero to shutdown after a successful nonempty batch left the
free-list precondition open and `kamotsu check` rejected the program.
The release verified and the locked rebuild matched the binary and its
Ofuda byte for byte.

## Native measurements

The table covers three macOS Arm64 runs with a 512 KiB stack limit.
Each workload has 12 pairs per run, alternating which schedule goes
first. Kind 2 alternates left and right links. Kind 4 uses the same
shape and saturates both channels at the root. Times are median
milliseconds per batch. Speedups are medians of paired
`fresh_ms / reuse_ms` ratios.

| Kind | Traversal | Nodes | Calls | Fresh ms | Reuse ms | Speedup | Reuse wins |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | Full | 31 | 65,536 | 111.5 | 14 | 5.83× | 36/36 |
| 2 | Pruned | 31 | 65,536 | 156 | 8.5 | 17.85× | 35/36 |
| 2 | Full | 131,072 | 16 | 174 | 41.5 | 4.23× | 34/36 |
| 2 | Pruned | 131,072 | 16 | 166.5 | 19 | 6.88× | 35/36 |
| 4 | Full | 131,072 | 16 | 156 | 27.5 | 4.62× | 34/36 |
| 4 | Pruned | 131,072 | 16 | 135.5 | 14 | 8.05× | 34/36 |

All 216 pairs matched. Reuse won 208. The shortest timed batch took
6 ms and the host was busy. The stack limit is an execution check.
The parent library's static frame analysis covers specific compiled
entries and makes no bound on the system allocator.
