# Native adaptive tree benchmark

This [Makoto driver](src/main.mkt) compares the same graph and score
semantics using four schedules.

1. [`dfs::stream`](../../../learn-stack-visitors/README.md) uses two
   zeroed index slices for deferred siblings and stops on saturation.
2. [`dag::predict`](../../README.md) checks every edge, computes every
   score once and clears the table.
3. [`adaptive::predict`](../README.md) checks the entire graph and
   clears the supplied workspace even when it finishes streaming early.
4. [`adaptive::ready`](../README.md) reuses an already checked graph
   with an already cleared table. It preserves those conditions.
   Initial validation and clearing are outside its timed batches.

The four-node oracle enumerates all 576 forward edge patterns for
each of two payload assignments. In each of 1,152 graphs, both new
entry points must equal the independent recursive reference at all
four internal roots and one missing root. The checked path starts
each query with a deliberately dirty slot. The driver also examines
every restored slot.

The larger fixtures use caller-owned heap buffers allocated before
measurement. The driver checks each returned result in the timed
loop and checks restored workspaces again after the last batch.
One launch rotates the first schedule across four trials. A skipped
schedule prints zero milliseconds. Every requested measurement must
take at least one millisecond for a successful exit.

| Shape ID | Nodes | Expected supply, demand | Stream calls | DAG calls | Checked calls | Ready calls |
| --- | ---: | --- | ---: | ---: | ---: | ---: |
| 1, path | 262,145 | 5, 7 | 32 | 16 | 32 | 32 |
| 2, saturated root | 4,096 | 255, 255 | 8,388,608 | 2,048 | 8,192 | 8,388,608 |
| 0, repeated links | 18 | 255, 1 | 20 | 262,144 | 262,144 | 262,144 |
| 0, repeated links | 262,145 | 255, 1 | 0 | 16 | 16 | 16 |

Every possible pair of child slots in the repeated-link workload
names the same next node until the leaf. The 18-node case represents
262,143 streamed visits. The last workload omits the exponentially
expanding stream. These shapes match those in the
[earlier benchmark](../../bench/README.md).

## Measurements

Three launches on an Apple M2 Ultra with a 512 KiB process stack
verified all 1,152 graph assignments and 5,760 queries per launch
with each adaptive entry point. Median wall times in microseconds
per call use 12 batches per available schedule, dividing each batch
duration by its own repetition count.

| Workload | DFS stream | DAG | Adaptive checked | Adaptive ready |
| --- | ---: | ---: | ---: | ---: |
| Path, 262,145 nodes | 7,641 | 27,063 | 13,031 | 10,094 |
| Saturated root, 4,096 nodes | 0.0451 | 396.97 | 46.63 | 0.0341 |
| Repeated links, 18 nodes | 29,550 | 1.394 | 1.423 | 1.406 |
| Repeated links, 262,145 nodes | skipped | 22,531 | 30,406 | 34,406 |

The checked adaptive entry point took about half the DAG time on a
path and about one eighth on a saturated root. Reusing validation
makes the saturated query constant time. DFS retained the lowest
path median. The DAG entry had the lowest medians on the shared
fixtures. On those inputs both adaptive variants dispatch to the
same DAG routine after checking a single node. Host load exceeded
400 during this run. For example, deep DAG batches ranged from
19 to 649 ms. Rerun on the target machine before using these ratios.

## Qualification

The unreviewed stage S0 release replayed all 1,400 native obligations
including dependencies. Independent verification reproduced the same
executable and replayed every obligation. The trusted base includes
the native backend and runtime named in the Ofuda. The interpreter,
checked native, ASan and TSan agreed on all 64 tests and examples.
Interpreter coverage was 34/156 executable driver lines. The release
exercises allocation, the full grid and timings in native `main`.

## Reproduce

Start at the repository root with the pinned Makoto 0.2 executables
on `PATH`. Use staging copies to keep locks and build artifacts out
of the examples.

```sh
set -e
out="$(mktemp -d)"
export ELAN_HOME="$out/no-elan" KAMOTSU_EVIDENCE_CACHE=off KAMOTSU_JOBS=3
for part in learn-inductive-visitors learn-stack-visitors learn-stack-dag learn-stack-dag/adaptive learn-stack-dag/adaptive/bench
do
    mkdir -p "$out/$part"
    cp -R "examples/$part/src" "examples/$part/Kamotsu.toml" "$out/$part/"
done
lib="$out/learn-stack-dag/adaptive"
b="$lib/bench"
for pkg in "$lib" "$b"
do
    kamotsu --package "$pkg" fmt --check
    kamotsu --package "$pkg" test --native --sanitize --coverage-report "$pkg/lines.info" > "$pkg/test.log" 2>&1 || { cat "$pkg/test.log"; exit 1; }
    cat "$pkg/test.log"
    if grep -q 'result differs' "$pkg/test.log"; then exit 1; fi
done
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/adaptbench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha"
printf '%s\n' '[capabilities]' 'allow = ["io","time","alloc"]' > "$out/bench.toml"
kamotsu --package examples/learn-stack-dag/adaptive/bench verify --policy "$out/bench.toml" --unreviewed "$bin.ofuda" "$bin"
shasum -a 256 -c "$out/first.sha"
for i in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$out/run$i"
    grep -Fx 'verified 1152 5760' "$out/run$i"
    cat "$out/run$i"
done
```
