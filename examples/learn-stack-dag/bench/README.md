# Native benchmark for shared tree inference

[`main.mkt`](src/main.mkt) exercises the real single-root API
including its output cleanup. The baseline is the iterative
[`dfs::stream`](../../learn-stack-visitors/README.md) visitor.
Both calls borrow their inputs and preallocated workspaces.
Heap allocation, graph construction, printing and independent
workspace checks are outside the timed loops.

The release checks 576 four-node graphs, two payload assignments
each and all four roots. At index i there are 4 − i choices per
edge including a missing link. The product of the squared choice
counts is 576. Both bytes in every table row must match
`walk::full` at depth four. A second comparison checks the
cleaning prediction at root zero against the recursive reference
at depth nine. The reference runs only on small graphs. The
driver also checks every timed result against its expected bytes.

| Shape | Nodes | Meaning | Expected |
| --- | ---: | --- | --- |
| 0 | 18 | Both child slots name the next node | [255,1] |
| 1 | 262,145 | A single path to a contributing leaf | [5,7] |
| 2 | 4,096 | The root saturates both channels | [255,255] |
| 0 | 262,145 | Repeated links at every level | [255,1] |

The last row omits the path-expanding baseline. Its zero repetition
count means the baseline was skipped. Output columns are shape,
nodes, trial, stream repetitions, prediction repetitions, stream
milliseconds and prediction milliseconds. Each trial alternates
which implementation runs first. A failed answer or a nonpositive
timing for a requested batch causes a nonzero exit.

## Measurements

Three Apple M2 Ultra launches with 512 KiB process stacks checked
all 1,152 graphs and all 4,608 root values each. Each timed
workload ran 18 batches per available schedule. The table shows
the median batch duration divided by its repetition count.

| Workload | Stream calls per batch | Predict calls per batch | Stream µs | Predict µs |
| --- | ---: | ---: | ---: | ---: |
| Shared, 18 nodes | 20 | 262,144 | 24,925 | 1.27 |
| Path, 262,145 nodes | 16 | 16 | 3,469 | 26,031 |
| Saturated root, 4,096 nodes | 2,097,152 | 1,024 | 0.0064 | 386 |
| Shared, 262,145 nodes | 0 | 16 | — | 21,625 |

The shared 18-node input represents 262,143 visits in the baseline.
On a single path the table has little to reuse. A saturated root
allows the baseline to stop immediately. The table builder still
validates the entire slice and clears its workspace. The machine
was heavily loaded. For example, the 16-prediction path batches
took 131–575 ms, so these numbers are illustrative.

All 1,116 release goals replayed. The independent verifier regenerated
the executable byte for byte and replayed every goal. A locked
rebuild also reproduced the executable and its Ofuda. All 53 cases
agreed in the interpreter, checked native build, ASan and TSan.
Interpreter coverage was 33/143 local lines. Allocation, timing
and the full comparison grid run in native `main`. See the
[clock-free audit](../audit/README.md) for machine stack accounting.

## Reproduce

Use the pinned Makoto 0.2 tools from the repository root.
The commands stage a private copy before writing any locks.

```sh
set -e
out="$(mktemp -d)"
export ELAN_HOME="$out/no-elan" KAMOTSU_EVIDENCE_CACHE=off KAMOTSU_JOBS=3
for p in learn-inductive-visitors learn-stack-visitors learn-stack-dag learn-stack-dag/bench learn-stack-bound learn-stack-bound/cli
do
    mkdir -p "$out/$p"
    cp -R "examples/$p/src" "examples/$p/Kamotsu.toml" "$out/$p/"
done
d="$out/learn-stack-dag"
b="$d/bench"
for pkg in "$d" "$b"
do
    kamotsu --package "$pkg" fmt --check
    kamotsu --package "$pkg" test --native --sanitize --coverage-report "$pkg/lines.info" > "$pkg/test.log" 2>&1 || { cat "$pkg/test.log"; exit 1; }
    cat "$pkg/test.log"
    if grep -q 'result differs' "$pkg/test.log"; then exit 1; fi
done
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/dagbench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha"
kamotsu --package "$b" build --release --native-proofs --locked --unreviewed
shasum -a 256 -c "$out/first.sha"
printf '%s\n' '[capabilities]' 'allow = ["io","time","alloc"]' > "$out/bench.toml"
kamotsu --package examples/learn-stack-dag/bench verify --policy "$out/bench.toml" --unreviewed "$bin.ofuda" "$bin"
for i in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$out/time$i"
    grep -Fx 'verified 1152 4608' "$out/time$i"
    cat "$out/time$i"
done
```
