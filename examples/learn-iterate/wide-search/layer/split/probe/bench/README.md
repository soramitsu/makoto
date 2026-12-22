# Bounded search around the split solver

[This Makoto driver](src/main.mkt) compares [probe](../README.md)
and [split](../../README.md) on the 59,049 log and cap pairs from
the [independent table oracle](../../bench/README.md). It reruns
`split::learn` and uses `layer::finish` with a 4,096-attempt budget
for the 108 cases that split leaves open. The companion package
checks these same reference answers. Every fit here must
pass `wander::check` on the original readings.

| Result | Pairs |
| --- | ---: |
| Split already decisive, probe agrees | 58,941 |
| Additional minimum found | 62 |
| Additional cap excluded | 46 |
| Still unresolved | 0 |

These checks cover five-row binary logs at caps one to three.
A larger input can still exhaust both budgets and leave a split
unresolved. See the [source examples](../src/probe.mkt).

## Native timing

We reuse the three 14-row, cap-three workloads in the
[split benchmark](../../bench/README.md). The two slow cases
need 24,068 and 14,231 ticket attempts respectively without
splitting. The early fit needs only 15. With 14 rows the initial
probe allows 28 attempts. A failed probe adds work before splitting.
Each of these three workloads is settled before the final retry.

| ID | Outcome | Split µs | Probe µs | Median paired ratio | Probe wins |
| --- | --- | ---: | ---: | ---: | ---: |
| 0 | Impossible suffix | 13.2 | 17.1 | 0.945 | 18/36 |
| 1 | Late fit | 20.3 | 20.4 | 0.953 | 17/36 |
| 2 | Early fit | 20.3 | 2.82 | 6.45 | 35/36 |

Times are median microseconds per solve across 36 paired batches.
Each batch includes workspace setup and answer checks. We divide
the elapsed time by the batch size and compute the split-to-probe
ratio within each pair. Ratios above one favor probe. Three runs
of the release executable each alternate the order over 12 pairs
per workload. The smallest batch took 19 ms on a millisecond
clock. The Apple M2 Ultra host ran macOS 27.3 under heavy shared
load. Each launch used a 512 KiB stack limit.

The early fit sped up in 35 of 36 pairs. Its per-launch median
ratios ranged from 4.32 to 8.38. Both slow controls still
required splitting. The initial probe did extra work there,
and the individual runs disagreed on which solver was faster.

The stage S0 unreviewed release replayed all 3,138 proof
obligations including 110 in the driver. Verification against
the checkout replayed all goals without cache or search and
reproduced the binary with the trusted native backend. The
locked rebuild reproduced the binary and Ofuda hashes.
All 105 tests and examples agreed across interpreter, checked
native, ASan and TSan. Interpreter coverage reached 75 of 149
executable driver lines. The full comparison and timing loops
run in the release executable.

## Reproduce

With the Makoto 0.2 tools on `PATH`, run from the repository root.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan" KAMOTSU_JOBS=3
src=examples/learn-iterate/wide-search
for d in . packing window unit free stream stream/replay layer layer/split layer/split/probe layer/split/probe/bench
do
    mkdir -p "$out/$d"
    cp -R "$src/$d/src" "$src/$d/Kamotsu.toml" "$out/$d/"
done
b="$out/layer/split/probe/bench"
kamotsu --package "$b" fmt --check
kamotsu --package "$b" test --native --sanitize --coverage-report "$out/lines.info"
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/probebench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha"
kamotsu --package "$b" build --release --native-proofs --unreviewed --locked
shasum -a 256 -c "$out/first.sha"
printf '%s\n' '[capabilities]' 'allow = ["io","time"]' > "$out/policy.toml"
kamotsu --package "$src/layer/split/probe/bench" verify --unreviewed --policy "$out/policy.toml" "$bin.ofuda" "$bin"
for trial in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$out/timing$trial"
done
```

Run the companion oracle as well to check the reference answers
directly against transition and output tables. The `cases` line
lists counts in the first table's order. Following lines give
workload ID, pair index, repetition counts for split and probe,
then elapsed milliseconds for split and probe.
