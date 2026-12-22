# Two uncertain arrivals on a five-state cycle

The [native Makoto driver](src/main.mkt) tests [pairs](../README.md)
against an independent oracle. It also runs [capped](../../README.md),
[blocks](../../../../../blocks/README.md),
[bands](../../../../../bands/README.md) and
[ticket](../../../../../../stream/replay/README.md) on each log.
Each fit must pass `wander::check` on the original readings and time
windows. Each exclusion and each claimed minimum must match the
oracle. The run also fails on invalid output, ticket exhausting its
million-attempt budget, or pairs losing a decision from capped or
blocks.

## Family and oracle

Every log starts with six observations at consecutive ticks.

```text
4   [0,1]   [0,1]   [2,3]   [2,3]   4
```

The first return to a state emitting 4 takes five steps. The first
five states must all differ. Repeating one sooner would let the
deterministic machine reach a state emitting 4 before tick five.
With a cap of five, tick five must return to the initial state. Thus
every feasible log has minimum five and exactly this cycle shape.

The driver then varies four choices independently.

* Observe 0, then 2. Each gap ends at `usize::MAX` and starts at
  1, 2, 3, `usize::MAX - 1` or `usize::MAX`.
* Insert zero to four fully masked observations. Each gap ranges
  from 1 to `usize::MAX`.
* Observe a pair of bits from {0, 1} and another from {2, 3}.
  Adjacent readings in each pair are one tick apart. All 16 suffixes
  occur, including repeated labels.
* Enter the suffix after one tick or any positive delay. The
  transition between pairs allows any positive delay.

For each log, `minimum` tries all 16 assignments of point sensors
to the four non-marker positions. A feasible interval sensor can
always be replaced by a point in its intersection of readings.
`generates` propagates all reachable positions, keeping the labels
fixed across visits. It reduces the first delay modulo five, then
checks up to five consecutive destinations. Any longer interval
repeats these destinations. This works even for an exact maximum
delay, without adding to the original delay. No transition, cutoff
or reconstruction routine from the solvers enters this oracle.

## Results

The `cycles` line first partitions the 4,000 logs by which solver
decides them. Its final number separately counts open band splits.

| Capped decides | Blocks adds | Pair fits | Pair exclusions | Open |
| ---: | ---: | ---: | ---: | ---: |
| 3,832 | 11 | 22 | 135 | 0 |

Capped left 168 logs open. Blocks settled 11 of them.
The additional search in pairs settled 157 more cases. The separate
band splitter left 405 logs unresolved. The ticket reference agreed
with the oracle on every log. These counts apply to this finite
family. Outside it, status 3 still means the solver could not decide.

## Native benchmarks

Each workload has four masked readings, 16 rows in all. The second
anchor starts at delay 1. Only ID 1 requires exactly one tick to
enter the suffix. The others allow any positive delay.

| ID | Outcome | First anchor starts | Suffix | Ticket µs | Capped µs | Pairs µs | Ticket / pairs |
| --- | --- | ---: | --- | ---: | ---: | ---: | ---: |
| 0 | Exclusion | 1 | 0033 | 4098.96 | 502.93 open | 842.45 | 4.92× |
| 1 | Late fit | 2 | 0123 | 378.42 | 518.55 open | 678.39 | 0.50× |
| 2 | Early fit | 1 | 0123 | 6.99 | 7.45 | 7.80 | 0.91× |
| 3 | Blocks fit | 2 | 0123 | 1443.75 | 592.77 open | 6.77 | 192.72× |

Both capped and blocks left IDs 0 and 1 open. Two consecutive
threes consume both high positions in ID 0, leaving nowhere for
the observed two. ID 1 needs the zero at position one on the cycle.
With the first gap starting at two, the earliest compatible arrival
is tick six after the marker. Greedily taking one tick at each mask
would miss the next zero. Relaxing the gap before the suffix in ID 3
lets blocks match the entire log. ID 2 is the early-fit control.

Ticket used 35,665, 3,342, 20 and 10,339 attempts in ID order.
Pairs beat ticket in 36, 9, 17 and 36 of the 36 trials respectively.
On the early fit pairs beat capped in 18 trials, with a median
paired ratio of 0.95× for capped over pairs. On the three other
workloads capped spent its final 512 attempts without a decision.
On ID 1 the pair search found a fit that capped missed. Ticket was faster.

The timing lines give workload ID and trial number followed by three
groups of numbers. Each group lists pairs, capped and ticket in that
order. The groups give the work counters from the stage that returned
each answer, repetitions and milliseconds. Counters can use different
units. Each solve checks the result and counter. Each fit checks the path
and sensors. The oracle runs outside the timed batches.

The table reports median microseconds per solve and the median
within-trial ratio. Each launch used all six batch orders twice.
Three launches on an Apple M2 Ultra with a 512 KiB stack gave 36
trials per workload. The shortest batch took 20 ms. The host was
under heavy load, so timings may vary.

## Qualification

The stage S0 release replayed 4,073 obligations under
`makoto-linear/4`, including 258 in this driver. The release is
unreviewed and the native backend remains trusted. Independent
verification against the published sources regenerated the executable
and replayed every goal. A locked rebuild reproduced both hashes.

The interpreter, checked native build, ASan and TSan agreed on
132 tests and examples. The interpreter covered 121/229 executable
driver lines. Its short cases exercise all five implementations.
The release executable runs the full grid and timing loops.

## Reproduce

With the pinned Makoto 0.2 tools on `PATH`, run from the repository
root.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan" KAMOTSU_JOBS=3
src=examples/learn-iterate/wide-search
for d in . packing window unit free stream stream/replay layer layer/blocks layer/split layer/split/probe layer/bands layer/split/probe/capped layer/split/probe/capped/pairs layer/split/probe/capped/pairs/bench
do
    mkdir -p "$out/$d"
    cp -R "$src/$d/src" "$src/$d/Kamotsu.toml" "$out/$d/"
done
b="$out/layer/split/probe/capped/pairs/bench"
kamotsu --package "$b" fmt --check
kamotsu --package "$b" test --native --sanitize --coverage-report "$out/lines.info" > "$out/test.log" 2>&1 || { cat "$out/test.log"; exit 1; }
cat "$out/test.log"
if grep -q 'result differs' "$out/test.log"; then exit 1; fi
kamotsu --package "$b" build --release --unreviewed --native-proofs
bin="$b/target/release/pairbench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha"
kamotsu --package "$b" build --release --unreviewed --native-proofs --locked
shasum -a 256 -c "$out/first.sha"
printf '%s\n' '[capabilities]' 'allow = ["io","time"]' > "$out/policy.toml"
kamotsu --package "$src/layer/split/probe/capped/pairs/bench" verify --unreviewed --policy "$out/policy.toml" "$bin.ofuda" "$bin"
for i in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$out/time$i"
    grep -Fx 'cycles 3832 11 22 135 0 405' "$out/time$i"
    cat "$out/time$i"
done
```
