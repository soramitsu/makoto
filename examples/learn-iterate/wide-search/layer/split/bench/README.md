# Splitting one uncertain gap

[The native driver](src/main.mkt) compares [split](../README.md)
with [layer](../../README.md) on every five-row binary log with
readings `0`, `1` or `[0,1]` and four gaps of `1`, `2` or `[1,2]`.
Each of 19,683 logs is checked at caps one, two and three.
The oracle searches the space of all successor tables and
binary output maps on one to three states.
It starts at state zero and advances one tick at a time, keeping
all destinations compatible with the next observation. Relabeling
lets any initial state be state zero. This check uses neither
solver's orbit representation, pruning nor witness construction.

The first output line reports four disjoint counts.

| Decision | Log and cap pairs |
| --- | ---: |
| Already settled by `layer::learn` with `fast=true` | 57,369 |
| New minimum proved by `split::learn` | 810 |
| New exclusion proved by `split::learn` | 762 |
| Still unresolved after splitting | 108 |

Splitting settled 1,572 of 1,680 previously unresolved pairs (93.6%).
The driver checks each conclusive answer against the oracle and
replays every fit with `wander::check` on the original log.
A split result may remain open only with two or more uncertain
gaps here. Every remaining case passed the same checks after
`layer::finish` with a 4,096-attempt budget. This fallback can take
exponential time. The oracle is a finite regression check.
See the [public contracts](../src/split.spec.mkt) for the
guarantees on arbitrary inputs.

## Native timing

All three workloads require `layer::learn` to report uncertainty.
The first four readings `2 [0,1] [0,1] 2` at unit gaps force a
three-cycle under cap three. The next zero can land in either
bit position. Seven uninformative readings follow. Their gaps
and the gap to the first suffix bit are `[1,usize::MAX]`.
The last two readings are one tick apart.

| ID | Gap to zero | Suffix | Outcome | Ticket attempts | Ticket µs | Split µs | Split wins |
| --- | --- | --- | --- | ---: | ---: | ---: | ---: |
| 0 | [1,2] | 1 1 | Impossible | 24,068 | 2,344 | 25.5 | 36/36 |
| 1 | [2,4] | 0 1 | Late fit | 14,231 | 1,039 | 34.2 | 36/36 |
| 2 | [1,2] | 0 1 | Early fit | 15 | 2.82 | 24.2 | 0/36 |

A zero and two consecutive ones cannot occupy two bit positions.
A `0 1` suffix needs the first bit to be zero, so delay four in
case 1 or delay one in case 2 succeeds.
The [ticket search](../../../stream/replay/README.md)
has a budget of 1,000,000 attempts. In cases 0 and 1, it explores
many paths through the masked middle. In case 2, its first choice
works and the extra split passes cost time.

Times are median microseconds per solve from three launches with
12 alternating pairs of batches per case in each launch. Both
timings include scratch initialization and result checks. Each
batch is normalized by its own repetition count. The shortest
batch took 13 ms on a millisecond clock.

The Apple M2 Ultra host was heavily loaded, running macOS 27.3
with a 512 KiB stack limit for each launch. The median paired
ticket-to-split ratios were 104, 28 and 0.121 respectively.
These use the ratio within each pair before taking the median.
The direction was consistent across pairs. The magnitude varied
substantially, with per-launch median ratios in case 1 ranging
from 20 to 54.

The unreviewed stage S0 build replayed all 3,144 proof obligations,
including 175 from the driver. Verification against the checkout
replayed all 3,144 without cache or search and reproduced the
executable byte for byte using the trusted native backend.
The locked rebuild matched the binary and Ofuda hashes. The
interpreter, checked native, ASan and TSan agreed on 95 tests
and examples. Interpreter coverage reached 138 of 223 executable
driver lines. The release executable runs the full oracle and
timing loops.

## Reproduce

With the Makoto 0.2 tools on `PATH`, run from the repository root.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan" KAMOTSU_JOBS=3
src=examples/learn-iterate/wide-search
for d in . packing window unit free stream stream/replay layer layer/split layer/split/bench
do
    mkdir -p "$out/$d"
    cp -R "$src/$d/src" "$src/$d/Kamotsu.toml" "$out/$d/"
done
b="$out/layer/split/bench"
kamotsu --package "$b" fmt --check
kamotsu --package "$b" test --native --sanitize --coverage-report "$out/lines.info"
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/splitbench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha"
kamotsu --package "$b" build --release --native-proofs --unreviewed --locked
shasum -a 256 -c "$out/first.sha"
printf '%s\n' '[capabilities]' 'allow = ["io","time"]' > "$out/policy.toml"
kamotsu --package "$src/layer/split/bench" verify --unreviewed --policy "$out/policy.toml" "$bin.ofuda" "$bin"
for trial in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$out/timing$trial"
done
```

After the `cases` line, each row prints workload ID, pair index,
ticket attempts, minimum size (zero for rejection), repetitions
for ticket and split, then elapsed milliseconds for ticket and
split in that order.
