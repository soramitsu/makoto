# Sparse readings over many hidden states

[`spacedstate::learn`](src/spacedstate.mkt) handles any nonempty
slice of hidden states that fits in memory. It infers hidden trajectories
and unknown transient sensor values from a noisy log, with an unknown
start and independent delay intervals. State indices use `usize`, with
one cell per state in each of two score vectors. There is no packed
transition code, state bit mask or eight-state limit.

The input includes a **calibration**. For each state the caller knows
the result of one noiseless transition. The induced directed graph may
branch inward, merge, have any number of components or contain cycles.
The one-step law is fixed by this calibration. To search all updates and
all sensor maps on small state spaces, see
[blind-jitter](../blind-jitter/README.md).

## Example

A three-state chain advances from 0 to 1 to 2 and stays in 2. Only the
last state has a known sensor value, −7. The readings are 91, −7 and 33,
one to three ticks apart. The last report must come from 2 and therefore
uses the single permitted error. The first report must come from 1,
revealing its sensor value and the initial state.

```makoto
use spacedstate::Node;
use spacedstate::Reading;
use spacedstate::Query;
use spacedstate::Hop;

fn identify() -> bool {
    let nodes = [
        Node { next: 1, rank: 0, open: true, value: 0 },
        Node { next: 2, rank: 1, open: true, value: 0 },
        Node { next: 2, rank: 2, open: false, value: -7 },
    ];
    let log = [
        Reading { lo: 1, hi: 2, value: 91 },
        Reading { lo: 1, hi: 2, value: -7 },
        Reading { lo: 1, hi: 3, value: 33 },
    ];
    let q = Query { tick: 5, hidden: false };
    let mut score = [0usize; 3];
    let mut work = [0usize; 3];
    let mut path = [Hop { source: 0, delay: 0 }; 3];
    let mut labels = [0i64; 3];
    let f = spacedstate::learn(&log, &nodes, 1, q, true, &mut score, &mut work);
    if f.status != 2 || f.first.prediction != -7 {
        return false;
    }
    let ok = spacedstate::reconstruct(&log, &nodes, 1, q, f.first, true,
        &mut score, &mut work, &mut path, &mut labels);
    ok && path[0].source == 0 && path[0].delay == 1 && labels[1] == 91
}
```

The [native examples](src/spacedstate.mkt) run the chain under both
schedules. They also test conflicting sensor completions for the same
path, hidden-state ambiguity on a cycle, impossible budgets, malformed
calibrations, invalid horizons and gaps, short scratch arrays and
out-of-range witness predictions.

## Model and API

Every `Node` has a calibrated destination `next`. States with
`open: false` always emit their supplied `value`. Each open state may
emit **any one i64**. Values may coincide across states. The `value`
field on an open state only supplies a default for unused assignments.

Ranks are certificates checked against every edge at runtime. Ranks
never decrease, and every edge leaving an open state must increase rank.
Thus each open state is transient and can occur at most once in a
trajectory. Give all states rank zero if every sensor is known.
Unknown sensors on cycles are rejected. This is the restriction that
lets the algorithm learn every open state independently without listing
possible sensor maps.

Each observation's `lo` and `hi` give an inclusive number of ticks from
the preceding reading, or from the unknown start for the first one.
Require `0 < lo <= hi < usize::MAX`. The positive forecast horizon
`Query.tick` starts after the final reading or at the start of an empty
log. Positive gaps keep different observations and the query from
sharing a visit to an open state. Noise is counted in whole mismatched
sensor readings against one global budget.

Pass two independent `usize` slices of length `nodes.len()` to each
operation. Their initial contents are ignored. The `fast` argument
selects the optimized schedule. The result statuses are as follows.

| Status | Meaning |
| --- | --- |
| 0 | Invalid calibration, gaps, input lengths or query |
| 1 | No trajectory and sensor assignment fit the error budget |
| 2 | Every in-budget explanation predicts `first.prediction` |
| 3 | `first` and `second` give distinct attainable predictions |

Each `Witness` contains the state after the final reading and an
`i128` forecast. With `hidden: true` this is the future state index.
Otherwise it is the future emission. For an unknown future emission the
learner can return two witnesses sharing a final state and differing only
in their assignments. It uses 0 and 1 as concrete examples. Any signed
64-bit value is admissible in that case.

Use `trace` to recover one `Hop` per report. Each hop records the
source and actual elapsed ticks. The destination is the next source
or the witness state for the final hop. With no reports the witness
state is the initial state. Use `reconstruct` to additionally recover
a complete sensor table in a node-length `i64` slice. These functions
return false for invalid explanations or dimensions. Each reconstructed
table and path is one explanation. They need not be uniquely identified
even when the answer is forced.

## Search and proofs

For each possible ending state, the rolling dynamic program computes
the minimum error count after each prefix. All starting states have
cost zero. For every predecessor, an allowed gap must actually reach
the destination. The local cost is one for a mismatched known sensor
and zero otherwise. An open state can always match its unique reading.
Unreachable states have cost `log.len() + 1` and are excluded even if
the budget is larger.

The [specification](src/spacedstate.spec.mkt) uses mathematical integers
for recursive fuel. The [proofs](src/spacedstate.proof.mkt) include the
following results.

- `rise` and `no_repeat` show that no open state is revisited. This also
  separates an open forecast from earlier reports.
- `bound` and `score_bound` give a lower bound for any legal schedule,
  initial state and sensor map extending the calibration.
- `attained` proves a backtracked path realizes the minimum score.
  The `reconstruct` contract additionally proves the returned labels
  realize the requested forecast with actual Hamming loss within budget.
- `agreement` quantifies over all admissible paths and sensor completions.
  Any in-budget explanation rules out status 1 and agrees with status 2.
  Status 3 supplies two conflicting witnesses that can be reconstructed.

## Propagating a source once

The reference (`fast = false`) now runs the previous optimized
algorithm. For each destination it scans eligible predecessors, skips
impossible rank combinations and costs that cannot improve the current
best, and walks each candidate's orbit incrementally until a hit or a
trapped self-loop. These are the same reference computations used for
the paired timings below.

With `fast = true`, `spread` initializes one output row to unreachable.
For each reachable source, `walk` jumps to the beginning of its delay
window, then offers the cost to **all** destinations along a single
walk. `scatter` proves that updating just the visited cell leaves the
other costs correct. Once two visits inside the window coincide, the
deterministic suffix can only repeat. The `period` and `finish` lemmas
justify closing that source without visiting the remaining ticks.

Large lower bounds and forecast horizons use `seek`. It compares states
against an anchor at successively wider intervals. When it detects a
cycle, `skip` doubles a block of complete periods while it fits in the
remaining horizon, takes that block and repeats. This preserves the
state even at `usize::MAX` without multiplying a count by a period.
Backtracking uses the same skipping rule while retaining the first
legal delay. The optimized forward pass and the reference are checked
against the same minimum-cost recurrence.

For `D` states, `R` reports and maximum upper gap `H`, a conservative
forward bound in **transition steps** is `R D H` for source propagation
and `R D² H` for the reference. These exclude forecasts, bookkeeping
and arithmetic on skipped blocks. Cycles can shorten the actual walks
considerably. Both schedules use two score vectors of length `D`.
Backtracking recomputes prefixes and can add another factor of `R` in
time to keep storage linear.

## Native benchmark

The [driver](bench/src/main.mkt) creates a nonlinear chain. From state
`i` the process jumps two states when `i % 7 == 5` and the jump stays
in range. Otherwise it advances one state. The final state stays put.
All transient sensors are open, and the sink label alternates between
11 and 37. Each process first checks recovery of hidden state 64 on a
65-state input, including in the interpreter and sanitizer examples.

In the first three cases the reports are 81, −2 and −19.

| Case | States | Gap 1 | Gap 2 | Gap 3 | Error budget |
| --- | ---: | --- | --- | --- | ---: |
| Clean | 129 | [2, 4] | [3, 6] | [3, 7] | 0 |
| Noisy | 129 | [2, 4] | [3, 6] | [129, 131] | 1 |
| Wide noisy | 97 | [2, 30] | [3, 32] | [97, 109] | 1 |
| Long cycle windows | 19 | [1024, 4096] | [256, 1536] | [512, 2048] | 0 |

The noisy cases force a final visit to the sink. The last report
therefore consumes the entire error budget. Earlier observations
require learning previously unknown sensor values. In the clean case
a one-step emission is ambiguous. After as many ticks as there are
states, every valid trajectory must have reached the sink. Its emission
and hidden state are both forced.

The fourth case has a different graph. A 16-state transient feeds a
three-cycle whose labels are −7, −3 and the alternating target. Each
delay range covers many periods and the forecast is 3,072 ticks ahead.
The [phase tests](src/spacedstate.mkt) also exercise an unreachable
component, a singleton interval, repeated visits, the first admissible
phase and a transient entering a cycle.

A separate release check uses the largest supported delay `d =
usize::MAX - 1`. On the cycle 11 → 22 → 33 → 11, the readings are 11
after [1, d] and 33 after [d, d]. A disconnected state emits 44. The
optimized solver must recover a first delay of 3 from state 0, the
second delay `d` and the forecast 33 at horizon `usize::MAX`. This
check runs outside the paired timings and uses only the optimized mode.

Before timing, both schedules reconstruct explanations, independently
replay transitions and delays, check the sensor assignments and error
counts, and test the long-horizon queries. The chain cases also check
the one-step forecasts. The timed
batches include building the inputs and learning the long-horizon
emission. The driver checks every prediction and exits nonzero on a
failed check. It prints the case, pair, reference and fast trial counts,
reference and fast milliseconds and the two checked labels.

Nine arm64 release processes each produced six alternating pairs
per case under 512 KiB stack limits. Times are medians in microseconds
per trial, dividing each batch by its own count. Speedup is the median
of within-pair ratios.

| Case | Previous fast µs | New fast µs | Paired speedup | Faster pairs |
| --- | ---: | ---: | ---: | ---: |
| 129 clean | 3,114.6 | 157.2 | 17.68× | 50/54 |
| 129 noisy | 12,437.5 | 159.2 | 77.06× | 54/54 |
| 97 wide noisy | 2,500.0 | 249.0 | 35.14× | 53/54 |
| 19 long cycle windows | 16,625.0 | 3.3 | 2,816× | 54/54 |

All 216 pairs passed the prediction checks, with 211 pairs faster.
The two schedules use the same inputs, construction and checks. They
run different numbers of trials per batch so that the faster schedule
can be measured with a millisecond timer. Ratios varied substantially
under heavy host contention, especially for the periodic case, whose
fastest batches ran in only a few milliseconds. Treat the timings as
workload-specific. The median of paired ratios can differ substantially
from the ratio of the two separate time medians.

For the wide noisy case, one forward pass takes at most 16,587
transition steps for the new schedule compared with 1,608,939 for
the previous fast schedule. These are upper bounds before any pruning
or early exits. They exclude the forecast.

## Reproduce

Run from the repository root with the pinned Makoto 0.2 tools on the path.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan" KAMOTSU_JOBS=3
p="$out/wide-jitter"
b="$p/bench"
src=examples/learn-iterate/wide-jitter
mkdir -p "$b"
cp -R "$src/src" "$src/Kamotsu.toml" "$p/"
cp -R "$src/bench/src" "$src/bench/Kamotsu.toml" "$b/"
for pkg in "$p" "$b"
do
    kamotsu --package "$pkg" fmt --check
    kamotsu --package "$pkg" test --native --sanitize \
        --coverage-report "$pkg/lines.info" > "$pkg/tests.log" 2>&1
    cat "$pkg/tests.log"
    if grep -q 'result differs' "$pkg/tests.log" ||
        grep 'Interpreter .*contract admits' "$pkg/tests.log" | grep -v 'observed the same outcome'
    then
        exit 1
    fi
done
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/widebench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha"
kamotsu --package "$b" build --locked --release --native-proofs --unreviewed
shasum -a 256 -c "$out/first.sha"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/timer.toml"
kamotsu --package "$src/bench" verify --policy "$out/timer.toml" --unreviewed "$bin.ofuda" "$bin"
for i in 1 2 3 4 5 6 7 8 9
do
    (ulimit -s 512 && "$bin") > "$out/run$i"
done
```

## Qualification

All 987 library and 1,127 driver proof goals replayed with zero cache hits.
The 15 library and 17 driver examples agreed in the interpreter, checked
native builds, ASan and TSan. Every admitted outcome matched the observed
result. Interpreter coverage was 320/326 executable library lines and
7/193 driver lines. The full release workloads run separately from the
driver's two smoke examples.

The locked rebuild reproduced the executable and Ofuda byte for byte.
Independent verification against the live sources accepted all 1,127
evidence objects without search or cache and rebuilt the same executable.
This was an unreviewed local stage S0 check with a trusted back end and
runtime, subject to the assumptions recorded in the Ofuda.
