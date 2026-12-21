# Infer feedback when elapsed times are unknown

[`gap::learn`](src/gap.mkt) accepts a finite domain, noisy reports with
inclusive delay windows, and an outlier budget. It checks **every total
deterministic update** on that domain. A query asks either which state a
future run reaches, or how much time elapsed for one particular report.

Each report has a trusted starting state, an inclusive interval of
possible delays, and an observed endpoint. A delay can differ from every
other report's delay, even when their windows coincide. A wrong endpoint
costs one error. The budget is shared across all reports. Inputs describe
independent episodes of one time-invariant rule. They do not impose a
shared clock, ordering, or correlations between unknown delays.

## Worked example

```makoto
use gap::Report;
use gap::Query;

fn recover() -> bool {
    let log = [
        Report { source: 0, lo: 2, hi: 3, value: 0 },
        Report { source: 0, lo: 2, hi: 3, value: 1 },
        Report { source: 0, lo: 4, hi: 5, value: 1 },
        Report { source: 0, lo: 2, hi: 2, value: 1 },
        Report { source: 0, lo: 6, hi: 7, value: 0 },
    ];
    let mut table = [0usize; 2];
    let mut times = [0usize; 5];
    let query = Query { timing: true, index: 1, tick: 0 };
    let f = gap::learn(&log, 1, query, true, &mut table);
    if f.status != 2 || f.value != 3 {
        return false;
    }
    let ok = gap::timeline(&log, f.model, query, f.value, true, &mut table, &mut times);
    ok && times[0] == 2 && times[1] == 3 && gap::replay(&table, f.model, 1, 9) == 0
}
```

The log forces the alternating rule `[1, 0]`. The first two reports
start from 0 with the very same window, yet must have delays 2 and 3.
A witness timeline is `[2, 3, 5, 2, 6]`. Only the fourth endpoint is
wrong. The separate forecast query `Query { timing: false, index: 1,
tick: 9 }` forces 0 without observing any report that starts at 1.
The [driver](bench/src/main.mkt) checks both outcomes in both modes.

## Interface

- `learn(&log, budget, query, fast, &mut table)` takes `table.len()` as
  the domain size `d`. Use 1 through 8 states numbered from 0. The
  initial buffer contents have no meaning. For forecasts, `index`
  selects a starting state and `tick` is the horizon. For timing,
  `index` selects a report and `tick` is ignored.
- Every source and reported value must be in the domain. Time zero and
  singleton windows are valid. Require `lo <= hi < usize::MAX`, leaving
  `hi + 1` as the sentinel for an empty set of matching delays.
- A successful search answers the **question** uniquely even if many
  laws or timelines remain. Status 3 gives two concrete witnesses. The
  two model IDs can be identical if different delays alone suffice.

| Status | Result |
| --- | --- |
| 0 | Invalid domain, report or query |
| 1 | No update and schedule fit the budget |
| 2 | Forced answer in `value`, with supporting `model` |
| 3 | Ambiguous, with `(model, value)` and `(alternative, other)` |

The table left by search is scratch. Use `timeline` with the same log,
domain, query and one returned pair to decode the model and reconstruct
one time per report. The time slice must have exactly the log length.
The queried report is pinned to its requested time. Other reports use
the earliest hit or their lower bound when a hit is impossible. For a
manually supplied pair, a true return only validates shape and pinning.
The budget guarantee applies to witness pairs returned by `learn`.

`decode(id, &mut table)` separately decodes a model. `replay` expects a
decoded table for its ID and a valid starting state. `align` returns the
first and last matching times for one report on this model. Interior
times can be impossible. For example, the alternating rule reaches 1
from 0 at ticks 3 and 5, yet misses it at tick 4.

## Why the result is exact

For a fixed model, minimize endpoint mistakes independently within each
window. The minimum loss is the number of windows with no hit. No search
over a Cartesian product of time assignments is needed. For a timing
query on a feasible model there are three possibilities.

1. If the queried report already misses everywhere, every allowed time
   preserves the same loss.
2. If the model has a spare error, even a nonmatching delay is affordable.
3. Otherwise, only matching times can be selected.

For a forced answer it suffices to compare the feasible extrema across
all models. Search exits early once two attainable answers disagree.
The [proofs](src/gap.proof.mkt) connect the [contracts](src/gap.spec.mkt)
to actual tables and independently chosen times.

- `exhaustive` shows every total table is encoded by an ID below `d^d`,
  using the successor of state 0 as the least significant base-`d` digit.
- `limits` and `enclosed` prove attainment and containment of the extrema.
- `scheduled_cost` bounds every legal assignment from below and proves
  equality for the reconstructed timeline including any pinned error.
- `realized` proves a returned witness with its reconstructed schedule
  fits the budget and gives the claimed answer.
- `agreement` ranges over arbitrary total tables and legal schedules.
  Any in-budget explanation rules out status 1 and agrees with status 2.

The reference restarts from the source for each possible tick. Fast
scoring walks forward once, stopping at the first hit and rejecting a
model once it exceeds budget. Fast alignment still finds both extremes
in one pass. For one interval, worst-case transition count drops from
the sum of all possible delays to the upper endpoint. Exhaustive search
remains exponential in the number of states, reaching 16,777,216 models
at eight. Long horizons also cost time proportional to elapsed ticks.
These guarantees assume a known finite domain and complete state
measurements apart from the allowed endpoint errors.

## Native benchmark

The nonlinear teacher is `f(x) = (x*x + 1) mod 5`. It visits
`0 → 1 → 2 → 0`. Training alternates starting states 0 and 1.
All ten reports have uncertain elapsed time, with no one-step samples.
For each of the windows [2, 3] and [3, 4], both true endpoints are
reported twice. Their overlap fixes the state at tick 3. An additional
report agrees and one incorrectly claims state 4. The budget is one.
Case 1 infers a report delay of 2 or 4. Cases 2 and 3 forecast tick 17,
with the extra report widened to [2, 63] in case 3. The driver checks
both starting states, all reconstructed delays, the exact error count
and the held-out result. It also checks ambiguity within one model.
The first feasible table can leave states 3 and 4 different from the
teacher. The data constrain only the queried orbit.

| Case | Reference µs | Fast µs | Median paired ratio | Faster pairs |
| --- | ---: | ---: | ---: | ---: |
| Infer delay | 226.56 | 62.50 | 3.33× | 29/36 |
| Forecast tick 17 | 1,351.56 | 143.23 | 6.48× | 29/36 |
| Forecast with one wide interval | 36,500.00 | 742.19 | 45.53× | 36/36 |

These medians use six arm64 processes with six alternating batch pairs
per case under a 512 KiB stack limit. Times include search, constructing
a timeline and checking the answers. The paired column is the median of
the per-trial reference/fast ratios. The shared host was noisy. Individual
wide-window ratios ranged from 3.65× to 403×, so these measurements
should not be used as portable speed estimates.

Transition counts during scoring are more reproducible. All three
queries are forced, so both modes visit all 3,125 models. In cases 1
and 2 each model has six windows [2, 3] and four [3, 4], requiring 58
reference steps and at most 34 fast steps per model. Widening one window
to [2, 63] gives 2,068 reference steps and at most 94 fast steps. Over
the full search this is 6,462,500 versus at most 293,750. Counts exclude
decoding, timing queries, forecast and timeline reconstruction.

Each output row contains case number, pair number, reference and fast
batch sizes, reference and fast milliseconds, then two answer codes
(one plus the returned answer). A check failure exits nonzero.

## Reproduction

With the pinned Makoto 0.2 tools on PATH, run from the repository root.
The explicit interpreter check catches deviations even for `admits`
examples. Build artifacts and locks stay outside the source tree.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan" KAMOTSU_JOBS=3
src=examples/learn-iterate/jitter
p="$out/jitter"
b="$p/bench"
mkdir -p "$b"
cp -R "$src/src" "$src/Kamotsu.toml" "$p/"
cp -R "$src/bench/src" "$src/bench/Kamotsu.toml" "$b/"
for pkg in "$p" "$b"
do
    kamotsu --package "$pkg" fmt --check
    kamotsu --package "$pkg" proof-coverage --report "$pkg/goals.json"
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
bin="$b/target/release/jitterbench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha"
kamotsu --package "$b" build --locked --release --native-proofs --unreviewed
shasum -a 256 -c "$out/first.sha"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/timer.toml"
kamotsu --package "$src/bench" verify --policy "$out/timer.toml" --unreviewed "$bin.ofuda" "$bin"
for i in 1 2 3 4 5 6
do
    (ulimit -s 512 && "$bin") > "$out/run$i"
done
```

The library replayed 548/548 proof obligations and the driver 608/608.
All 17 library and 20 driver examples agreed across the interpreter,
checked native code, ASan and TSan. Every admitted outcome matched its
example. Interpreter line coverage was 234/236 and 27/117 respectively.
The release executable separately runs the nonlinear cases and timers.

Eight incorrect edits in a disposable copy left ten obligations open.
They changed enumeration, radix decoding, interval boundaries, early
exit, error-budget comparisons, disagreement handling and timeline writes.
The locked release reproduced the binary and Ofuda byte for byte.
Independent source verification replayed all 608 goals without search or
cache and reproduced the executable. This is a local unreviewed S0 build
using the trusted native backend.
