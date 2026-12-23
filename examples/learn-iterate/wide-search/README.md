# Learning a hidden orbit from independently uncertain gaps

Given one log of interval readings, `wander::learn` finds a deterministic
feedback rule, a hidden trajectory, fixed sensor intervals and a concrete
delay for each observation. It needs no calibrated transitions, list of
emissions, or initial-state candidates. The number of states is bounded
by the sensor slice supplied by the caller. There is no packed state ID,
transition table enumeration or fixed ceiling on that length.

Use this for an autonomous process with one trajectory. Any deterministic
update on finitely many states, including a nonlinear one, visits a prefix
then a cycle from any particular start. Name the first state 0 and assign
successive integers in order of first visit. The only unknown edge of this
reachable orbit goes from `states - 1` to `entry`. This representation
does not recover original names, unreachable states, or the dynamics of
other starts. A fit is one explanation. Other fits can disagree on the
next reading.

For a polynomial-time first pass, use [layered search](layer/README.md).
It includes the [wide-window solver](free/README.md), which proves an
exact result when each positive window is wide enough to reach every
learned emission. With mixed windows a merge can lose distinctions.
[Fixing one gap at a time](layer/split/README.md) can resolve more
of these cases in polynomial time.
[`probe::learn`](layer/split/probe/README.md) combines both passes
with two short searches whose total budget grows linearly with the
log length. For uncertain gaps wider than the log, use
[`capped::learn`](layer/split/probe/capped/README.md) with those
same buffers. It examines at most C delays per gap for C states.
If C disjoint readings force every state to be used, try
[`bands::learn`](layer/bands/README.md) to split a noisy reading.
For logs with several hidden pairs, [`blocks::learn`](layer/blocks/README.md)
tries a minimum cycle in quadratic time using L scratch indices.
[`pairs::learn`](layer/split/probe/capped/pairs/README.md) tries
that construction, the one-gap solver, then a second gap selected
separately in each branch. Supply a second L-row scratch log.
When later readings constrain earlier arrivals, [`phase::attempt`](layer/phase/README.md)
propagates exact-run alignments and computes reachable suffixes
backward. [`phase::learn`](layer/phase/README.md) retries with
`pairs::learn` if that cycle construction remains inconclusive.
When disjoint readings are several fixed delays apart, use
[`stride::excludes`](layer/stride/README.md) to test all periods
through the cap in O(L C) time. `stride::learn` also tries a
transient prefix and falls back to the two-window solver.
[The superstring reduction](superstring/README.md) explains why a
general exact polynomial guarantee would imply P = NP.

For a proof that no smaller model fits or that a whole cap is
infeasible, [linear-space joint search](stream/README.md) can
explore unresolved branches up to a caller-specified budget.
[Cycle elimination and replay](stream/replay/README.md) can also check
an existing fit from any solver. The [tape solver](complete/README.md)
retains individual reasons for rejection. All three support unknown
delays. The [packing bound](packing/README.md), [unit-gap bound](unit/README.md)
and [delay reduction](window/README.md) are separate native Makoto libraries.

## Example

The first sample anchors time zero. Later gaps are independent positive
inclusive ranges. Values are closed `i64` intervals. To mask a reading
use the full signed range. In this example no single sensor value can
explain the first two observations. Two states suffice. The fourth gap
is three ticks and one more tick takes this model back to the interval
`[3, 5]`.

```makoto
use wander::Sample;
use wander::Visit;
use wander::Band;

fn main() -> u8 {
    let a = Band { lo: 2, hi: 5 };
    let b = Band { lo: 9, hi: 12 };
    let log = [
        Sample { first: 0, last: 0, value: a },
        Sample { first: 1, last: 3, value: b },
        Sample { first: 1, last: 3, value: Band { lo: 3, hi: 6 } },
        Sample { first: 2, last: 4, value: Band { lo: 8, hi: 11 } },
    ];
    let mut path = [Visit { state: 0, delay: 0, saved: a }; 4];
    let mut sensor = [a; 4];
    let m = wander::learn(&log, &mut path, &mut sensor, 200, true);
    if m.status != 2 || m.states != 2 || m.entry != 0 || path[3].state >= 2 {
        return 1;
    }
    let s = wander::advance(m.states, m.entry, path[3].state, 1);
    if path[3].delay != 3 || sensor[s].lo != 3 || sensor[s].hi != 5 {
        return 2;
    }
    0
}
```

Use the [benchmark manifest](bench/Kamotsu.toml) for a consumer in a
sibling of `bench`. Allocate exactly one `Visit` per observation and one
`Band` per allowed state. The initial contents are ignored. `tried` counts
attempted visits, including those later rolled back. `fuel` is a bound
on that count. Interpret the status before reading the scratch slices.

| Status | Meaning |
| --- | --- |
| 0 | Invalid shape, interval or internal check failure |
| 1 | The search exhausted this state cap |
| 2 | Verified fit. Use the first `states` sensor bands and all path entries |
| 3 | Visit budget reached. Feasibility remains undecided |

`wander::advance(n, a, s, t)` returns the state after `t` ticks, including
zero and `usize::MAX`. It compares the remaining prefix with the delay
before taking a remainder, so it never forms an overflowing timestamp.
Choose any single fixed value from each output band to obtain a concrete
sensor. Use the same value at every visit. The search uses `saved`
to undo a visit. The checker ignores that field.

## How it works

The [search](src/wander.mkt) tries increasing sizes and return edges,
then walks the gap choices iteratively. On a visit it intersects the
sample with the current sensor interval and records the old interval.
Rolling back a visit restores it, even for multiple visits to one state.
Both schedules use linear space in the sample count plus the state cap.

* The reference enumerates the delay combinations and checks for empty
  intervals after the last sample.
* The optimized path skips sizes below the length of a greedy ascending
  chain of disjoint bands. It abandons a prefix on its first empty
  intersection. For an orbit of size `n`, only the first `n` allowed
  delays at a visit need testing. Starting at the earliest arrival,
  those `n` consecutive states contain every later arrival by determinism
  and the pigeonhole principle. Each omitted arrival therefore has an
  earlier representative with identical constraints on subsequent gaps.

The worst case still grows exponentially in the number of independent
gaps. A smaller fuel budget can stop one schedule before the other.
Use [wide-order](../wide-order/README.md) for exact readings at a shared
unknown period or [wide-clock](../wide-clock/README.md) for intervals
at that period. [Wide-jitter](../wide-jitter/README.md) supports a global
substitution budget with calibrated transitions. Here uncertainty is
expressed by per-reading intervals.

## Proof scope and controls

The [contract](src/wander.spec.mkt) makes success imply `explains`.
The checker independently validates the orbit shape, each delay and
destination, all output bands and their containment in the observations.
The [lemmas](src/wander.proof.mkt) cover sensor choices, disjoint bands
and empty intersections. Search order, global minimality, completeness
of a negative search and uniqueness of a forecast are outside this
success theorem. The release driver independently enumerates every
transition table and binary sensor assignment on one through three
states, with start renamed to zero. It checks all 32 five-bit logs both
at unit gaps and with independent gaps of one or two. Both schedules
must agree with the oracle on minimum size or exhaustion, and with each
other on the selected orbit and path.

Tests include repeated-state rollback, a forged arrival, a forged sensor,
short scratch, insufficient budget, invalid and maximum-width delays.
Weakening the upper-delay check in an isolated copy left one of eleven
`wander::consistent` goals open. The example above also ran as a
standalone package with 214 proof goals.

## Native benchmark

Each workload visits distinct sensor values in order, then repeats the
first. Descending values and delay windows of one to three exercise
prefix pruning. Ascending values with unit gaps except for a final gap
of one or two exercise the size bound. Every timed fit checks every
arrival, delay and learned band against the expected model. A separate
count check guards each schedule.

| States | Attempted visits, reference → fast | Fits per batch, reference / fast | Median ms per fit, reference → fast |
| ---: | ---: | ---: | ---: |
| 9 | 1,062,874 → 10,833 | 2 / 512 | 59 → 0.570 |
| 129 | 1,081,666 → 130 | 2 / 8,192 | 37.75 → 0.00269 |

Three 512 KiB stack launches produced 24 alternating pairs per workload.
The optimized path was faster per fit in all 48 pairs. Whole-millisecond
batch times varied widely on the shared host. For nine states the
reference batches took 15–442 ms and the fast batches took 46–516 ms.
The corresponding ranges for 129 states were 11–364 and 9–317 ms.
Each row reports states, trial, two visit counts, two batch sizes and
two elapsed times in milliseconds, reference first in each pair.

## Reproduction

Run from the repository root with the pinned Makoto 0.2 tools.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan" KAMOTSU_JOBS=3
src=examples/learn-iterate/wide-search
p="$out/pkg"
b="$p/bench"
mkdir -p "$b"
cp -R "$src/src" "$src/Kamotsu.toml" "$p/"
cp -R "$src/bench/src" "$src/bench/Kamotsu.toml" "$b/"
for pkg in "$p" "$b"
do
    kamotsu --package "$pkg" fmt --check
    kamotsu --package "$pkg" proof-coverage --report "$pkg/goals.json"
    kamotsu --package "$pkg" test --native --sanitize --coverage-report "$pkg/lines.info"
done
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/widesearchbench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha256"
kamotsu --package "$b" build --release --native-proofs --unreviewed --locked
shasum -a 256 -c "$out/first.sha256"
printf '%s\n' '[capabilities]' 'allow = ["io","time"]' > "$out/read.toml"
kamotsu --package "$src/bench" verify --unreviewed --policy "$out/read.toml" "$bin.ofuda" "$bin"
for trial in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$out/run$trial"
done
```

All 208 library and 351 combined proof obligations replayed. The 12
library and 16 combined tests agreed in interpreter, checked native,
ASan and TSan runs. Interpreter coverage was 168/180 library and
107/180 driver lines. The locked release reproduced the executable and
Ofuda byte for byte. Independent verification replayed all 351 goals
without proof search or cache and reproduced the binary. This was an
unreviewed local build with the trusted stage S0 backend.
