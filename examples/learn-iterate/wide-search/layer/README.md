# Learning through uncertain observation times

`layer::learn` searches the same [autonomous hidden-orbit model](../README.md)
as the earlier learner. It returns a proved minimum, excludes every
model up to the cap, or reports that it could not decide. It does
polynomial work for every input. The optional `layer::finish` explores
unresolved cases with a separate caller-controlled search budget.

## An example with a hidden phase

The first three unit-spaced observations are 0, 1, 0. With just two
states the machine must alternate. An uncertain gap can hide its phase,
but no phase permits the last two zeros one tick apart. Three states
suffice.

```makoto
use wander::Sample;
use wander::Band;
use wander::Model;
use wander::Visit;

fn main() -> u8 {
    let zero = Band { lo: 0, hi: 0 };
    let one = Band { lo: 1, hi: 1 };
    let log = [
        Sample { first: 0, last: 0, value: zero },
        Sample { first: 1, last: 1, value: one },
        Sample { first: 1, last: 1, value: zero },
        Sample { first: 1, last: usize::MAX, value: Band { lo: 0, hi: 1 } },
        Sample { first: 1, last: usize::MAX, value: zero },
        Sample { first: 1, last: 1, value: zero },
    ];
    let mut path = [Visit { state: 0, delay: 0, saved: zero }; 6];
    let mut table = [zero; 3];
    let mut parents = [0usize; 18];
    let none = Model { status: 0, states: 0, entry: 0, tried: 0 };
    let no = layer::learn(&log, &mut path, &mut table[0..2], &mut parents, true, [], [], none);
    let fit = layer::learn(&log, &mut path, &mut table, &mut parents, true, [], [], none);
    if no.status == 1 && fit.status == 2 && fit.states == 3 { 0 } else { 1 }
}
```

Use package `jointlayer` in this directory and `widesearch` in its parent.
See [the benchmark manifest](bench/Kamotsu.toml) for an example. Give
`path` exactly L slots for L observations. The length C of `sensor` is
the state cap. Supply L × C `usize` slots in `mem` for all candidate
sizes. The implementation checks the room for each row before
advancing, without multiplying user sizes. A short allocation can still
suffice for an early decision. In particular, the wide-window solver
needs just L indices for a positive cap.

| Status | Meaning |
| ---: | --- |
| 0 | Bad log, wrong path length or a failed internal check |
| 1 | No admissible explanation through C |
| 2 | Checked path and sensor with the minimum possible state count |
| 3 | Inconclusive, including too little storage or a conflicting reconstructed path |

The final arguments `[], [], none` are erased ghost values for a
competing path, sensor and model. Substitute a particular rival in
proof code to use the [comparison guarantees](src/layer.spec.mkt).
For any rival satisfying `wander::explains`, status 1 proves that its
size exceeds the cap. Status 2 proves that it uses at least as many
states as the returned explanation. Only a fit exposes usable output
buffers. A minimum size does not imply a unique machine or forecast.

## How it spends the work

1. With `fast=true`, [`freefit`](../free/README.md) first constructs a
   cycle with one sensor per disjoint interval in a maximum packing.
   It settles every valid log whose positive windows span that many
   delays. If a narrow window defeats the construction, combine its
   proved lower bound with the [unit-gap bound](../unit/README.md).
   `fast=false` starts directly at size one.
2. For each remaining candidate size n and entry a, start in state
   zero. One row of the parent matrix stores all currently reachable
   states. For each reachable source, enumerate up to n representative
   delays using [`window::cutoff`](../window/README.md). Reject a
   self-transition when the adjacent readings are disjoint.
3. Remove destinations incompatible with the current sensor bounds.
   If a single destination survives, intersect its sensor with that
   observation. Every actual explanation has to visit it. An empty
   row excludes this candidate even when the gap windows are enormous.
4. One predecessor per destination suffices for reachability. Rebuild
   a path backwards and intersect all readings at each visited state.
   Recompute the delays and call `wander::check` before returning a fit.
   A failed reconstruction leaves that candidate unresolved. Other
   entries at the same size can still prove a minimum. An unresolved
   size prevents accepting a larger model as minimal.

The [proof](src/layer.proof.mkt) follows an arbitrary rival. For the
matching candidate its next destination remains present after every
expansion and filter. Every forced sensor interval must contain its
fixed reading. Neither storing a different predecessor nor dropping
unreachable states can produce a false exclusion.

For exact delays every nonempty row has one reachable state per
candidate. With sufficient memory there is no merge ambiguity. More
generally, a fixed prefix that pins all sensor readings to single
values resolves later interval compatibility even with uncertain
gaps. With partially learned sensors two prefixes at one state can
impose different constraints elsewhere. The `ambiguity` example in
[the source](src/layer.mkt) demonstrates an actual status 3, a
zero-budget retry and a successful budgeted retry on the same log.

For n states there are n possible entries and at most n reachable
sources per row, each with at most n representative delays. Traceback
costs at most another n attempts per row. Summing over sizes gives
O(L² + L C⁴) worst-case time and O(L + C + L C) words for the
polynomial solver in the word arithmetic model. For fixed delays the
transition bound drops to O(L² + L C³). These bounds follow from loop
limits and the checked delay cutoff. They exclude ghost computation.
`Model.tried` counts candidate orbits, saturating at `usize::MAX`,
when the matrix is used. A direct construction reports its jumps.
Counters from different algorithms are not comparable units of time.

## Refining an ambiguous result

[`split::learn`](split/README.md) first runs the fast pass and then
tries fixing one short uncertain window at a time. It keeps the
polynomial bound by avoiding combinations of windows. It requires
another L samples of scratch storage.

For windows wider than the log,
[`capped::learn`](split/probe/capped/README.md) checks a bounded
prefix that reaches every destination possible for each capped
rival. [`bands::learn`](bands/README.md) can also split one noisy
observation when the interval packing size equals the state cap.

[`blocks::learn`](blocks/README.md) handles multiple ambiguous
positions by matching readings to the prefix of a candidate cycle.
[`pairs::learn`](split/probe/capped/pairs/README.md) includes this
fast path and can refine a second uncertain arrival when needed.
With two L-row scratch logs it settled all 4,000 five-state cases
in the [cycle benchmark](split/probe/capped/pairs/bench/README.md).

If the earliest available delay misses a later observation, try
[`phase::attempt`](phase/README.md). Its backward pass records
which arrivals can still complete the suffix. Exact runs of readings
can also determine the order of multiple unknown sensor values.
[`phase::learn`](phase/README.md) adds the two-window fallback.

For a conflict test across nonadjacent readings, use
[`stride::excludes`](stride/README.md). It tracks a separate
intersection for each position in a candidate cycle and restarts
at uncertain delays. `stride::attempt` retains the cycle pass and
can also fit a transient prefix. `stride::learn` includes the
two-window fallback.

## When a definitive decision matters

Call `layer::finish(&log, &mut path, &mut table, &mut parents, fuel,
[], [], none)` to run the fast pass and then, only on status 3, use
[the checked search](../stream/replay/README.md) with the first L
scratch slots. That stage counts row attempts against `fuel`. Its
worst-case search can be exponential. Status 3 remains possible.
The [binary superstring reduction](../superstring/README.md) explains
the obstacle to a general polynomial-time exact decision procedure.

## Validation

All 2,734 source proof obligations replayed. The interpreter, checked
native, ASan and TSan agreed on 84 tests and examples. Interpreter
coverage reached 215/227 executable lines. Six single-fault variants
left open goals. They discarded a reachable destination, rejected
touching intervals, narrowed an ambiguous state, treated a failed
traceback as proof of impossibility, forgot an unresolved entry or
skipped an entry. See [native measurements and reproduction](bench/README.md).
