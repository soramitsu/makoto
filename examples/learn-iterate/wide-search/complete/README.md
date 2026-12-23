# Certified joint search over hidden states, sensors and delays

For the same minimum-size guarantee in linear workspace, see
[streaming search](../stream/README.md). To check an existing positive
witness and exclude only smaller sizes, see [replay](../stream/replay/README.md).

`refute::learn` gives a minimum-size fit or a checked exclusion of
every model up to the supplied cap. It uses the original
[`wander::explains` predicate](../src/wander.spec.mkt) for any rival
trajectory, sensor map, hidden-state count, cycle entry and schedule.
The first sample is at time zero. Each subsequent delay has its own
inclusive, positive `usize` window. The fixed sensor at each state
must satisfy all `i64` reading intervals on its visits.

The finite autonomous model has a single starting trajectory.
Number its states in order of first visit. It walks forward and
returns from the last state to one learned entry. This covers the
reachable orbit even if the underlying transition law is nonlinear.
A minimum explanation need not uniquely identify the physical
system or the next reading.

## Worked example

At unit gaps `0, 0, 1` needs three hidden states. With only two, the
first two zeroes must either be a self-loop or exhaust all available
states. Neither permits the third reading to be one. The interval
packing alone only gives a lower bound of two. The search must also
exclude both possible two-state return edges.

```makoto
use wander::Band;
use wander::Sample;
use wander::Visit;
use refute::Cell;

fn main() -> u8 {
    let a = Band { lo: 0, hi: 0 };
    let b = Band { lo: 1, hi: 1 };
    let log = [
        Sample { first: 0, last: 0, value: a },
        Sample { first: 1, last: 1, value: a },
        Sample { first: 1, last: 1, value: b },
    ];
    let mut path = [Visit { state: 0, delay: 0, saved: a }; 3];
    let mut sensor = [a; 3];
    let mut ids = [0usize; 3];
    let mut proof_cells = [Cell {
        n: 0,
        entry: 0,
        row: 0,
        prev: 0,
        state: 0,
        delay: 0,
        right: 0,
        clash: 0,
    }; 12];
    let m = refute::learn(&log, &mut path, &mut sensor, &mut ids, &mut proof_cells, true);
    if m.status != 2 || m.states != 3 || m.tried != 6 {
        return 1;
    }
    if !wander::check(&log, &path, &sensor, m) {
        return 2;
    }
    if !refute::replay(&log, &proof_cells, m.tried, 2, 2) {
        return 3;
    }
    let none = refute::learn(&log, &mut path, &mut sensor[0..2], &mut ids, &mut proof_cells, true);
    if none.status != 1 {
        return 4;
    }
    0
}
```

Use [the driver dependencies](bench/Kamotsu.toml) from a sibling of
`bench`. For `L` readings allocate `L` visits and `L` scratch indices.
The sensor slice length is the state cap. The `Cell` slice is a
separate search budget. Use a heap allocation for large certificates.
The producer, backtracking loop and executable replay are iterative.

| Status | Meaning |
| --- | --- |
| 0 | Invalid input shape or failed internal validation. Discard the outputs. |
| 1 | No model satisfying `wander::explains` fits at or below the cap. |
| 2 | A checked trajectory and sensor bands at the minimum possible state count. |
| 3 | Insufficient search cells. No feasibility conclusion. |

Only status 2 exposes a fitted model. Choose any one fixed sensor
value per state from its returned band. For status 1, `states` stores
the lower bound used by the producer. The field `tried` in this API
counts cells in the exclusion certificate. It excludes cells used
while fitting the successful size. Even when `tried` is zero a
successful fit needs working space for the winning path. Preserve
the log, scratch indices and first `tried` cells together to retain
the evidence. The [original learner](../README.md) uses `tried` for
a different purpose and retains only linear search scratch.

## Proof of completeness

The [executable](src/refute.mkt) constructs a depth-first record.
The [checker](src/refute.spec.mkt) independently verifies branch
coverage and each conflict. Its public [theorems](src/refute.proof.mkt)
apply to a sequence of any length.

1. A [packing](../packing/README.md) of disjoint observations requires
   distinct emitting states. The optimized mode starts at its size.
   The reference starts at one. `packing::safe` excludes every size
   skipped by this optimization.
2. The record starts at the first unexcluded size and entry zero.
   The checker requires a right sibling for every further entry and
   size through the cap. Right links must go strictly forward.
3. The first child tries the lowest allowed delay. Each required next
   delay has a sibling with the same parent, update and row. For size
   `n` it suffices to take at most the first `n` delays. The
   [window theorem](../window/README.md) maps any allowed delay to
   one of these with **exactly the same destination**. The proof
   applies this mapping afresh at each row. It never assumes the
   rival used the same elapsed times.
4. Each branch has a checked child or cites an earlier visit of the
   same state on its actual ancestor chain. The two reading intervals
   must be disjoint. No fixed value can satisfy both. An unrelated
   branch with the same state number cannot justify a conflict.
5. `complete` follows any rival through this finite record. Every
   matched arrival requires a later matching cell or a contradiction.
   The induction decreases the number of remaining cells. Thus a
   checked exclusion from `low` through `cap` makes any fitting
   rival of size at least `low` strictly larger than `cap`.
6. `minimum` combines this exclusion with the packing. For status 1
   it concludes `rival.states > cap`. For status 2 it concludes
   `rival.states >= answer.states`. The learner also guarantees
   `wander::explains` for its own positive result.

`refute::replay` checks just the specified range of sizes. For the
full result use `learn`, which checks the lower bound and positive
witness as applicable. The theorem certifies every definitive result.
It does not promise that a particular allocation will suffice or that
every possible invocation returns a definitive result. For a log
with many wide gaps the search tree and certificate can grow
exponentially. Each branch checks at most one prefix of earlier
visits for a conflicting interval. If the state cap exceeds the
packing bound and resources permit, the producer still explores
larger sizes until it succeeds or exhausts the cap.

## Tests and native benchmarks

All 1,449 library obligations including dependencies replayed with
`makoto-linear/4`. All 36 examples agreed in the interpreter, checked
native, ASan and TSan runs. Interpreter coverage was 209/245 executable
lines. The standalone example above replayed 1,451 goals and returned
zero. Changing the sibling check to omit a required alternative on
windows ending at `usize::MAX` left one of six `refute::has` goals
open in an isolated copy.

The [native benchmark and reproduction commands](bench/README.md)
exercise both positive and negative searches, independent table
enumeration, invalid and inadequate buffers, tampered witnesses,
and truncated certificates.
