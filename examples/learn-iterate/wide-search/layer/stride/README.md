# Ruling out hidden periods across masked readings

[`stride::excludes`](src/stride.spec.mkt) checks whether any orbit
through a state cap can survive a necessary condition on exact runs.
It handles arbitrary positive fixed delays and intervening interval
readings, even when the total elapsed time would overflow a machine
word. It only returns true when **no explanation fits the cap**.

[`stride::attempt`](src/stride.mkt) combines this test with minimum
cycle fitting and a direct search for a transient followed by a
cycle. [`stride::learn`](src/stride.spec.mkt) also retains the
[two-window fallback](../split/probe/capped/pairs/README.md).
The model is a deterministic autonomous hidden orbit with one
fixed sensor band per state. The search does not assume a formula
for the transition function or sensor.

## Example

Consider a cap of three states. After the first three steps, any
rival is on a cycle of period one, two or three. Start three runs
at unknown times.

| Observations in the run | Exact gaps | Excluded period |
| --- | --- | ---: |
| 0, 1 | 1 | 1 |
| 0, 1 | 2 | 2 |
| 0, masked, 1 | 1, 2 | 3 |

Each pair of disjoint readings would require different values from
the same state. The third contradiction spans two gaps. There is
no direct transition of length three to test. Changing the final
gap to three instead makes a three-state fit possible.

[`huge`](src/stride.mkt) uses the same idea at `usize::MAX` and
checks the feasible one-tick control with an explicit witness.
For the exclusion-only API allocate one band and one index per
allowed state. The inputs below use the `wander` types from
`widesearch` two directories up.

```makoto
let mut tab = [Band { lo: 0, hi: 0 }; 3];
let mut mark = [usize::MAX; 3];
let none = Model { status: 0, states: 0, entry: 0, tried: 0 };
let impossible = stride::excludes(&log, &mut tab, &mut mark, [], [], none);
```

The last three arguments represent an arbitrary rival and are
erased. Both mutable buffers are scratch. False includes short
storage, inconclusive logs and actual fits. Validate data separately
when calling this filter alone.

## Why an exclusion is sound

For each period p from C down to one, a rival with at most C
states has at most C − p transient states. Every positive delay
advances at least one state while in the transient. Start the
scan at observation C − p. An uncertain gap starts a new run,
so the solver never assumes a particular phase across it.

Within a run the solver advances a relative position modulo p.
The [rotation lemma](src/stride.proof.mkt) proves that shifting
the run origin to the rival's actual starting state commutes with
each advance, including delays of many laps. One band per relative
position stores the intersection of readings since the run began.
Any rival must preserve a point in each such band. An empty
intersection therefore excludes the whole period, independently
of the unknown phase. An exclusion through C requires a
contradiction for every possible period.

Each mark is one past the last observation stored in that slot.
Marks no larger than the current run's first index are stale.
Consequently a new run needs no table clearing. There is one reset
per period. The filter takes O(L C) word operations on a length L
log and O(C) space. It skips empty caps and caps at least L. Both
the scan and the proof avoid adding up elapsed times.

## Fitting and limits

`attempt` first runs the [cycle pass](../phase/README.md). If it
is inconclusive, the solver checks for a period contradiction.
For any remaining case it uses the disjoint-reading lower bound k
and tries a consecutive prefix visiting the first k states. It
tests nonzero cycle entries and takes an early compatible delay
for each later window. When observation k is an exact one-tick
return, incompatible entries are skipped before reconstruction.
Each new fit must pass `wander::check` on the original log and
meet the lower bound against all rivals. The [`transient` and
`late` examples](src/stride.mkt) exercise both exact and uncertain
returns.

For example, consider exact readings `0, 1, 2, 3, 2, 2`. The
first five readings are one tick apart. The last gap can be any
positive delay. Four distinct readings force at least four states.
The solver finds the path `0 → 1 → 2 → 3 → 2` with a cycle back
to state two. It chooses a two-tick delay for the final reading,
visiting state three and returning to state two. The result has
`status == 2`, `states == 4` and `entry == 2`.

```makoto
let fit = stride::attempt(&log, &mut path, &mut sensor, &mut mem, [], [], none);
```

The direct entry search costs O(L k²) in the worst case. Including
the bounded cycle pass, `attempt` is polynomial. It needs L visits,
C bands and L C indices for full reconstruction. `learn` adds two
L-row scratch logs and the same polynomial worst-case bound as
`pairs::learn`. The call signatures match `phase::attempt` and
`phase::learn`. Only consume the path and table after status 2.

| Status | Meaning |
| ---: | --- |
| 0 | Invalid input or failed check |
| 1 | Every explanation through the cap excluded |
| 2 | Original-log witness with minimum state count |
| 3 | Undecided, including insufficient workspace |

A free gap forgets the earlier run's alignment. The same unknown
sensor assignment can still couple different runs. A greedy path
can miss those constraints, and the true minimum can exceed the
packing lower bound. Neither the filter nor the combined solver
promises a decision on every input.

## Verification

All 4,038 native proof obligations replayed, including dependencies.
All 137 tests and examples agreed between the interpreter, checked
native, ASan and TSan. The interpreter covered 184 of 192 executable
lines. Four deliberately altered versions each left an open goal.
They skipped the largest possible period, started the cyclic scan
too early, advanced across an uncertain gap or omitted the final
witness check.

For reproduction use the staging commands in the driver instructions
below. Run the library tests in that same environment.

```sh
pkg="$out/layer/stride"
kamotsu --package "$pkg" fmt --check
kamotsu --package "$pkg" test --native --sanitize --coverage-report "$out/stride.info"
```

The [native oracle and benchmarks](bench/README.md) include mixed
logs, period conflicts, one-tick perturbations, a transient and
the previous cycle workloads.
