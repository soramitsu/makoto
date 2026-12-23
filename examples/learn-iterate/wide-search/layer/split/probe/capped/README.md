# Learning through long uncertain delays

[`capped::learn`](src/capped.spec.mkt) finds a minimum explanation
or excludes a cap when it can certify the decision. It accepts gaps
as wide as [1, `usize::MAX`]. It tries at most C different delays
per uncertain observation for cap C. The number of delays examined
never scales with the raw width of a long window.

## Example

At cap three, unit-spaced readings 2, [0,1], [0,1], 2 force a
cycle with the marker 2 and two unknown bit positions. Observe
zero at some later time, then take seven masked observations and
two final readings one tick apart. The gaps after the marker can
be arbitrarily long. With a suffix 1,1 there is no explanation.
Both bit positions would have to emit 1, leaving nowhere for zero.
A suffix 0,1 admits a three-state fit.

See [`decide` and `far`](src/capped.mkt) for the full native
examples. The following call uses the same buffers as
[`probe::learn`](../README.md).

```makoto
let mut path = [Visit { state: 0, delay: 0, saved: mask.value }; 14];
let mut sensor = [mask.value; 3];
let mut mem = [0usize; 42];
let mut copy = [mask; 14];
let none = Model { status: 0, states: 0, entry: 0, tried: 0 };
let r = capped::learn(&log, &mut path, &mut sensor, &mut mem, &mut copy, [], [], none);
```

Depend on `jointcapped` here and `widesearch` four directories up.
For L samples supply exactly L visits, L scratch samples, C sensor
slots and preferably L × C parent indices. A short workspace can
still suffice for an early decision. The final three arguments
are erased values for an arbitrary competing explanation.

| Status | Meaning |
| ---: | --- |
| 0 | Invalid input or failed check |
| 1 | No explanation through the cap |
| 2 | Verified path and table with the minimum possible number of states |
| 3 | Undecided, including insufficient workspace |

Only consume the fitted buffers on status 2. The `tried` counter
comes from the returning stage. An exclusion after checking an
entire gap reports zero.

## Why the earliest delays suffice

Fix a candidate with n ≤ C states and cycle entry a. At a gap
starting at f, the previous state is s. Until the path enters the
cycle, shortening a delay can change its destination. Once it
reaches the cycle, a full lap costs n − a ticks. Starting at
`max(f, a − s)`, keep only the remainder of the additional ticks
modulo the period. This works even if the first admissible delay
is already many laps into the cycle.

The [window theorem](../../../../window/README.md) proves that
the new delay is at least f, no later than the old delay and less
than n ticks beyond f. The [path proof](src/capped.proof.mkt)
changes only this visit's delay, preserving the arrival state,
the following row's starting state and every sensor constraint.
Consequently any rival through C is represented in a trial at
one of the first C allowed delays. Different rivals can use
different cycle entries and different representatives.

The solver tries a short exact search, then the
[layered pass](../../../README.md). On ambiguity it copies the
log once per selected gap. Each trial rewrites a single sample.
It checks a winning path against the original log. If a path
meets the [interval packing bound](../../../../packing/README.md),
it is already minimal, even when an earlier trial was inconclusive.
Otherwise a decision requires every representative in a sweep to
be conclusive. The winning trial is rerun to reconstruct its
buffers. One final bounded retry is available on status 3.

For L ≥ 1 the solver invokes the layered pass at most
1 + (L − 1)(C + 1) times including reconstructions, plus at most
34L exact row attempts. For C ≥ 1 this costs
O((1 + L C)(L² + L C⁴)) word operations and O(L C + L + C)
words of storage. The bound follows from the executable loop
limits. The proof establishes the validity of conclusive answers.
The solver never enumerates combinations of uncertain gaps. A
case that needs several simultaneous choices can remain open.
[Band splitting](../../../bands/README.md) is another option
when disjoint readings force every state to be used.

If one window leaves the result open, [`pairs::learn`](pairs/README.md)
can choose a second window separately in each branch. It takes another
L scratch samples and first tries to build a minimum cycle directly.

## Validation

All 3,151 native library obligations replayed. All 99 cases agreed
in the interpreter, checked native, ASan and TSan. Interpreter
coverage was 107/114 executable lines. Negative controls left
open goals after an endpoint error, preserving the wrong delay,
using state zero for every source, omitting later representatives,
accepting a fit above the lower bound or treating an inconclusive
branch as an exclusion.

The [native oracle and reproduction](bench/README.md) cover 455,961
log and cap pairs. The new solver agreed with direct successor-table
enumeration on all of them, including 16 fits and 48 exclusions
left unresolved by the previous bounded solver.
