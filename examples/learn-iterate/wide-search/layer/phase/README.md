# Recovering a hidden cycle from later readings

[`phase::attempt`](src/phase.spec.mkt) fits a minimum cycle when
several early arrivals are ambiguous but later observations constrain
their order. It accepts interval readings and elapsed times, including
an exact delay of `usize::MAX`. There is no limit of two uncertain
windows. The model is the [autonomous hidden machine](../../README.md)
with one fixed emission band per state.

## Example

Start with consecutive readings `4 [0,3] [0,3] [0,3] [0,3] 4`.
Visit 2, 0 and 3 at uncertain times, then take three masked readings.
One tick after the last mask, observe `3 1 0 2` at consecutive ticks.

Five disjoint readings force at least five states. The four interior
positions can initially hold any permutation. The last four readings
cannot straddle the marker. They fix the cycle to `4 3 1 0 2`, and
the last masked arrival must be on the marker. Choosing the earliest
allowed delay at each mask can miss that alignment.

[`permutation`](src/phase.mkt) builds the log, tests short storage
and checks the recovered path. For these 16 readings and cap five,
use the following call.

```makoto
let mut path = [Visit { state: 0, delay: 0, saved: cell.value }; 16];
let mut sensor = [cell.value; 5];
let mut mem = [0usize; 75];
let none = Model { status: 0, states: 0, entry: 0, tried: 0 };
let r = phase::attempt(&log, &mut path, &mut sensor, &mut mem, [], [], none);
```

Depend on `jointphase` here and `widesearch` two directories up.
For L samples provide L visits, C sensor bands and at least
max(L, (L − 1) C) indices for the full cycle pass. The actual
reconstruction uses the learned lower bound k in place of C.
The code checks space before subtracting each row and avoids
multiplying the caller's lengths.

To retain the [two-window solver](../split/probe/capped/pairs/README.md)
on inconclusive inputs, call `phase::learn`. Supply L C indices and
two L-row scratch logs for this version.

```makoto
let mut parents = [0usize; 80];
let mut outer = [cell; 16];
let mut inner = [cell; 16];
let r = phase::learn(&log, &mut path, &mut sensor, &mut parents,
                     &mut outer, &mut inner, [], [], none);
```

Only read the returned path and sensor table for status 2.
The last three parameters are erased proof inputs for a rival model.

| Status | Meaning |
| ---: | --- |
| 0 | Malformed input or failed validation |
| 1 | No model through the cap |
| 2 | Minimum fit, checked on the original observations |
| 3 | Undecided, including inadequate workspace |

## How the cycle pass works

1. [`blocks::learn`](../blocks/README.md) computes a lower bound k
   by interval packing. It first tries to construct a cycle directly.
2. On an inconclusive result, use its proposed emissions and process
   the log backward. For every source state and observation keep
   the earliest offset from the lower delay bound that reaches a
   compatible state with a viable suffix. Use k for unreachable.
   Even `usize::MAX` is available as a real delay.
3. For a particular row, find the nearest eligible destination
   by inspecting at most one revolution. Moving the source back
   one slot moves the earliest destination back one slot too. If
   the new destination is eligible, the offset becomes zero.
   Otherwise the previous offset grows by one. Compare the offset
   with the width of this window only when writing the row. A
   longer distance can matter again when the scan wraps.
4. Reconstruct from state zero, intersecting the emission intervals
   on revisits. Verify the resulting model on the original log.
5. If this fails, reset the emissions to full intervals. Split the
   log at uncertain delays. The first run starts at state zero.
   Within each subsequent run try every rotation, advancing by its
   exact delays. A unique compatible rotation narrows the bands.
   Repeat until a pass makes no changes or L passes have run.
   Recompute suffix distances and try reconstruction once more.

One suffix pass costs O(L k) word operations, including reconstruction.
With the initial matching and the bounded run passes, `attempt` costs
O(L² k) for k positive on valid nonempty inputs. Its space including
work arrays is O(L k + C). The combined `learn` retains the polynomial
worst-case time of `pairs::learn`. No loop bound depends on the numeric
width of an uncertain delay.

## Guarantees and limits

The native proof uses the disjoint-interval bound against **all**
competing orbits, including ones with a transient. Each new positive
answer requires `wander::check` on the original log at that bound.
The source proof covers these guarantees even if a proposed rotation
or suffix choice is poor. A failed rotation or conflicting repeated
emission leaves the answer inconclusive. Different visits to the
same state can demand incompatible values. The suffix pass does
not search every joint assignment of unknown emissions. See
[`tail`](src/phase.mkt) for a transient recovered by the fallback.

For inputs where a hidden transient is possible or disjoint
readings span several exact delays, [stride](../stride/README.md)
keeps this cycle pass and adds period exclusions and a search for
nonzero cycle entry. Its separate filter requires just one band
and one index per possible state.

## Qualification

Native replay accepted 3,708/3,708 obligations including dependencies.
All 126 tests and examples agreed across the interpreter, checked
native, ASan and TSan. The interpreter covered 200/206 executable
lines. Three isolated changes each left an open proof obligation.
They removed the final witness check, dropped the delay overflow
guard and returned exclusion for a failed cycle alignment.

The [benchmark and reproduction instructions](bench/README.md)
exercise the cycle pass separately and with the fallback.
