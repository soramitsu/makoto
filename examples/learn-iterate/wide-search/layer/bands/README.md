# Splitting an uncertain reading at a tight state cap

[`bands::learn`](src/bands.spec.mkt) tries the [layered solver](../README.md)
first. An undecided result can mean that several hidden paths end in
the same state while disagreeing about the sensor elsewhere. This
solver uses disjoint observations to separate those possibilities,
even when the time windows run up to `usize::MAX`.

## Example

Suppose the cap is three and these are the observed bands.

| Observation | Reading | Gap from preceding observation |
| ---: | --- | --- |
| 0 | marker `i64::MAX` | 0 |
| 1 and 2 | [`i64::MIN`, 8] | 1 |
| 3 | marker `i64::MAX` | 1 |
| 4 | [−4, 0] | [2, `usize::MAX`] |
| 5 to 11 | fully masked | [1, `usize::MAX`] |
| 12 | [1, 6] | [1, `usize::MAX`] |
| 13 | [1, 6] | 1 |

The marker, low and high readings are disjoint, so the model must
use all three states. The first four observations force a cycle
returning to the marker. Reading 1 belongs to the low or high
state. Fix it first to the intersection with low, then independently
with high. Neither assignment lets the only high state emit twice
one tick apart. Status 1 excludes the cap. Changing reading 12 to
[−4, 0] permits a three-state fit. Status 2 includes a path and
sensor checked against the original observations.

See the [`marker` examples](src/bands.mkt) for both outcomes and a
window within 30 ticks of the largest delay.

## API

```makoto
let mut path = [blank(); 14];
let mut sensor = [low; 3];
let mut mem = [0usize; 42];
let mut copy = [mixed; 14];
let mut ids = [0usize; 14];
let none = Model { status: 0, states: 0, entry: 0, tried: 0 };
let m = bands::learn(&log, &mut path, &mut sensor, &mut mem, &mut copy, &mut ids, [], [], none);
```

Use `jointbands` and `widesearch` as in the [benchmark](bench/Kamotsu.toml).
For L samples and state cap C, give `path`, `copy` and `ids` exactly
L slots each. Supply L × C parent indices in `mem` to support all
candidate sizes. The three final arguments are erased values for a
competing path, sensor table and model. Only consume output buffers
on status 2. Status 0 means invalid input or a failed check. Status 3
is inconclusive, including short parent storage.

## Why the split covers every explanation

1. Compute a [packing](../../packing/README.md) of pairwise disjoint
   observed intervals. Split only when its size equals C. The packing
   gives a lower bound on the state count for every rival.
2. Take any rival through the cap. Each packed observation visits a
   different state because one fixed sensor cannot belong to two
   disjoint intervals. This uses **every** state. The [rank proof](src/bands.proof.mkt)
   counts packed visits with state number below a threshold. The count
   rises by at most one per threshold and reaches C at threshold C.
   Omitting any state would make that impossible.
3. For a non-singleton observation, try its intersection with each
   packed interval. If a rival visits the same state at both rows,
   its entire sensor interval fits in the intersection. The proof
   keeps its path, sensor and times unchanged. A disjoint pair has
   no such rival. Endpoints that just touch are valid.
4. A checked fit in any branch is minimum by the packing bound.
   Exclusion requires ruling out **all** branches of one observation.
   An unresolved or unchanged branch blocks exclusion. Another
   observation can still give a conclusive result.

No two observations are split together. The algorithm skips fully
masked readings and resets the working copy after an inconclusive
sweep. There are at most 1 + L C layered solves. Using the layered
loop bounds gives O((1 + L C)(L² + L C⁴)) word operations and
O(L C + L + C) words of storage for nonempty logs. The proof covers
the meaning of decisive results. A mixed-window input can still
return status 3, in particular when the cap is loose. `tried` is the
returning model's counter. An exclusion by a complete sweep reports
zero.

See [native measurements and reproduction](bench/README.md).
