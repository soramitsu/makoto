# How far should multiscale extrema search jump?

**Larger starting strides helped most on earthquakes.** Raising the
learned limit from 64 to 2,048 reduced mean error on every one of the
28 earthquakes for both training strategies. Cross-domain error fell by
41.1% and same-domain error fell by 42.5%. The corresponding reductions
were 8.8% and 2.4% on stars and 4.4% and 0.9% on EEG.

**Most of the benefit was available without training.** A fixed schedule
with 25% uniform exploration and an initial stride of 1,024 had the lowest
mean error across the three equally weighted fields. The clearest benefit
of training was on earthquakes, where a same-domain model beat that fixed
schedule on 22 of 28 events. The 1,024 result came from inspecting the
sweep. Our fixed comparison chosen before this run used 64.

The [pilot benchmark](learn-extrema-pilot.md) tests whether the initial
uniform readings can improve the choice of stride on a new recording.

## Mean error on held-out recordings

Error is the absolute difference between the best reading found and the
exhaustive optimum as a percentage of that recording's range. Lower is
better. Each field averages minima and maxima at three read budgets.
A fixed stride is the actual starting jump. A learned limit allows any
power of two up to that value.

| Schedule | 16 stars | 20 EEG participants | 28 earthquakes | Mean of fields |
|---|---:|---:|---:|---:|
| Adaptive refinement | 3.063 | 8.501 | 11.411 | 7.658 |
| Fixed 64 | 2.129 | 7.221 | 4.642 | 4.664 |
| Fixed 256 | 2.138 | 6.914 | 3.045 | 4.033 |
| Fixed 1,024 | 1.995 | 7.012 | 2.865 | 3.957 |
| Cross-domain ≤64 | 2.389 | 7.351 | 4.961 | 4.900 |
| Cross-domain ≤2,048 | 2.180 | 7.027 | 2.925 | 4.044 |
| Same-domain ≤64 | 2.278 | 7.225 | 4.535 | 4.679 |
| Same-domain ≤2,048 | 2.223 | 7.164 | 2.609 | 3.999 |

Compared with the original 64 limit, the wider cross-domain model
improved on 12/16 stars, 17/20 participants and 28/28 earthquakes.
The same-domain counts were 9/16, 11/20 and 28/28. Both wide models beat
adaptive refinement on 17 of 18 field, direction and budget combinations.
The exception was minimum flux at 512 reads. Adaptive refinement missed
by 1.393% on average, compared with 1.581% for cross-domain training,
1.778% for same-domain training and 1.186% for fixed 1,024.

### How often did learning beat a fixed schedule?

Each cell counts stars, participants or events on which the learned
schedule had strictly lower mean error over the six tasks. Against fixed
1,024 on EEG, cross-domain training won on 12 participants yet had a
slightly higher mean error across all 20. On earthquakes it tied fixed
1,024 on 10 events in addition to its four wins.

| Learned limit of 2,048 | Fixed stride | Stars | EEG | Earthquakes |
|---|---:|---:|---:|---:|
| Cross-domain | 64 | 8/16 | 13/20 | 26/28 |
| Same-domain | 64 | 6/16 | 11/20 | 28/28 |
| Cross-domain | 1,024 | 5/16 | 12/20 | 4/28 |
| Same-domain | 1,024 | 4/16 | 8/20 | 22/28 |

## Where the gains came from

The largest improvement came from finding peak acceleration with few
reads. At 64 reads, the same-domain fits used eight uniform reads and a
1,024-sample jump on every event. At 256 reads they used 64 uniform reads
and a 256-sample jump. Here are the errors for acceleration maxima alone.

| Reads | Adaptive | Fixed 64 | Fixed 1,024 | Cross ≤64 | Cross ≤2,048 | Same ≤64 | Same ≤2,048 |
|---|---:|---:|---:|---:|---:|---:|---:|
| 64 | 42.814 | 24.498 | 14.473 | 24.498 | 14.473 | 23.778 | 13.328 |
| 256 | 17.461 | 2.648 | 1.971 | 4.000 | 1.971 | 2.648 | 1.665 |
| 512 | 7.905 | 0.476 | 0.510 | 1.042 | 0.867 | 0.550 | 0.424 |

On the 12 New Zealand events excluded from all training, mean peak error
at 64 reads fell from 22.477% to 15.413% for the wider same-domain model.
At 256 and 512 reads it rose slightly, from 2.055% to 2.129% and from
0.422% to 0.445%. The large gain at the smallest budget outweighs those
losses in the six-task average.

## How wide a grid is useful?

The table gives mean errors for each learned limit. The cross-domain
fits went above 64 in 17 of 18 cases, choosing 1,024 in 12 cases. No
cross-domain fit chose 2,048. Only one of 150 distinct same-domain fits
chose 2,048, for an acceleration minimum. **A limit of 1,024 captured
essentially all the improvement** on these data.

| Limit | Cross stars | Cross EEG | Cross earthquakes | Same stars | Same EEG | Same earthquakes |
|---|---:|---:|---:|---:|---:|---:|
| 64 | 2.3890 | 7.3511 | 4.9612 | 2.2777 | 7.2254 | 4.5348 |
| 128 | 2.4224 | 7.2791 | 4.7831 | 2.3527 | 7.3198 | 3.9529 |
| 256 | 2.3094 | 7.0031 | 3.3500 | 2.2013 | 7.3186 | 3.0254 |
| 512 | 2.2990 | 7.0727 | 3.3503 | 2.1800 | 7.3535 | 2.8954 |
| 1,024 | 2.1796 | 7.0268 | 2.9245 | 2.2228 | 7.1640 | 2.6090 |
| 2,048 | 2.1796 | 7.0268 | 2.9245 | 2.2228 | 7.1640 | 2.6089 |

Here each fixed stride uses the same quarter-budget pilot. A stride of
256 gave the lowest mean error for EEG. For all three fields, forcing a
jump of 2,048 increased error compared with 1,024.

| Fixed stride | Stars | EEG | Earthquakes | Mean of fields |
|---|---:|---:|---:|---:|
| 16 | 2.791 | 8.038 | 7.316 | 6.048 |
| 32 | 2.688 | 7.862 | 6.439 | 5.663 |
| 64 | 2.129 | 7.221 | 4.642 | 4.664 |
| 128 | 2.323 | 7.165 | 3.998 | 4.495 |
| 256 | 2.138 | 6.914 | 3.045 | 4.033 |
| 512 | 2.256 | 7.068 | 3.000 | 4.108 |
| 1,024 | 1.995 | 7.012 | 2.865 | 3.957 |
| 2,048 | 2.539 | 7.150 | 3.314 | 4.334 |

As a sensitivity check, we recomputed the fixed ranking on each pair of
Kepler, EEG and US earthquake cohorts, excluding New Zealand. The
equal-weight mean favored 1,024 on all three pairs. This check uses
the same evaluation scores, so it supplies no independent test set.

## How often did the search find the true extreme?

Exact recovery counts tied values as hits. Higher is better. For stars,
fixed 64 found the true extreme more often than fixed 1,024, even though
the latter had smaller mean error. For EEG, fixed 256 did best by both
measures. The learned objective minimizes mean error.

| Schedule | Stars | EEG | Earthquakes |
|---|---:|---:|---:|
| Adaptive refinement | 37.92% | 27.25% | 23.73% |
| Fixed 64 | 60.52% | 34.01% | 47.62% |
| Fixed 256 | 59.16% | 35.18% | 48.74% |
| Fixed 1,024 | 57.16% | 34.55% | 47.01% |
| Cross-domain ≤64 | 56.08% | 32.22% | 45.93% |
| Cross-domain ≤2,048 | 56.39% | 33.83% | 46.62% |
| Same-domain ≤64 | 56.27% | 34.28% | 46.64% |
| Same-domain ≤2,048 | 55.70% | 33.82% | 49.14% |

## How the comparison works

We repeated the [cross-domain splits](learn-extrema-cross-domain.md#experimental-design)
on the same 113 recordings. Each method searches for the minimum and maximum
with budgets of 64, 256 and 512 distinct reads. A stride counts retained
samples, including across gaps in a Kepler light curve. The search starts
with uniform draws without replacement, then probes around the most promising
values. The stride falls by a factor of four at each stage, down to one.
For example, a starting stride of 256 gives jumps of 256, 64, 16, 4 and 1.

* **Fixed multiscale** spends one quarter of every budget on uniform
  exploration. We chose 64 as the main fixed comparison before running
  this sweep because most earlier cross-domain fits reached that limit.
  Each of the eight fixed schedules uses the same starting stride across
  all fields, directions and budgets.
* **Learned multiscale** selects both the uniform share (1, 2, 4, 6 or 7
  eighths) and the starting stride (powers of two from one through the
  specified limit). Each fit minimizes mean training error for one
  direction and budget. The maximum grid has 60 schedules. Smaller grids
  use the same scores with the larger strides excluded.
* **Cross-domain training** gives each of the two source fields half the
  weight and uses neither samples nor scores from the target field.
  **Same-domain training** holds out one fold of stars or participants
  or one entire US earthquake. The New Zealand events are always test
  data. Their same-domain models train on all 16 US events.
* **Adaptive refinement** uses three quarters of the budget for uniform
  exploration and then probes adjacent samples.

Training uses seeds 1000–1023. Every method uses the same 101 test seeds
(0–100). We average across stations within each earthquake and give each
star, participant or event equal weight within its field. Repeated searches
measure variation on these recordings. Training folds overlap, and this
sweep revisits the earlier test sets. Choosing the best fixed stride or
learned limit after viewing test results is exploratory.

## Reproduce the sweep

From the repository root with a [bootstrapped seed](../selfhost/README.md#start-without-rust)
and the [checked extracts and their attribution](learn-extrema-cross-domain.md#sources-and-attribution),
run the following commands.

```sh
mkdir -p target/extrema
work=$(mktemp -d)
sh selfhost/learn/extrema/build.sh target/selfhost/makoto-seed "$work/cross_domain" cross_domain
"$work/cross_domain" crates/makoto-learn/examples/extrema/data --strides > target/extrema/strides.csv
python3 -B crates/makoto-learn/examples/extrema/cross_domain.py --strides < target/extrema/strides.csv > target/extrema/strides-summary.csv
```

The [benchmark](../selfhost/learn/extrema/cross_domain.mkt)
checks read counts and uniqueness on every search. Its 14,238 rows cover
1,438,038 test searches. Each row records training IDs, the chosen schedule,
mean absolute and normalized errors, exact and 1% tail hit rates and timing.
The [summary script](../crates/makoto-learn/examples/extrema/cross_domain.py)
checks split membership, schedules, budgets and coverage. In both files,
`cross` and `same` use the original 64 limit, and a suffix such as
`cross256` gives the new limit. A suffix on `fixed` gives the actual stride.
`seismic` pools the `us` and `nz` events. Negative differences favor the
listed method. Win counts pair IDs with a tie tolerance of 1e-8 percentage points.

Add `max` or `min` before `--strides` to run one direction. In the
[Rust API](../crates/makoto-learn/src/extrema/series/multiscale.rs), still to be ported,
`TrainingGroup::measure_rows_up_to` scores all the candidates once.
`RowModel::fit` uses that full table and `RowModel::fit_up_to` restricts
the fit to a smaller limit. `RowModel::fixed_stride` requires no training.
The existing defaults remain 64 for `measure_rows` and 16 for `RowModel::fixed`.
