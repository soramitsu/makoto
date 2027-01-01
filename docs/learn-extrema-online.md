# Updating the stride during extrema search

**The correlation updates did not beat fixed schedules across all three
fields.** Choosing the starting stride and sampling order on training
recordings, then disabling just the updates, reduced error in every
field. The clearest improvement came from spreading coarse readings
more evenly on EEG.

## Results on held-out recordings

Each entry is the mean absolute gap to the true extreme as a percentage
of the recording's range. Lower is better. We average minima and maxima
at 64, 256 and 512 distinct reads. Each star, participant and earthquake
gets one vote in its field after averaging stations within an earthquake.
The last column weights the three fields equally.

| Search | 16 stars | 20 EEG participants | 28 earthquakes | Field mean |
|---|---:|---:|---:|---:|
| Adaptive refinement | 3.0633 | 8.5010 | 11.4109 | 7.6584 |
| Fixed 256 | 2.1383 | 6.9141 | 3.0454 | 4.0326 |
| Fixed 1,024 | 1.9951 | 7.0122 | **2.8649** | **3.9574** |
| Local updates, start 256 | 2.2624 | 7.2180 | 3.3277 | 4.2694 |
| Local updates, start 1,024 | **1.9770** | 7.0374 | 3.2044 | 4.0729 |
| Gap filling with updates, start 256 | 2.2613 | 6.7654 | 3.7168 | 4.2478 |
| Gap filling with updates, start 1,024 | 2.2900 | 6.4957 | 3.7712 | 4.1856 |
| Gap filling with fixed 256 | 2.1648 | **6.4915** | 3.4773 | 4.0445 |
| Gap filling with fixed 1,024 | 2.2145 | 6.5104 | 3.6303 | 4.1184 |

The [previous sweep](learn-extrema-strides.md) identified 1,024 as
the best original starting stride for stars and earthquakes, and 256 for
EEG. We reran all eight original fixed schedules from 16 through 2,048.

* **Stars.** Local updates from 1,024 reduced mean error by 0.0181
  percentage points and won on 7 of 16 stars. Excluding KIC 12644769
  reverses the result, with 0.8290% for local updates and 0.8154% for
  fixed 1,024. The exact hit rate also fell from 57.16% to 55.44% across
  all stars. The small mean gain is sensitive to a few large misses.
* **EEG.** Gap filling with updates from 1,024 beat the original fixed
  256 on 13 of 20 participants. Against gap filling with fixed 1,024 it
  won on 10 and lost on 10. Gap filling with fixed 256 had the lowest
  mean error and found the exact extreme 40.87% of the time, up from
  35.18% with the original fixed 256.
* **Earthquakes.** Local updates from 1,024 lost to fixed 1,024 on
  25 of 28 events. For acceleration maxima at 64 reads, error rose from
  14.47% to 15.95%. Across all six tasks, the US event mean rose from
  2.3567% to 2.8975% and the external New Zealand mean rose from 3.5424%
  to 3.6137%.

### Can training select a better policy?

We selected among the four online policies using only other recordings
in the same field, separately for each direction and budget. The matched
control keeps each assigned starting stride and sampling rule, with the
usual factor-of-four reductions. It shows what the same search would do
without correlation feedback. The final two rows make independent
selections on the same training data.

| Training choice | Stars | EEG | Earthquakes |
|---|---:|---:|---:|
| Selected online policy | 2.2168 | 6.6498 | 3.1215 |
| Same choice with updates off | 2.1161 | 6.5511 | 2.8093 |
| Select among the four controls without updates | 2.1423 | 6.5861 | 2.8097 |
| Select among all eight original fixed strides | 2.2882 | 7.0486 | 2.8074 |

The selected online policy beat its matched control on 5 of 16 stars,
8 of 20 participants and 3 of 28 earthquakes. Training chose gap
filling for 105 of 120 EEG participant tasks and just 2 of 168 earthquake
tasks. A choice applies to all 101 seeds and all stations for the
held-out ID. Training chooses the approach to refinement. The correlation
estimate changes during each individual search.

### Matched read budgets

These entries average the two search directions. The original fixed
column uses the earlier field-specific choice across all three budgets.
The two online columns starting at 1,024 use the same rule across all
fields. The last column uses the training selection above.

| Field | Reads | Original fixed | Local 1,024 | Gap filling 1,024 with updates | Gap filling fixed 256 | Selected online |
|---|---:|---:|---:|---:|---:|---:|
| Stars | 64 | 4.0055 | 3.9664 | 4.7136 | 4.3035 | 4.3609 |
| Stars | 256 | 1.3042 | 1.2937 | 1.4789 | 1.5153 | 1.2754 |
| Stars | 512 | 0.6756 | 0.6707 | 0.6775 | 0.6755 | 1.0142 |
| EEG | 64 | 12.9871 | 13.1245 | 12.6521 | 12.8603 | 13.0349 |
| EEG | 256 | 5.0014 | 5.1542 | 4.5011 | 4.3963 | 4.5011 |
| EEG | 512 | 2.7536 | 2.8334 | 2.3340 | 2.2178 | 2.4134 |
| Earthquakes | 64 | 7.3111 | 8.0523 | 8.9954 | 8.5950 | 8.0544 |
| Earthquakes | 256 | 1.0132 | 1.2657 | 1.7438 | 1.3412 | 1.0621 |
| Earthquakes | 512 | 0.2704 | 0.2953 | 0.5745 | 0.4958 | 0.2481 |

At 512 reads the selected online model beat fixed 1,024 on earthquakes.
The strongest fixed schedule at that budget was 128 with 0.2109% error.

## How the updates work

The [search](../toolchain/learn/extrema/feedback.mkt)
keeps the original uniform quarter-budget pilot. It spends 16, 64 or
128 reads on that pilot and 48, 192 or 384 on refinement. The
[paired pilot](learn-extrema-paired.md) spent some of the initial reads
on partners. Here the extra information comes from refinement itself.

1. Start at 256 or 1,024 rows. Divide the remaining reads equally among
   the stages implied by repeated division by four down to stride one.
   For instance, starting at 1,024 with 64 reads gives eight probes in
   the first stage after 16 uniform draws. The first update uses all
   24 readings.
2. Find the best observed row. Use the nearest half of the observations
   around it, with 8 to 24 points. Fit the [exponential correlation
   model](learn-extrema-paired.md#estimating-the-length) by likelihood
   on the actual row separations. Candidate lengths are powers of two
   from 1 to 2,048. Kepler row distances can span gaps in observation time.
3. For current stride `s`, let `q = max(1, floor(s/4))`. If the fitted
   length is at least `s` and `q > 1`, use `s/2` next. If the length is
   below `q/2` and `q > 4`, use `s/8`. Otherwise use `q`. Flat or
   undersized windows and skipped stages keep the ordinary reduction.
4. Recompute the allocation for the remaining reads. Continue to
   stride one. Observations are never reread. Only the initial uniform
   draws count as uniform reads.

Local updates always probe neighbors of the best eligible rows.
Gap filling splits the widest contiguous unread interval at its midpoint
while the stride exceeds both one and the recording length divided by
the budget. It then uses the same neighbor search. The controls called
`even` in the results apply this gap filling rule without changing the
ordinary schedule. In the gap filling phase the stride controls the time spent
exploring, while the gap determines the actual distance to the next read.

Across 273,912 online test searches, the rule changed 672,197 of
1,331,014 stage transitions. For local searches starting at 1,024, the
mean changes per search were 2.89 on stars, 2.73 on EEG and 2.36 on
earthquakes. The estimates describe neighborhoods selected by the search
itself. They can change as the winner moves and sampling gets denser.
They are heuristic signals for stride selection, with no ground truth
length available on these recordings.

## Protocol and reproduction

The [benchmark](../toolchain/learn/extrema/online.mkt) uses
the [open data and attribution notices](learn-extrema-cross-domain.md#sources-and-attribution)
and the [existing splits](learn-extrema-cross-domain.md#experimental-design).
We hold out one of four folds of Kepler stars or EEG participants, or
one complete US earthquake. All 16 US events supply the fit for the
12 external New Zealand events. No New Zealand event enters training.

Score 15 candidates on 77 eligible traces with seeds 1000–1100.
The [selector](../crates/makoto-learn/examples/extrema/online_fit.py)
ranks policies by mean training ID error, breaking exact ties by method
name. Test scores use seeds 0–100 on 113 recordings. We cache these
scores per candidate and look up the selected policy for each held-out
task. The benchmark checks distinct reads and enforces each budget.
This gives 699,930 training searches and 1,027,170 test searches.
These cohorts informed earlier experiments, so results are exploratory.
Repeated seeds do not add independent subjects or events.

Run from the repository root with a [bootstrapped seed](../toolchain/README.md#start-without-rust).
The decision file must be new.

```sh
set -e
mkdir -p target/extrema
work=$(mktemp -d)
data=crates/makoto-learn/examples/extrema/data
sh toolchain/learn/extrema/build.sh target/toolchain/makoto-seed "$work/online" online
"$work/online" "$data" --train > target/extrema/online-train.csv
"$work/online" "$data" --decisions target/extrema/online-decisions.csv \
    > target/extrema/online.csv
python3 -B crates/makoto-learn/examples/extrema/online.py \
    < target/extrema/online.csv > target/extrema/online-summary.csv
python3 -B crates/makoto-learn/examples/extrema/online_fit.py target/extrema/online-train.csv \
    --choices target/extrema/online-choices.csv \
    < target/extrema/online.csv > target/extrema/online-fit.csv
sh toolchain/learn/extrema/pilot-check.sh target/toolchain/makoto-seed
```

The [summary](../crates/makoto-learn/examples/extrema/online.py) accepts
`--baseline target/extrema/uniform.csv` to check the nine original
controls against the paired experiment. Negative differences favor the
listed method. The decision log records the seed, paid read count,
current stride, ordinary next stride, actual choice and estimated length
at every transition. The choices file records all training IDs for each
held-out task.
