# Choosing an extrema search stride from the first readings

**The pilot did not beat the strongest fixed schedules across all three
fields.** On earthquakes, the same-domain pilot reduced mean error by 1.8%
relative to fixed 1,024. Learning one stride per direction and budget
already reduced error by 2.0%. On stars and EEG, both pilot models had
higher mean errors than the leading fixed schedule.

## Results on held-out recordings

The numbers are absolute errors as percentages of each recording's range.
Lower is better. The last column gives the three fields equal weight.
The [previous sweep](learn-extrema-strides.md) identified fixed 1,024
as the strongest single schedule across fields and fixed 256 as the
best for EEG. All eight fixed strides were run again.

| Strategy | 16 stars | 20 EEG participants | 28 earthquakes | Mean of fields |
|---|---:|---:|---:|---:|
| Adaptive refinement | 3.063 | 8.501 | 11.411 | 7.658 |
| Fixed 64 | 2.129 | 7.221 | 4.642 | 4.664 |
| Fixed 256 | 2.138 | 6.914 | 3.045 | 4.033 |
| Fixed 1,024 | 1.995 | 7.012 | 2.865 | 3.957 |
| Same-domain static | 2.096 | 7.005 | 2.807 | 3.969 |
| Same-domain pilot | 2.233 | 7.090 | 2.813 | 4.045 |
| Cross-domain static | 2.123 | 6.998 | 2.859 | 3.993 |
| Cross-domain pilot | 2.216 | 7.016 | 2.962 | 4.064 |

The earlier same-domain model that tuned **both** the uniform share and
stride scored 2.223%, 7.164% and 2.609%, respectively. The new pilot
model improved its EEG result, but fixed 256 still won there. The earlier
model remains the strongest tested option for earthquake mean error.

The [confidence and correlation benchmark](learn-extrema-confidence.md)
tests whether to keep the static stride when the proposed gain is
uncertain and whether local correlation length improves the proposal.

### How often did the pilot help?

Each cell counts independent IDs with lower mean error over the six
tasks. The static comparison uses the corresponding training source.

| Training | Comparison | Stars | EEG | Earthquakes |
|---|---|---:|---:|---:|
| Same domain | Best fixed in field | 11/16 | 6/20 | 17/28 |
| Same domain | Learned static | 9/16 | 7/20 | 13/28 |
| Same domain | Adaptive refinement | 15/16 | 16/20 | 28/28 |
| Other two fields | Best fixed in field | 10/16 | 7/20 | 15/28 |
| Other two fields | Learned static | 2/16 | 10/20 | 14/28 |
| Other two fields | Adaptive refinement | 14/16 | 16/20 | 28/28 |

The size of a miss matters. The same-domain pilot won on most stars
against fixed 1,024, yet lost on mean error. For example, at 256 reads
on KIC 12644769's flux minimum, it chose stride 16 on 61 of 101 draws.
It missed by 43.92% on average. The training fold's static choice of
64 missed by 31.64% and fixed 1,024 by 27.19%. That star alone accounts
for the increase over the static control on the 256-read minimum task.
All stars remain in the results.

For peak acceleration at 64 reads, the same-domain pilot averaged
14.461% error against 14.473% for fixed 1,024. It won on 12 events, tied
on five and lost on 11. At 256 reads, fixed 256 averaged 1.665% against
the pilot's 1.700%. The small advantage at 64 reads gives little reason
to switch strategies.

### Does the stride match the particular uniform sample?

The shuffled control keeps the same stride frequencies on every trace,
then breaks the link between the pilot readings and the chosen stride.
Negative differences mean the match helped. Switches are relative to
the matched learned static model.

| Training | Target | Switches | Pilot error | Shuffled error | Difference in percentage points |
|---|---|---:|---:|---:|---:|
| Same domain | Stars | 48.4% | 2.2327 | 2.2547 | −0.0220 |
| Same domain | EEG | 39.7% | 7.0902 | 7.0928 | −0.0026 |
| Same domain | Earthquakes | 50.3% | 2.8134 | 2.8994 | −0.0860 |
| Other two fields | Stars | 30.1% | 2.2159 | 2.1935 | +0.0224 |
| Other two fields | EEG | 47.2% | 7.0157 | 7.0156 | +0.0001 |
| Other two fields | Earthquakes | 48.5% | 2.9615 | 3.0302 | −0.0687 |

The most useful pairing was on earthquakes. Most of the same-domain
gain over shuffling came from the US events (0.1475 percentage points).
The difference was only 0.0040 points on the external New Zealand events.
Even where pairing helped, the model switched to weaker strides often
enough to lose to the static control on average.

## What the model sees

The [pilot model](../toolchain/learn/extrema/ridge.mkt)
spends one quarter of the budget on uniform sampling without replacement,
rounded up. It then chooses one starting stride from 16, 32, 64, 128, 256,
512, 1,024 and 2,048 retained samples. It keeps the readings, their priority
queue and the set of visited indices. The remaining probes use the same
[coarse-to-fine search](learn-extrema-strides.md#how-the-comparison-works)
as the fixed schedules. The stride decision happens once per search, so
different draws on the same recording can lead to different choices.

For a minimum, the model reverses the orientation of the readings. It
scales values to the range observed **within the pilot** and positions to
the recording length. The ten predictors describe

* the gap between the two best readings, the mean, middle order statistic
  and interquartile spread
* the winning position, distance to the nearer edge, distance to the
  runner-up and average distance to the four strongest positions
* the mean absolute change between successive pilot readings in time
  order and the value measured closest in time to the winner.

A flat pilot gives a zero feature vector. The predictor receives no
recording identifiers, sample rate, exhaustive optimum or full-recording
range at inference. Only the [pilot features](../toolchain/learn/extrema/prefix.mkt)
need numeric values. The [search](../toolchain/learn/extrema/walk.mkt)
compares the order of the original readings to find the winner.

## What is learned

On each complete training trace we repeat the uniform sample with 512
seeds (1000–1511). For each prefix, we simulate all eight continuations and
measure their absolute errors divided by the full training trace's range.
The learner stores feature and loss moments per group. These suffice to fit
eight linear ridge regressions, one per stride, without retaining examples.
We standardize each feature with a minimum standard deviation of 0.02,
add 0.5 to the diagonal of the standardized covariance matrix and limit
predictions to inputs within three standard deviations of each feature mean.
The model chooses the stride with the lowest predicted error.

The comparison holds the uniform fraction, stride choices, training data
and seeds constant between the two learned variants. The **static** control
uses the stride with the smallest mean training error. The **pilot** variant
adds the feature-dependent correction. Both fit separately for each budget
and direction. The [earlier learned schedules](learn-extrema-strides.md)
also varied the uniform fraction and used 24 training seeds.

## Evaluation

The [original splits](learn-extrema-cross-domain.md#experimental-design)
keep all recordings of a star, participant or earthquake together.
Same-domain fits use four folds for stars and EEG and leave out one
earthquake at a time for US events. The 12 New Zealand events remain
outside all training and use the same-domain model fit on all 16 US
events. Cross-domain fits give each of the two other fields half the
weight. Earthquake stations are averaged within events in training and
evaluation.

We test minima and maxima with 64, 256 and 512 reads and matched test
seeds 0–100. The [benchmark](../toolchain/learn/extrema/pilot.mkt)
checks every search for duplicate reads and budget use. The 113 recordings
and 13 methods give 890,214 test searches. Results average seeds and
stations before giving each of the six tasks and each ID equal weight
within its field. The 101 draws per task describe sampling variation on
that recording. The experiment revisits previously benchmarked data.

We also test whether the pilot helps match the stride to a particular
draw. For each trace, budget and direction, we keep the counts of
selected strides and consider every permutation of those choices across
the 101 seeds. The expected error is the sum of the fixed-stride errors
weighted by their selection frequencies. This gives the exact mean over
shuffles without additional searches. It preserves any preference for a
stride on this recording while removing its association with a specific
uniform sample. A lower observed error than this shuffled control is
evidence that the pairing helped on that set of draws.

## Reproduction

Use the [checked extracts and source credits](learn-extrema-cross-domain.md#sources-and-attribution)
from the repository root, with a [bootstrapped seed](../toolchain/README.md#start-without-rust).

```sh
mkdir -p target/extrema
work=$(mktemp -d)
sh toolchain/learn/extrema/build.sh target/toolchain/makoto-seed "$work/pilot" pilot
"$work/pilot" crates/makoto-learn/examples/extrema/data plain \
  --decisions target/extrema/pilot-decisions.csv > target/extrema/pilot.csv
python3 -B crates/makoto-learn/examples/extrema/pilot.py < target/extrema/pilot.csv > target/extrema/pilot-summary.csv
```

The optional decision file must be new. It lists choices in seed order.
Add `max` or `min` and `64`, `256` or `512` to run one part of the study.
The [check](../toolchain/learn/extrema/pilot-check.sh) repeats this study
and the [confidence](learn-extrema-confidence.md), [paired](learn-extrema-paired.md)
and [online](learn-extrema-online.md) ones on the tasks with 64 reads, or on
all of them with `--all`. It compares each row and decision with recorded
results. The raw results
include a histogram of chosen strides in ascending stride order, training
IDs, average errors, exact and 1% tail hit rates and median timing including
observer overhead. The [report script](../crates/makoto-learn/examples/extrema/pilot.py)
checks the splits, coverage, histograms and matched controls.
`same` and `cross` denote the static models here. The suffix `_pilot`
indicates a decision based on the uniform sample. `seismic` combines
the events in `us` and `nz`. Negative gap differences favor the listed
method. Paired wins count IDs, with ties within 1e-8 percentage points.
For pilot models, `switch_pct` measures how often the prediction differs
from the matched static stride. `shuffled_gap_pct` gives the permutation
mean and `delta_vs_shuffled_pp` is observed error minus that mean.
