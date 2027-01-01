# When should the pilot change the starting stride?

**The confidence check prevented costly changes, but no pilot strategy
beat the best fixed schedules across all three fields.** The same-domain
model with both changes beat fixed 1,024 on 22 of 28 earthquakes. Its
mean error was 2.0% lower. On stars, mean error was 4.9% higher than
fixed 1,024. On EEG it was 1.4% higher than fixed 256.

The [paired sampling experiment](learn-extrema-paired.md) tests whether
measuring shorter lags on purpose helps at the same read budgets.

## Mean error on held-out recordings

Each entry is the absolute difference between the best reading found
and the true extreme as a percentage of the recording's range. Lower is
better. Each field averages minima and maxima at three read budgets.
The last column gives each field equal weight. The [previous stride
sweep](learn-extrema-strides.md) identified fixed 1,024 for stars and
earthquakes and fixed 256 for EEG. We reran all eight fixed schedules.

| Strategy | 16 stars | 20 EEG participants | 28 earthquakes | Mean of fields |
|---|---:|---:|---:|---:|
| Adaptive refinement | 3.0633 | 8.5010 | 11.4109 | 7.6584 |
| Fixed 64 | 2.1287 | 7.2209 | 4.6415 | 4.6637 |
| Fixed 256 | 2.1383 | 6.9141 | 3.0454 | 4.0326 |
| Fixed 1,024 | 1.9951 | 7.0122 | 2.8649 | 3.9574 |
| Same field, static | 2.0959 | 7.0046 | 2.8070 | 3.9692 |
| Same field, pilot | 2.2327 | 7.0902 | 2.8134 | 4.0454 |
| Same field, confidence only | 2.0932 | 7.0062 | 2.8140 | 3.9711 |
| Same field, length only | 2.2598 | 7.0710 | 2.8242 | 4.0517 |
| Same field, length and confidence | 2.0928 | 7.0083 | 2.8062 | 3.9691 |
| Other fields, static | 2.1233 | 6.9982 | 2.8588 | 3.9934 |
| Other fields, pilot | 2.2159 | 7.0157 | 2.9615 | 4.0644 |
| Other fields, confidence only | 2.1363 | 6.9985 | 2.8588 | 3.9979 |
| Other fields, length only | 2.2324 | 6.9983 | 2.9721 | 4.0676 |
| Other fields, length and confidence | 2.1496 | 6.9981 | 2.8589 | 4.0022 |

The combination improved on the original same-domain pilot in 14 of
18 field, direction and budget combinations. It beat adaptive refinement
in all 18. Relative to the learned static stride it won five, tied seven
and lost six. Its equal-field mean differed from static by less than
0.0001 percentage points. The extra decimal places show how close the
sample means were. They do not imply that differences this small will
generalize.

For a single training-free schedule, fixed 1,024 still had the lowest
mean across fields. For earthquake data, the [earlier same-domain
fit](learn-extrema-strides.md#mean-error-on-held-out-recordings) that
also varied the uniform fraction still leads at 2.609% mean error.

## How often did the model switch?

A switch uses a different stride from the training fold's static choice.
All columns here use same-domain training. The last two columns compare
the combined model to the indicated control, in wins/ties/losses by ID.

| Test field | Original pilot | Confidence only | Length only | Both | vs. static | vs. best fixed |
|---|---:|---:|---:|---:|---:|---:|
| Stars | 48.37% | 0.81% | 49.16% | 0.76% | 4/9/3 | 11/0/5 |
| EEG | 39.66% | 0.48% | 41.25% | 0.52% | 2/12/6 | 7/3/10 |
| Earthquakes | 50.30% | 1.56% | 49.89% | 1.56% | 13/1/14 | 22/0/6 |

On stars, the combined policy won on more IDs than fixed 1,024 but
lost more on its misses. On earthquakes, the static fit already beat
fixed 1,024 on 22 events. The combined model's improvement over static
was just 0.0008 percentage points. Its mean error fell from 2.3215% to
2.3160% on US events and rose from 3.4544% to 3.4598% on the external
New Zealand events.

### Does a larger pilot help?

Each row below averages the two directions. The fixed column uses the
same field-specific choice at all three budgets. The final column is the
combined model's switch rate. A better estimate of correlation length
at a larger budget did not yield a consistent improvement in search.

| Test field | Reads | Fixed | Static | Pilot | Confidence | Length | Both | Switches |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Stars | 64 | 4.0055 | 4.1724 | 4.0572 | 4.1637 | 4.0453 | 4.1626 | 1.89% |
| Stars | 256 | 1.3042 | 1.4064 | 1.7861 | 1.4070 | 1.7265 | 1.4069 | 0.19% |
| Stars | 512 | 0.6756 | 0.7089 | 0.8546 | 0.7089 | 1.0076 | 0.7089 | 0.22% |
| EEG | 64 | 12.9871 | 13.2117 | 13.1976 | 13.2151 | 13.1815 | 13.2185 | 1.24% |
| EEG | 256 | 5.0014 | 5.0382 | 5.1999 | 5.0382 | 5.1709 | 5.0382 | 0.00% |
| EEG | 512 | 2.7536 | 2.7640 | 2.8732 | 2.7653 | 2.8606 | 2.7683 | 0.32% |
| Earthquakes | 64 | 7.3111 | 7.3081 | 7.3042 | 7.3289 | 7.3131 | 7.3058 | 4.15% |
| Earthquakes | 256 | 1.0132 | 0.8583 | 0.8759 | 0.8583 | 0.8918 | 0.8583 | 0.46% |
| Earthquakes | 512 | 0.2704 | 0.2546 | 0.2601 | 0.2546 | 0.2678 | 0.2546 | 0.07% |

At 256 and 512 reads, almost all choices in the combined model retained
the static stride. On EEG, adding correlation length without the check
reduced mean error from 7.0902% to 7.0710%. That still left it behind
the static model and fixed 256. With training on the other two fields,
the combined model switched on 3.32% of draws for stars, 0.09% for EEG
and 0.13% for earthquakes.

### A costly switch the check prevented

The [earlier benchmark](learn-extrema-pilot.md#how-often-did-the-pilot-help)
identified a large miss on KIC 12644769. When searching for minimum
flux with 256 reads, the same-domain model proposed reducing its
64-row stride to 16 on 61 of the 101 draws. Adding correlation length
reduced that count to 48. With the confidence check both models kept
stride 64 on every draw.

| KIC 12644769, minimum at 256 reads | Mean error |
|---|---:|
| Original pilot | 43.92% |
| With correlation length | 42.21% |
| Both guarded variants and the static fit | 31.64% |
| Fixed 1,024 | 27.19% |

The check prevented a regression relative to the static model. This
example also shows its limitation when the static choice is suboptimal.

## How a switch is made

The [original pilot model](learn-extrema-pilot.md) predicts the normalized
error of eight starting strides from the first quarter of the search
budget. Its **static** control takes the stride with the lowest mean
training error for that direction and budget. The pilot can propose a
different stride on every draw. This experiment tests two changes to the
same fitted policy.

* **Confidence check.** Fit the model again with each training star,
  participant or earthquake omitted in turn. On a new pilot, compare the
  predicted error of the static stride with the proposed stride. Use this
  same pair in every refit, even if a refit prefers a third stride.
  Accept the proposal only when the full model's predicted reduction
  exceeds twice its group jackknife standard error. Otherwise keep the
  static stride.
* **Local correlation length.** Add a single predictor to the original
  ten features. Estimate the distance in retained rows at which readings
  near the best pilot observation lose much of their correlation. Fit
  the same ridge regressions with the log of one plus this distance.
  This estimate uses only the paid uniform readings.

For a training field with `m` groups and predicted reductions `d_i` after
each omission, its contribution to the estimated variance is
`(m − 1) / m × sum((d_i − mean(d))²)`. With two training fields, the
refits keep equal field weights. Sum the two variance contributions
before taking the square root. The factor of two was fixed before
scoring. It measures sensitivity to the training groups. It does not
give a calibrated probability that the switch will succeed, especially
after comparing eight choices or transferring to another field.

### Estimating correlation length

The [implementation](../toolchain/learn/extrema/prefix.mkt)
takes the nearest half of the pilot readings to the best observation,
with a minimum of eight. The lag is the actual row separation. For
Kepler, gaps in observation time mean a row count has no fixed duration.
Each observation is paired with up to 16 following observations in this
window. Pairs are grouped by powers of two in lag, merging sparse bins
until each has at least six pairs.

For each bin, take half the mean squared difference between the paired
values. Interpolate from zero to the first point where this empirical
semivariogram reaches `(1 − exp(−1))` times the window's sample variance.
This gives an approximate correlation length in rows. Fewer than eight
readings, zero local variance or no crossing leave the length unavailable.
The length feature then receives zero. Close pairs can be scarce even
when an estimate exists.

We obtained a length estimate for 67,275 of 68,478 unique combinations
of trace, direction, budget and seed. The table shows medians in rows
over available estimates, with each station counted separately for this
diagnostic. The number of readings changes the estimated scale
substantially. These values describe the sampled series and are
sensitive to the spacing of the pilot readings.

| Field | 16 pilot reads | 64 pilot reads | 128 pilot reads |
|---|---:|---:|---:|
| Stars | 341.8 | 280.0 | 51.1 |
| EEG | 277.4 | 34.0 | 20.2 |
| Earthquakes | 446.1 | 183.6 | 162.8 |

### Check on signals of known length

The [simulation](../toolchain/learn/extrema/lengths.mkt)
uses stationary Gaussian AR(1) signals of 8,192 rows. At lag `h` the
population correlation is `exp(−h/L)`. We generated 256 traces for each
true length `L` and used the real maximum search with nested pilots.
Entries below give the median available estimate, followed by the
percentage of **all** trials within a factor of two of the true length.

| True length in rows | 16 pilot reads | 64 pilot reads | 128 pilot reads |
|---|---:|---:|---:|
| 4 | 214.1 (0.0%) | 14.8 (18.8%) | 6.9 (53.9%) |
| 32 | 217.2 (4.3%) | 48.6 (62.9%) | 36.4 (85.2%) |
| 256 | 358.8 (66.0%) | 237.8 (76.2%) | 219.7 (82.0%) |
| 1,024 | 499.8 (48.4%) | 439.9 (39.1%) | 445.6 (36.3%) |

The shortest pilot rarely observes pairs close enough to distinguish
the 4-row and 32-row scales. With 128 pilot readings the estimates for
32 and 256 rows are much more informative. Very long scales remain
difficult within a finite local window. This is a check on the
estimator, separate from training or testing on scientific recordings.

## Protocol and reproduction

We kept the [original splits](learn-extrema-cross-domain.md#experimental-design)
and [pilot protocol](learn-extrema-pilot.md#evaluation). Each search
spends 16, 64 or 128 uniform reads from a total budget of 64, 256 or 512.
We test minima and maxima separately. The eight fixed controls all spend
the same quarter on uniform sampling. Adaptive refinement uses three
quarters. The models learn on 512 training seeds (1000–1511), then
search with 101 different seeds (0–100). Each earthquake has one vote
after averaging stations. The 12 New Zealand earthquakes never enter
training. These are previously studied cohorts, so the comparison is
exploratory. Repeated samples do not add independent recordings.

The [benchmark](../toolchain/learn/extrema/pilot.mkt) runs
19 methods on 113 traces for 1,301,082 test searches. It checks for
duplicate reads and enforces the budget. Run from the repository root
with a [bootstrapped seed](../toolchain/README.md#start-without-rust)
and the [checked data and source credits](learn-extrema-cross-domain.md#sources-and-attribution).
Each decision file must be new.

```sh
mkdir -p target/extrema
work=$(mktemp -d)
for program in pilot lengths
do
    sh toolchain/learn/extrema/build.sh target/toolchain/makoto-seed "$work/$program" "$program" || exit 1
done
"$work/pilot" crates/makoto-learn/examples/extrema/data confidence \
  --decisions target/extrema/confidence-decisions.csv > target/extrema/confidence.csv
python3 -B crates/makoto-learn/examples/extrema/pilot.py --confidence \
  --decisions target/extrema/confidence-decisions.csv < target/extrema/confidence.csv > target/extrema/confidence-summary.csv
"$work/lengths" plain > target/extrema/confidence-lengths.csv
sh toolchain/learn/extrema/pilot-check.sh target/toolchain/makoto-seed
```

The [summary](../crates/makoto-learn/examples/extrema/pilot.py) uses
`same` and `cross` for static fits. The suffix `_pilot` denotes the original
model, `_confident` applies the confidence check, `_length` adds the
correlation feature and `_length_confident` applies both. The `seismic`
rows pool `us` and `nz`. Negative differences favor the listed method.
The decision log records actual strides, proposals, predicted gains
and standard errors in fractions of range, and correlation lengths
in rows. Zero denotes an unavailable or unused length.
With `--decisions`, the script verifies the per-seed threshold decisions,
matched predictions and stride histograms against the score file.
