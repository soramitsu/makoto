# Multiscale search on unseen stars and EEG participants

The [benchmark](../toolchain/learn/extrema/multiscale.mkt) fits
the [multiscale search strategy](learn-extrema-earthquakes.md#fitting-the-schedule)
separately on Kepler flux and resting EEG. It reuses the stars, participants,
folds and adaptive refinement baseline of the [transfer benchmark](learn-extrema-transfer.md).
No earthquake measurements or fitted schedules enter these fits.
The [cross-domain experiment](learn-extrema-cross-domain.md) trains on
two entire domains and evaluates the third.

**Learned multiscale search reduced the mean gap on 15 of 16 held-out
stars and 18 of 20 held-out participants.** It recovered the exact
extremum more often on average in every direction and budget combination.
Its mean gap was smaller in 11 of the 12 comparisons.

## Training and generalization

The gap is the absolute difference between the measured winner and
the exhaustive optimum as a percentage of that recording's range.
A smaller gap is better. Exact recovery requires a read of the true
extreme value, counting ties. All scoring uses the original values.

| Dataset | Method | Training gap | Held-out gap | Held-out exact hits | IDs beating refinement by gap |
|---|---|---:|---:|---:|---:|
| Stars | Adaptive refinement | 3.063% | 3.063% | 37.92% | — |
| Stars | Tuned refinement | 3.027% | 3.636% | 36.53% | 7/16 |
| Stars | Fixed multiscale | 2.791% | 2.791% | 55.30% | 14/16 |
| Stars | Learned multiscale | 2.139% | **2.278%** | **56.27%** | 15/16 |
| EEG | Adaptive refinement | 8.501% | 8.501% | 27.25% | — |
| EEG | Tuned refinement | 8.508% | 8.583% | 26.76% | 5/20 |
| EEG | Fixed multiscale | 8.377% | 8.377% | 30.25% | 10/20 |
| EEG | Learned multiscale | 7.155% | **7.302%** | **34.52%** | 18/20 |

Training and held-out gaps differ by about 0.14 percentage points for
stars and 0.15 for EEG. Tuning just the number of uniform probes worsened
the held-out gap in both datasets. The fixed multiscale schedule recovered
almost as many exact stellar extrema as the learned schedule, but it
had a larger average error. On EEG the fitted schedule improved both
measures over the fixed one.

## Held-out results by search target

Each row compares the same recordings with the same 101 seeds. Wins count
IDs with a smaller mean gap under learned multiscale search.

| Target | Reads | Refinement gap | Learned gap | Refinement exact | Learned exact | Wins |
|---|---:|---:|---:|---:|---:|---:|
| Flux minimum | 64 | 11.067% | 7.624% | 8.04% | 25.68% | 15/16 |
| Flux minimum | 256 | 3.017% | 2.513% | 32.55% | 70.36% | 14/16 |
| Flux minimum | 512 | 1.393% | 1.680% | 58.91% | 70.73% | 12/16 |
| Flux maximum | 64 | 1.736% | 1.287% | 11.14% | 24.50% | 14/16 |
| Flux maximum | 256 | 0.747% | 0.410% | 49.57% | 67.14% | 15/16 |
| Flux maximum | 512 | 0.421% | 0.151% | 67.33% | 79.21% | 11/16 |
| EEG minimum | 64 | 12.355% | 10.320% | 4.90% | 10.64% | 17/20 |
| EEG minimum | 256 | 5.416% | 4.414% | 27.28% | 34.85% | 17/20 |
| EEG minimum | 512 | 3.303% | 2.504% | 44.11% | 53.02% | 16/20 |
| EEG maximum | 64 | 18.728% | 17.050% | 7.57% | 11.98% | 14/20 |
| EEG maximum | 256 | 7.409% | 6.088% | 30.10% | 40.99% | 15/20 |
| EEG maximum | 512 | 3.795% | 3.438% | 49.55% | 55.64% | 14/20 |

**The exception was minimum flux at 512 reads.** Multiscale search
improved mean gap on 12 stars, yet the overall gap increased. On Kepler-16
(`KIC12644769`), refinement found the deepest dip in 36.63% of trials,
compared with 5.94% for the learned schedule. Their mean gaps were 15.60%
and 21.32% respectively. This fold selected just 64 uniform probes
followed by jumps starting 64 observations apart. On this star the
second-lowest recorded flux is already 13.60% of the full range above
the minimum. Missing that one sample is expensive. The table includes
the star throughout. Across all six tasks the other two IDs with larger
mean gaps under multiscale search were EEG participants S007 and S015.

## What is trained

* Each fold holds out every observation belonging to one quarter of the
  IDs. The zero-based source row modulo four determines the fold.
  Each fit uses 12 stars and tests on four, or uses 15 participants and
  tests on five. Both quarters for a star stay together. Each ID contributes
  to the held-out result exactly once.
* For each direction and read budget, compute the mean normalized gap
  of 35 candidate schedules independently on each training ID using
  seeds 1000–1023. The implementation caches one loss table per ID.
  Only the training IDs' tables enter the fold's choice. Freeze the
  schedule before evaluation with seeds 0–100.
* All strategies start from the same seed-specific uniform permutation
  without replacement. Adaptive refinement uses 75% of the budget for
  exploration and then examines adjacent rows. Tuned refinement selects
  the uniform share from 1, 2, 4, 6 or 7 eighths and keeps adjacent steps.
  Learned multiscale search chooses among the same shares and seven
  starting strides. After exploration, it checks neighbors of the strongest
  measured values at progressively finer strides down to one row.
* **Stars.** The [Kepler cohort](../crates/makoto-learn/examples/extrema/data/astronomy/cohort/README.md)
  contains 77,889 retained Q1 and Q2 flux samples in electrons/s.
  Gaps and removed observations make the time between neighboring rows
  variable. The [row schedules](../toolchain/learn/extrema/staged.mkt)
  use strides of 1, 2, 4, 8, 16, 32 or 64 retained observations. A jump
  can cross a gap between quarters. The fixed control uses a 25% pilot
  and a 16-row stride. Twenty of 24 learned schedules started at 64 rows.
* **EEG.** The [participant cohort](../crates/makoto-learn/examples/extrema/data/neuroscience/cohort/README.md)
  contains 192,000 signed C3 measurements in µV from the first minute
  of eyes-open rest at 160 Hz. The time-based model considers one sample
  or 10, 20, 40, 80, 160 or 320 ms rounded to the nearest sample.
  The fixed control uses a 25% pilot and an 80 ms starting stride.
  The learned schedules ranged from 40 to 320 ms.
* The observer counts every read and rejects duplicate probes. Only the
  scorer uses the exhaustive optimum during evaluation. For a training
  ID, average the three fits including it. The overview then averages
  the six direction and budget combinations within each ID before
  pairing with refinement and giving every ID equal weight.

These are early confirmed planet hosts and one EEG channel under one
condition. Seed repetitions measure variation in the search on those
recordings. A measured extremum may be an artifact. The comparison
does not classify transits or physiological events.

## Reproduce offline

From the repository root with a [bootstrapped seed](../toolchain/README.md#start-without-rust)
and Python 3, run

```sh
for field in astronomy neuroscience
do
    python3 -B "crates/makoto-learn/examples/extrema/data/$field/cohort/refresh.py" --check || exit 1
done
mkdir -p target/extrema
work=$(mktemp -d)
sh toolchain/learn/extrema/build.sh target/toolchain/makoto-seed "$work/multiscale" multiscale
"$work/multiscale" crates/makoto-learn/examples/extrema/data > target/extrema/multiscale.csv
sh toolchain/learn/extrema/studies-check.sh target/toolchain/makoto-seed
report=crates/makoto-learn/examples/extrema/transfer.py
python3 -B "$report" --multiscale < target/extrema/multiscale.csv > target/extrema/multiscale-summary.csv
python3 -B "$report" --multiscale --overview < target/extrema/multiscale.csv > target/extrema/multiscale-overview.csv
```

The detailed CSV contains 3,456 rows covering 349,056 evaluation searches,
including 87,264 on held-out IDs. A schedule such as `2/8-64rows`
uses one quarter of the probes for exploration and starts refinement
64 retained rows away. For EEG, `0ms` denotes adjacent refinement.
The [report script](../crates/makoto-learn/examples/extrema/transfer.py)
checks memberships, budgets and frozen schedules. Negative gap deltas
favor the listed method. Median timings cover the search alone, over
values ranked in advance. Use read counts to compare measurement cost.
The [check](../toolchain/learn/extrema/studies-check.sh) compares the averages
with the first table and tests every row.

## Credits

NASA's Kepler mission provided the [light curves via MAST](https://archive.stsci.edu/missions-and-data/kepler).
EEG data and results contain information from Gerwin Schalk's
[EEG Motor Movement/Imagery Dataset v1.0.0](https://physionet.org/content/eegmmidb/1.0.0/)
(PhysioNet, 2009), available under the
[Open Data Commons Attribution License v1.0](https://physionet.org/content/eegmmidb/view-license/1.0.0/).
Keep this credit and license with the results.
