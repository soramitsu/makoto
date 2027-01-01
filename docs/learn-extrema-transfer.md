# Do learned extrema searches generalize to new recordings?

The [Makoto benchmark](../toolchain/learn/extrema/transfer.mkt)
fits the [regional and lag models](learn-extrema.md#learning-time-offsets)
and compares them with adaptive refinement at equal read budgets.
It uses 663,689 observations from 53 recordings. The three recordings in
the [single-recording examples](learn-extrema-open.md) remain separate.
The [earthquake benchmark](learn-extrema-earthquakes.md) takes the next
step by holding out entire events and testing on another network.
The [multiscale comparison](learn-extrema-multiscale.md) uses the same
star and participant folds as this benchmark.

## Results on unseen recordings

**Lag search transferred best to the stars. Combined search led across
Parkfield stations, but its advantage disappeared when we held out the
whole dense array. Adaptive refinement led on EEG.**

Each cell shows the mean gap from the true extremum as a percentage of
the recording's range. Smaller is better. We gave both directions and all
three budgets equal weight within each ID, then averaged IDs equally.
The two columns per domain show how the same set of IDs performed when
included in training and when held out. The untrained methods give the
same scores in both columns.

| Method | Stars, train | Stars, test | Stations, train | Stations, test | EEG, train | EEG, test |
|---|---:|---:|---:|---:|---:|---:|
| Adaptive refinement | 3.063 | 3.063 | 14.246 | 14.246 | 8.501 | **8.501** |
| Region | 3.258 | 4.141 | 14.816 | 14.873 | 12.736 | 14.226 |
| Lag | 2.920 | **2.922** | 14.525 | 14.447 | 8.886 | 8.999 |
| Combined | 2.246 | 2.929 | 10.990 | **10.996** | 8.310 | 9.181 |
| Regional tie-break | 2.891 | 2.954 | 14.500 | 14.435 | 8.867 | 9.007 |
| Uniform | 4.285 | 4.285 | 18.394 | 18.394 | 13.896 | 13.896 |
| Stratified | 4.115 | 4.115 | 17.913 | 17.913 | 13.564 | 13.564 |

* **Stars.** Lag beat refinement on 12 of 16 stars by mean gap. For
  minima at 64 reads it lowered the gap from 11.07% to 10.02%. At
  512 reads refinement led for minima, 1.39% to 1.45%. Across all six
  tasks the exact hit rates were close, 37.27% for lag and 37.92% for
  refinement. Combined search lost much of its in-sample advantage.
* **EEG.** Combined search beat refinement on the training average and
  only 3 of 20 held-out participants. Refinement recovered the exact
  extreme in 27.25% of trials, compared with 19.07% for combined search.
  Lag beat refinement for maxima at 64 reads on 14 participants. Its
  mean gap was larger than refinement's for the other five tasks.
* **Stations.** Combined search beat refinement on all 17 held-out
  stations by mean gap. Exact hits rose from 20.09% to 25.46%. Training
  on other stations in the same array matters for interpreting that gain.

### Holding out the dense array

The table below uses the same 12 UPSAR stations for scoring in every
column. It isolates **maximum acceleration** because near-zero minima
are much easier to approximate. Values are mean gaps in percent of range.

| Reads | Refinement | Combined, nearby stations in training | Combined, regional stations only |
|---:|---:|---:|---:|
| 64 | 51.30 | **42.96** | 52.29 |
| 256 | 27.68 | **21.25** | 31.54 |
| 512 | 16.86 | **11.37** | 22.65 |

At 512 reads, combined search found the exact peak in 51.73% of trials
with nearby stations in training and 24.01% with only regional stations.
Refinement reached 39.77% in both evaluations. Across both directions
and all caps, combined search went from beating refinement on 12 of 12
array stations to beating it on none. For a new array, these results
favor starting with adaptive refinement and validating any learned
regional preferences on separate recordings.

## Recordings and splits

| Domain | IDs | Samples | Scalar optimized in both directions |
|---|---:|---:|---|
| [Kepler-2 through Kepler-17](../crates/makoto-learn/examples/extrema/data/astronomy/cohort/README.md) | 16 stars | 77,889 | Q1 and Q2 corrected flux in electrons/s |
| [Parkfield, September 2004](../crates/makoto-learn/examples/extrema/data/seismology/cohort/README.md) | 17 stations | 393,800 | Three-component acceleration norm in cm/s² at 200 Hz |
| [EEG S002 through S021](../crates/makoto-learn/examples/extrema/data/neuroscience/cohort/README.md) | 20 participants | 192,000 | Signed C3 voltage in µV, first 60 seconds of eyes-open rest at 160 Hz |

Each CSV row is an entire star, station or participant. Within each domain
the zero-based row number modulo four assigns a test fold. Every ID appears
in one test fold and three training folds. Both quarters of a star stay
together. For each direction and fold, we fit once using only the other
three folds. Region selection uses leave-one-recording-out validation
inside that training set. The model stays fixed across budgets, test IDs
and seeds. The benchmark also searches the training recordings with the
same fixed model to measure in-sample performance.

The 12 nearby Parkfield UPSAR stations may share ground motion. Each
ordinary fold trains on nine of them. A separate fit trains on all five
regional NSMN stations and tests on all 12 UPSAR stations. Compare this
with the ordinary test results restricted to those same 12 stations.
This changes both training size and station mix. All stations recorded
the same earthquake, so the comparison cannot establish transfer to a
different event.

The regional model treats the first sample of each recording as index
zero. Station starts differ, and gaps in Kepler observations make an
offset in samples different from a fixed time interval. The stars are
early confirmed planet hosts. The EEG comparison covers one electrode
and one resting condition. Extremes can include instrumental or motion
artifacts. The search objective is the measured value itself.

## What counts as a read

Each search gets a length, a direction, a budget of 64, 256 or 512
distinct observations, and a seed from 0 through 100. The benchmark
checks every trial for duplicate reads and exact budget use. It compares
the best original measurement actually read with the exhaustive optimum.
Every seed starts a fresh search.

| Method | How the budget is spent |
|---|---|
| `uniform` | Draw distinct indices uniformly. |
| `stratified` | Draw once in each equal-length block, allowing for rounding. |
| `refined` | Spend 75% on uniform draws, then probe neighbors of the strongest measurements with unread neighbors. |
| `region` | Spend half the budget on the preferred quarter of position or phase bins learned from training rows and half on the rest. |
| `lag` | Use the same uniform start as refinement, then try offsets ranked by how strongly readings predicted the desired 1% tail on training rows. |
| `combined` | Spend 75% using the regional sampler, then apply the lag model. |
| `tiebreak` | Start like `lag` and use learned regions to break ties between offset proposals. |

The [benchmark adapter](../toolchain/learn/extrema/learned.mkt) joins the
[region](../toolchain/learn/extrema/region.mkt) and
[lag](../toolchain/learn/extrema/lag.mkt) models. It uses ranks because
the learners take sensor counts and the physical scales differ across
recordings. For each training row, let `r` be the
integer part of 200 times the fraction of values strictly better than
the current reading. The adapter passes `4 + r` for minima and `251 - r`
for maxima. The two best codes cover the desired 1% including cutoff ties.
These codes give both directions symmetric four-count lag bins and
stay inside the physical endpoints that would stop a count search early.

During search, each lag-based method builds its reference distribution
from its own paid first 75% of reads, even on training rows. It freezes
this distribution, replays the cached measurements into the model in
the same order and ranks subsequent reads against the frozen sample.
Replaying the cache never rereads a recording. Region-only sampling needs
just the index and length. Every comparison between readings uses their
dense ranks, computed once as each recording loads. These order and tie
exactly like the original values, so a search takes the same decisions.
Rank resolution can affect which probes the learners choose. All methods
score the full-precision best value including differences within a bin.

## Reproduce offline

From the repository root with a
[bootstrapped seed](../toolchain/README.md#start-without-rust) and Python 3, run

```sh
for file in crates/makoto-learn/examples/extrema/data/*/cohort/refresh.py
do
    python3 -B "$file" --check || exit 1
done
mkdir -p target/extrema
work=$(mktemp -d)
sh toolchain/learn/extrema/build.sh target/toolchain/makoto-seed "$work/transfer" transfer
"$work/transfer" crates/makoto-learn/examples/extrema/data > target/extrema/transfer.csv
sh toolchain/learn/extrema/studies-check.sh target/toolchain/makoto-seed
report=crates/makoto-learn/examples/extrema/transfer.py
python3 -B "$report" < target/extrema/transfer.csv > target/extrema/transfer-summary.csv
python3 -B "$report" --overview < target/extrema/transfer.csv > target/extrema/transfer-overview.csv
```

Add `kepler`, `eeg` or `parkfield` after the data folder to run one domain.
The [check](../toolchain/learn/extrema/studies-check.sh) compares both result
tables on this page and refuses damaged recordings. It covers the earthquake,
multiscale, cross-domain and stride studies too.

The detailed CSV has 9,618 rows, each aggregating 101 searches.
It includes the training IDs, chosen region feature, absolute gap in
native units, gap as a percentage of that recording's range, exact hit
rate and 1% tail hit rate. A constant row has zero gap. Ties at the exact
value or at the tail cutoff count as hits. The full-row scan supplies
scoring data only. Median time in nanoseconds covers the instrumented
search including cache replay and coding, excluding fitting, parsing,
ranking the recording and reference scans.

The [report script](../crates/makoto-learn/examples/extrema/transfer.py)
reconstructs the splits from the source IDs and rejects missing, duplicate
or mismatched results. `cv` denotes four-fold evaluation, `cv-upsar` its
UPSAR test subset and `array` the separate array holdout. Keep these
comparisons separate to avoid counting stations twice. It averages the
three in-sample fits per ID before averaging across IDs. The overview
also averages the six budget and direction combinations within each ID.
A negative `delta_vs_refined_pp` means a smaller gap than refinement.
Wins, ties and losses pair the same IDs, with a tie tolerance of 1e-8
percentage points. The seeds measure sampling variability within an ID.

## Sources and reuse

The recording links above give selection rules, checksums and refresh
commands. NASA's [Kepler mission via MAST](https://archive.stsci.edu/missions-and-data/kepler)
and the [USGS Parkfield archive](https://escweb.wr.usgs.gov/nsmp-data/data_sets/20040928_1715.html)
supply the flux and acceleration data. The EEG extract and results contain
information from G. Schalk's [EEG Motor Movement/Imagery Dataset v1.0.0](https://physionet.org/content/eegmmidb/1.0.0/)
(PhysioNet, 2009), available under the [ODC Attribution License v1.0](https://physionet.org/content/eegmmidb/view-license/1.0.0/).
Keep the source and license with these results.
