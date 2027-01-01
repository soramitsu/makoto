# Does multiscale search transfer across scientific domains?

The [benchmark](../toolchain/learn/extrema/cross_domain.mkt)
learns a search schedule from two fields and applies it to a third
without fitting on any recording in that field. Each comparison uses
the same test recordings, read budgets, search directions and seeds.

**Training on the other two fields gave a lower mean error than adaptive
refinement on 57 of 64 held-out IDs.** With identical stride choices,
training on the target field did best on average in all three domains.
The cross-domain fits retained 86% of that error reduction on stars,
90% on EEG and 94% on earthquakes.

## Held-out results

Error is the distance from the best measurement read to the true extreme,
as a percentage of the recording's range. Lower is better. Each ID
contributes equally after averaging its six combinations of direction and
budget. The last column counts IDs where cross-domain training reduced
mean error relative to adaptive refinement.

| Test data | Adaptive refinement | Other two domains | Same domain | Wins over refinement |
|---|---:|---:|---:|---:|
| Kepler stars | 3.063% | 2.389% | 2.278% | 14/16 |
| EEG participants | 8.501% | 7.351% | 7.225% | 15/20 |
| Earthquakes | 11.411% | 4.961% | 4.535% | 28/28 |

The fraction of the improvement retained is
`(refinement error − cross-domain error) / (refinement error − same-domain error)`.
The cross-domain fit beat the same-domain fit on 6 stars, 8 participants
and 4 earthquakes. When representative training data are available, these
results favor fitting on the target field. With no examples from the
target field, the schedule learned elsewhere was useful in all three tests.

**Exact recovery** counts a trial as a hit if the algorithm measured the
true extreme, including a tie. Higher is better.

| Test data | Adaptive refinement | Other two domains | Same domain |
|---|---:|---:|---:|
| Kepler stars | 37.92% | 56.08% | 56.27% |
| EEG participants | 27.25% | 32.22% | 34.28% |
| Earthquakes | 23.73% | 45.93% | 46.64% |

### Where transfer helped and where it missed

Cross-domain training improved mean error over refinement in 16 of 18
domain, direction and budget combinations. The exceptions were minimum
flux and maximum EEG voltage at 512 reads. Both still had higher exact
hit rates. Finding the extreme more often can coexist with a larger
average error when the misses are more costly.

The rows below give mean errors in percent of range. The schedule shows
the number of uniform reads followed by the initial jump in recorded
samples. The remaining reads use successively finer jumps.

| Target | Reads | Refinement | Other two | Same field | Uniform reads | Initial jump |
|---|---:|---:|---:|---:|---:|---:|
| Flux minimum | 64 | 11.0667 | 7.9847 | 7.6240 | 32 | 64 |
| Flux minimum | 256 | 3.0168 | 2.7840 | 2.5135 | 128 | 64 |
| Flux minimum | 512 | 1.3930 | 1.5031 | 1.6803 | 256 | 64 |
| Flux maximum | 64 | 1.7356 | 1.4295 | 1.2874 | 16 | 64 |
| Flux maximum | 256 | 0.7468 | 0.4624 | 0.4102 | 128 | 64 |
| Flux maximum | 512 | 0.4212 | 0.1702 | 0.1507 | 256 | 64 |
| EEG minimum | 64 | 12.3551 | 10.2026 | 10.1291 | 16 | 64 |
| EEG minimum | 256 | 5.4158 | 4.3326 | 4.3790 | 64 | 64 |
| EEG minimum | 512 | 3.3029 | 2.7181 | 2.4522 | 64 | 64 |
| EEG maximum | 64 | 18.7281 | 16.5480 | 16.5969 | 32 | 64 |
| EEG maximum | 256 | 7.4092 | 6.4701 | 6.4499 | 64 | 64 |
| EEG maximum | 512 | 3.7949 | 3.8353 | 3.3454 | 64 | 64 |
| Acceleration minimum | 64 | 0.1795 | 0.1471 | 0.1505 | 16 | 64 |
| Acceleration minimum | 256 | 0.0668 | 0.0510 | 0.0517 | 64 | 64 |
| Acceleration minimum | 512 | 0.0399 | 0.0294 | 0.0304 | 128 | 64 |
| Acceleration maximum | 64 | 42.8135 | 24.4977 | 23.7777 | 16 | 64 |
| Acceleration maximum | 256 | 17.4605 | 4.0002 | 2.6481 | 128 | 32 |
| Acceleration maximum | 512 | 7.9053 | 1.0419 | 0.5502 | 256 | 32 |

Every cross-domain fit except the two larger budgets for acceleration
maxima selected the largest candidate jump, 64 samples. The experiment
supports the usefulness of coarse-to-fine search in these recordings.
The [stride benchmark](learn-extrema-strides.md) repeats the comparison
with jumps up to 2,048 samples and eight fixed schedules.

For earthquake peaks, the cross-domain model beat adaptive refinement
on all 28 events at each read budget. At 256 reads it reduced the mean
peak error from 19.15% to 4.46% in California and from 15.21% to 3.39%
in New Zealand. The same-domain row models reached 3.09% and 2.06%
respectively. Acceleration minima are close to zero and much easier to
approximate, so the pooled mean alone understates the peak errors.

## Experimental design

| Held-out domain | Cross-domain training IDs | Same-domain training IDs |
|---|---|---|
| 16 Kepler stars | 20 EEG participants and 16 US earthquakes | 12 other stars per fold |
| 20 EEG participants | 16 Kepler stars and 16 US earthquakes | 15 other participants per fold |
| 16 US and 12 NZ earthquakes | 16 Kepler stars and 20 EEG participants | 15 other US events for a US target, all 16 US events for a NZ target |

Both quarters of a star and all observations from a participant stay
together. The same-domain fits use the [four original folds](learn-extrema-multiscale.md#what-is-trained)
for stars and EEG. All stations from one earthquake form a single group.
The [USGS and GeoNet splits](learn-extrema-earthquakes.md#training-and-evaluation)
keep New Zealand entirely out of training, including when earthquakes
are a source domain. There are 113 recordings, comprising 16 Kepler
light curves, 20 C3 EEG traces and 77 acceleration norms. Training set
sizes differ because each rotation uses all eligible source groups.
This compares the available training sets, without controlling their sizes.

* **Adaptive refinement** (`refined`) spends 75% of its budget on uniform
  exploration without replacement. It uses the rest to visit unread
  neighbors of the strongest readings.
* **Other two domains** (`cross`) selects one schedule per target field,
  direction and budget. For each candidate, the
  [staged search](../toolchain/learn/extrema/staged.mkt) averages
  normalized losses within each source field. Each field gets
  half the total weight. Each event has one vote after averaging stations.
  The resulting schedule stays fixed across all recordings of the target
  field, including both earthquake networks.
* **Same domain** (`same`) uses the same search code, candidate schedules,
  training objective and seed sets as `cross`. Only the training groups
  change. All three fields use jumps in recorded samples. The Kepler
  series has gaps, so there is no common physical duration per sample.
* **Earlier same-domain settings** (`native`) repeat the previous
  benchmarks with jumps in milliseconds for regular EEG and seismic
  recordings and jumps in retained rows for Kepler. This additional
  control separates the choice of units from the training source.

The main comparison counts strides in rows. Its 35 schedules combine 1,
2, 4, 6 or 7 eighths of the budget for uniform exploration with an
initial stride of 1, 2, 4, 8, 16, 32 or 64 samples. It divides the
stride by four, rounding down to at least one, and reconsiders all
measured values at each finer scale. The search sees only the recording
length and requested values. The test recordings' exhaustive optima and
ranges are used solely for scoring.

The earlier settings gave mean errors of 2.278% for stars, 7.302% for
EEG and 5.043% for earthquakes. For USGS recordings at 200 Hz, the time
grid maps to exactly the same jumps as the row grid. On New Zealand
recordings at 50 Hz, the largest time-based jump is 16 samples. Keeping
the row-based jumps reduced the same-domain error there from 5.402%
to 4.215%. Comparing the cross-domain row model solely with the earlier
settings would conflate this difference with transfer.

## Reproduction and checks

From the repository root with a [bootstrapped seed](../toolchain/README.md#start-without-rust)
and Python 3, run

```sh
for folder in astronomy/cohort neuroscience/cohort seismology/events seismology/geonet
do
    python3 -B "crates/makoto-learn/examples/extrema/data/$folder/refresh.py" --check || exit 1
done
mkdir -p target/extrema
work=$(mktemp -d)
sh toolchain/learn/extrema/build.sh target/toolchain/makoto-seed "$work/cross_domain" cross_domain
"$work/cross_domain" crates/makoto-learn/examples/extrema/data > target/extrema/cross-domain.csv
sh toolchain/learn/extrema/studies-check.sh target/toolchain/makoto-seed
python3 -B crates/makoto-learn/examples/extrema/cross_domain.py < target/extrema/cross-domain.csv > target/extrema/cross-domain-summary.csv
```

Training uses seeds 1000–1023. All four methods use matched evaluation
seeds 0–100 on each test trace, totaling 273,912 searches. Repeated
seeds measure variation within a recording. They do not add independent
stars, participants or earthquakes. The benchmark checks every read
for uniqueness and verifies the budget. The raw CSV includes training
IDs, schedules, native gaps and exact and 1% tail hit rates. Timings cover
the search alone, over values ranked in advance.

The [report script](../crates/makoto-learn/examples/extrema/cross_domain.py)
independently reconstructs the expected training sets from the data
files and checks schedule consistency and complete coverage. In the
summary, `seismic` pools the 28 events also reported in `us` and `nz`.
Use either the pooled rows or the network breakdown. Negative differences
in percentage points favor the listed method. Wins count paired IDs
by mean gap, with ties within 1e-8 percentage points.

## Sources and attribution

* [Kepler cohort](../crates/makoto-learn/examples/extrema/data/astronomy/cohort/README.md)
  from [NASA's Kepler mission via MAST](https://archive.stsci.edu/missions-and-data/kepler).
* [EEG cohort](../crates/makoto-learn/examples/extrema/data/neuroscience/cohort/README.md)
  and results contain information from G. Schalk's
  [EEG Motor Movement/Imagery Dataset v1.0.0](https://physionet.org/content/eegmmidb/1.0.0/)
  (PhysioNet, 2009), available under [ODC-By 1.0](https://physionet.org/content/eegmmidb/view-license/1.0.0/).
* [California events](../crates/makoto-learn/examples/extrema/data/seismology/events/README.md)
  from the [USGS National Strong-Motion Project](https://escweb.wr.usgs.gov/nsmp-data/nsmn_eqdata.html).
* [New Zealand events](../crates/makoto-learn/examples/extrema/data/seismology/geonet/README.md)
  derived from GNS Science (2020), [GeoNet Strong Motion Data Products](https://doi.org/10.21420/X0MD-MV58).
  Data © Earth Sciences New Zealand, licensed under
  [CC BY 3.0 New Zealand](https://creativecommons.org/licenses/by/3.0/nz/).
  Declared filter padding was removed and the three accelerations
  converted to vector norms in cm/s².
