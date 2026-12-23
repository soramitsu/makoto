# Do paired pilot readings improve extrema search?

**No paired strategy beat the best uniform fixed stride in any of the
three fields on average.** Pairs helped estimate short correlation
lengths on simulated signals. On held-out recordings, giving up uniform
anchors cost more than the stride predictor recovered. Keep the uniform
pilot for these read budgets.

The [online follow-up](learn-extrema-online.md) keeps every uniform
anchor and estimates correlation length during refinement.

## Mean error on held-out recordings

Error is the absolute gap between the best value found and the true
extreme, as a percentage of that recording's range. **Lower is better.**
We average the two directions and three budgets equally. Each star,
participant or earthquake gets one vote after averaging stations within
each earthquake. The last column weights the three fields equally.

| Pilot | Strategy | 16 stars | 20 EEG participants | 28 earthquakes | Field mean |
|---|---|---:|---:|---:|---:|
| Uniform | Adaptive refinement | 3.0633 | 8.5010 | 11.4109 | 7.6584 |
| Uniform | Fixed 256 | 2.1383 | **6.9141** | 3.0454 | 4.0326 |
| Uniform | Fixed 1,024 | **1.9951** | 7.0122 | 2.8649 | **3.9574** |
| Uniform | Learned static stride | 2.0959 | 7.0046 | **2.8070** | 3.9692 |
| Uniform | Length and confidence | 2.0950 | 7.0074 | 2.8143 | 3.9722 |
| Sparse pairs | Fixed 1,024 | 2.0450 | 7.1884 | 3.0307 | 4.0880 |
| Sparse pairs | Learned static stride | 2.3112 | 7.2662 | 2.9426 | 4.1733 |
| Sparse pairs | Length alone | 2.1928 | 7.2699 | 3.0740 | 4.1789 |
| Sparse pairs | Length and confidence | 2.3100 | 7.2721 | 2.9635 | 4.1819 |
| Full pairs | Fixed 1,024 | 2.1696 | 7.3879 | 3.1193 | 4.2256 |
| Full pairs | Learned static stride | 2.2049 | 7.4241 | 3.0640 | 4.2310 |
| Full pairs | Length alone | 2.3064 | 7.5274 | 3.1563 | 4.3300 |
| Full pairs | Length and confidence | 2.1874 | 7.4229 | 3.0713 | 4.2272 |

The learned rows above train on other recordings from the same field.
Training on the other two fields also fell short. With length and
confidence, sparse pairs scored 2.1818%, 7.1753% and 3.0307% on stars,
EEG and earthquakes respectively. Full pairs scored 2.3226%, 7.4147%
and 3.1160%.

### What did the pairs cost?

Holding the stride fixed isolates the sampling change. **At every one
of the eight strides in every field**, both paired designs had higher
mean error than the uniform pilot at that same stride. The effect was
visible before using any prediction. With fixed 1,024, replacing half
the anchors raised error by 0.1745 percentage points on stars, 0.3757
on EEG and 0.2544 on earthquakes.

The confidence check usually retained the static stride. The table
compares same-field fits to the uniform fixed references identified by
the [earlier sweep](learn-extrema-strides.md), 1,024 for stars and
earthquakes and 256 for EEG. Wins, ties and losses count held-out IDs.
The two error columns isolate the contribution of the length feature
with confidence gating enabled.

| Field | Pilot | Without length | With length | Switched with length | Wins / ties / losses vs. fixed |
|---|---|---:|---:|---:|---:|
| Stars | Sparse pairs | 2.3097 | 2.3100 | 0.52% | 8 / 0 / 8 |
| Stars | Full pairs | 2.1728 | 2.1874 | 2.37% | 4 / 0 / 12 |
| EEG | Sparse pairs | 7.2712 | 7.2721 | 0.51% | 1 / 0 / 19 |
| EEG | Full pairs | 7.4229 | 7.4229 | 0.32% | 2 / 0 / 18 |
| Earthquakes | Sparse pairs | 2.9647 | 2.9635 | 3.37% | 12 / 0 / 16 |
| Earthquakes | Full pairs | 3.0712 | 3.0713 | 2.42% | 10 / 0 / 18 |

### Does it depend on the budget?

Each row averages minima and maxima. The first comparison uses the same
preselected uniform fixed stride across budgets. The next column shows
the best of the eight uniform fixed strides for that particular budget,
chosen in hindsight. The last three columns use same-field training,
the same length estimator and the same confidence rule.

| Field | Reads | Preselected fixed | Best fixed at budget (stride) | Uniform | Sparse pairs | Full pairs |
|---|---:|---:|---:|---:|---:|---:|
| Stars | 64 | 4.0055 | 4.0055 (1,024) | 4.1692 | 4.2642 | 4.2342 |
| Stars | 256 | 1.3042 | 1.3042 (1,024) | 1.4070 | 1.4739 | 1.6039 |
| Stars | 512 | 0.6756 | 0.6756 (1,024) | 0.7089 | 1.1920 | 0.7240 |
| EEG | 64 | 12.9871 | 12.9871 (256) | 13.2180 | 13.6799 | 13.7587 |
| EEG | 256 | 5.0014 | 5.0014 (256) | 5.0382 | 5.3000 | 5.5107 |
| EEG | 512 | 2.7536 | 2.7536 (256) | 2.7660 | 2.8366 | 2.9992 |
| Earthquakes | 64 | 7.3111 | 7.3111 (1,024) | 7.3299 | 7.7745 | 8.0294 |
| Earthquakes | 256 | 1.0132 | 0.8587 (256) | 0.8583 | 0.8890 | 0.9569 |
| Earthquakes | 512 | 0.2704 | 0.2109 (128) | 0.2546 | 0.2269 | 0.2274 |

Both paired fits beat the preselected earthquake stride at 256 and 512
reads. A smaller uniform fixed stride did better at each budget. At 512
reads, the sparse static fit already scored 0.2269%. The advantage over
fixed 1,024 came from the trained schedule. On the 12 external New
Zealand events across budgets, sparse pairs scored 3.4358% and full
pairs 3.4786%, compared with 3.5424% for uniform fixed 1,024 and 3.1945%
for uniform fixed 512.

A single star explains most of the sparse pilot's 512-read regression.
For the minimum of KIC 12644769, its trained stride was 32 on all 101
test draws, with 33.91% error. The uniform model kept stride 64 and
scored 18.43%. This one difference contributed about 0.48 percentage
points to the 16-star mean across both directions.

## How the pilot spends its reads

Every multiscale search spends a quarter of its budget on the pilot.
The entries below give the number of uniform anchors plus the number
of partners. All these readings compete for the best value and seed the
same coarse-to-fine refinement. No position is read twice.

| Total reads | Uniform | Sparse pairs | Full pairs | Refinement reads |
|---:|---:|---:|---:|---:|
| 64 | 16 + 0 | 12 + 4 | 8 + 8 | 48 |
| 256 | 64 + 0 | 48 + 16 | 32 + 32 | 192 |
| 512 | 128 + 0 | 96 + 32 | 64 + 64 | 384 |

The [sampler](../crates/makoto-learn/src/extrema/series/multiscale/pilot/sampling.rs)
takes anchors without replacement from the same seeded permutation as
the uniform control. It assigns partners to successive anchors at lags
of **1, 8, 64, 512, 2, 16, 128, 1,024, 4, 32, 256 and 2,048** retained
rows, repeating as needed. This interleaves short and long distances
even when only four partners fit. The preferred side alternates with
anchor and seed. At an edge or collision it tries the other side and
then other anchors before halving the distance. Locations depend only on
length, seed and budget. Only the anchors count toward `uniform_calls`.

### Estimating the length

Take the half of the pilot nearest in row index to the best pilot
reading, with a minimum of eight observations. Fit a stationary Gaussian
model to that window. For each candidate correlation length `L` from 1
to 2,048 in powers of two, consecutive observations separated by `h`
rows have correlation `exp(−h/L)`. The fit uses the actual spacing
between sorted observations, including intervening points from other
pairs. It estimates the common mean and variance for each candidate
and takes the length with the highest likelihood. A flat window or a
pilot with fewer than eight observations supplies no length. Distances
measure retained rows, which need not represent equal time intervals
in Kepler data.

All three designs use this estimator. The [earlier uniform
experiment](learn-extrema-confidence.md#estimating-correlation-length)
used a binned semivariogram. The uniform control here separates the
effect of the estimator from the effect of buying nearby readings.

### Local estimates on held-out recordings

With 64 total reads, pairing shifted the median estimate toward shorter
distances in every field. At 512 reads the three designs agreed on the
median for stars. These are estimates near a selected extreme. The
recordings provide no ground truth for local correlation length.

| Field | Total reads | Uniform median (rows) | Sparse pairs | Full pairs |
|---|---:|---:|---:|---:|
| Stars | 64 | 512 | 256 | 256 |
| Stars | 256 | 256 | 256 | 256 |
| Stars | 512 | 128 | 128 | 128 |
| EEG | 64 | 32 | 16 | 16 |
| EEG | 256 | 16 | 16 | 8 |
| EEG | 512 | 16 | 8 | 8 |
| Earthquakes | 64 | 256 | 128 | 64 |
| Earthquakes | 256 | 128 | 64 | 32 |
| Earthquakes | 512 | 64 | 64 | 32 |

For each ID and budget, pool the `lengths` from the `same_length`
decision rows across seeds, directions and stations. Normalize each
ID's histogram to sum to one, average these histograms within the field
and take the first length reaching 50% cumulative weight. All pilots
returned a length. The estimate precedes stride selection and is the
same for both training splits.

### Check with known correlation lengths

The [synthetic example](../crates/makoto-learn/examples/extrema_pilot_lengths.rs)
uses 256 simulated Gaussian AR(1) traces of 8,192 rows per true length.
Each design sees the same simulated signals and search seeds. Entries
are the percentage of estimates within a factor of two of the true
length, in the order **uniform / sparse pairs / full pairs**. Higher
is better. All 256 trials returned estimates in every cell.

| True length in rows | 16 pilot reads | 64 pilot reads | 128 pilot reads |
|---:|---:|---:|---:|
| 4 | 6.25 / 25.78 / 41.41 | 47.27 / 67.97 / 75.39 | 78.52 / 87.50 / 94.53 |
| 32 | 36.72 / 55.47 / 62.89 | 92.97 / 94.14 / 95.31 | 99.22 / 99.61 / 99.22 |
| 256 | 65.62 / 68.75 / 73.44 | 96.88 / 97.27 / 96.48 | 98.83 / 98.83 / 99.22 |
| 1,024 | 62.50 / 57.81 / 50.39 | 80.86 / 81.64 / 77.73 | 84.77 / 84.38 / 83.59 |

Pairs helped most at short lengths. With 16 pilot reads, the fraction
within a factor of two rose by 35.16 percentage points for four-row
signals and fell by 12.11 points for 1,024-row signals with full pairing.
This check uses the covariance model assumed by the estimator. Real
light curves, EEG traces and earthquake records need not follow it.

## Training and evaluation

The [benchmark](../crates/makoto-learn/benches/extrema_pilot.rs)
reuses the [held-out groups](learn-extrema-cross-domain.md#experimental-design)
and [source extracts and credits](learn-extrema-cross-domain.md#sources-and-attribution).
Kepler stars and PhysioNet EEG participants use four folds each. For
USGS data we hold out one whole earthquake at a time. All 16 US events
train the same-field models tested on 12 external GeoNet earthquakes.
No New Zealand event enters a fit. Cross-field models give each of the
other two fields half the training weight.

We refit each pilot design for every direction, budget and training
split. On training seeds 1000–1511 we measure all eight starting strides
from 16 to 2,048 rows on the same prefix. The static fit picks the stride
with the lowest mean training error. The [pilot model](learn-extrema-pilot.md)
predicts errors from ten pilot features, optionally adding the log of
one plus the length estimate. The [confidence check](learn-extrema-confidence.md#how-a-switch-is-made)
accepts a change from static only if the predicted improvement exceeds
twice its estimated standard error from leaving out training groups.

Each design evaluates 19 methods on 113 recordings for minima and
maxima at three budgets and 101 matched test seeds (0–100). This gives
3,903,246 test searches across all designs, including repeated adaptive
controls. The benchmark checks the read count and uniqueness on every
search. The same recordings have informed earlier experiments. This is
an exploratory comparison, and repeated seeds do not increase the number
of independent subjects or events.

## Reproduce the comparison

Run from the repository root with the checked-in extracts.

```sh
set -e
mkdir -p target/extrema
cargo test --locked --offline -p makoto-learn --lib extrema::series::multiscale::pilot
for design in uniform sparse paired
do
    case "$design" in
        uniform) flag=--uniform-lags ;;
        sparse) flag=--sparse-pairs ;;
        paired) flag=--paired ;;
    esac
    MAKOTO_PILOT_DECISIONS="$PWD/target/extrema/$design-decisions.csv" \
        cargo bench --locked --offline -p makoto-learn --bench extrema_pilot -- "$flag" \
        > "target/extrema/$design.csv"
    cargo run --release --locked --offline -p makoto-learn --example extrema_pilot_lengths -- "$flag" \
        > "target/extrema/$design-lengths.csv"
done
python3 -B crates/makoto-learn/examples/extrema/paired.py target/extrema \
    > target/extrema/paired-summary.csv
```

The [report](../crates/makoto-learn/examples/extrema/paired.py) checks
training IDs, budgets, refinement controls, stride histograms and the
decision logs. The `same` and `cross` methods are static fits. Suffixes
`_pilot`, `_confident`, `_length` and `_length_confident` identify the
basic pilot, confidence check alone, correlation feature alone and both.
The `seismic` rows pool `us` and `nz`. Negative differences favor the
listed method. The two uniform fixed references use the original uniform
pilot. The static and confidence references use the listed pilot design.
