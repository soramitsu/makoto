# Searching for extrema on unseen earthquakes

The [earthquake benchmark](../selfhost/learn/extrema/earthquakes.mkt)
tests whether a learned search can find an extreme in a new earthquake
without knowing when the strongest shaking starts. It optimizes the
three-component acceleration norm in cm/s². The
[earlier station comparison](learn-extrema-transfer.md) held out sensors
within one event. Here every station from a test earthquake stays out of
training. Parkfield is excluded.
See the [star and EEG comparison](learn-extrema-multiscale.md) for
separate fits of the same strategy on other types of recordings.
The [cross-domain comparison](learn-extrema-cross-domain.md) includes
earthquake searches trained exclusively on stars and EEG.

**Learned multiscale search reduced the mean peak gap relative to adaptive
refinement on all 28 earthquakes at each read budget.** With 256 reads on
New Zealand data, a model trained only in California found the exact peak
in 82.92% of trials. Adaptive refinement reached 32.87%. At 64 reads even
the learned search missed the exact peak most of the time.

## Maximum acceleration

The gap is the absolute difference between the best measured value and
the exhaustive maximum, divided by that recording's range and expressed
as a percentage. Smaller gaps and higher exact hit rates are better. Each
earthquake has equal weight after averaging seeds and then stations.

| Held-out events | Reads | Refinement gap | Multiscale gap | Refinement exact | Multiscale exact |
|---|---:|---:|---:|---:|---:|
| California | 64 | 45.36% | 24.75% | 7.63% | 40.70% |
| California | 256 | 19.15% | 3.09% | 39.58% | 87.36% |
| California | 512 | 8.77% | 0.65% | 64.79% | 96.73% |
| New Zealand | 64 | 39.42% | 28.35% | 7.07% | 22.08% |
| New Zealand | 256 | 15.21% | 3.13% | 32.87% | 82.92% |
| New Zealand | 512 | 6.76% | 0.59% | 56.85% | 94.69% |

### Which part helped?

These are mean peak gaps in percent of range, weighting the three
budgets equally within each event. The first seven strategies use the
[same implementations and rank adapter](learn-extrema-transfer.md#what-counts-as-a-read)
as the previous comparison.

| Method | California | New Zealand |
|---|---:|---:|
| Uniform | 36.18 | 36.20 |
| Stratified | 33.85 | 35.03 |
| Adaptive refinement, 75% uniform | 24.43 | 20.46 |
| Lag | 23.80 | 17.90 |
| Region | 28.67 | 32.11 |
| Combined regional pilot and lag | 17.09 | 15.32 |
| Regional tie-break | 23.74 | 17.85 |
| Tuned refinement, learned uniform share | 24.35 | 21.11 |
| Fixed multiscale, 25% uniform and 80 ms | 16.55 | 16.61 |
| Learned multiscale | **9.50** | **10.69** |

Tuning just the uniform share made little difference in California and
increased error in New Zealand. Allowing coarse jumps helped even with
the fixed schedule. Learning both settings gave the smallest mean peak
gap. The tuned and learned policies use the same training objective,
events and random permutations. The older count models train on the
individual station rows, so an event with more stations supplies more
training examples to those models.

### Minimum acceleration

The minimum of a nonnegative norm is often near zero. Very small
absolute errors can coexist with frequent misses of the precise minimum.
Here are the averages across all budgets, scored separately from peaks.

| Test set | Refinement gap | Fixed gap | Learned gap | Refinement exact | Learned exact | Events with lower learned gap than refinement |
|---|---:|---:|---:|---:|---:|---:|
| California | 0.0640% | 0.0604% | 0.0515% | 13.03% | 23.72% | 14/16 |
| New Zealand | 0.1372% | 0.1095% | 0.1118% | 11.31% | 17.13% | 12/12 |

The fixed schedule had a slightly smaller mean gap for New Zealand
minima. The learned policy optimizes normalized gap. Exact recovery is
a separate diagnostic.

## Training and evaluation

* **California.** The [USGS extract](../crates/makoto-learn/examples/extrema/data/seismology/events/README.md)
  has 487,688 observations from 41 recordings of 16 earthquakes at 200 Hz.
  Each fit uses 15 earthquakes and scores all stations from the omitted
  earthquake. Six station IDs recur across different events.
* **New Zealand.** The [GeoNet extract](../crates/makoto-learn/examples/extrema/data/seismology/geonet/README.md)
  has 223,377 observations from 36 recordings of 12 earthquakes at 50 Hz.
  For each budget and direction, a single fit on all 16 California events
  searches every New Zealand record. No New Zealand measurements, labels
  or scores enter model selection.

The two archives differ in sensor locations, sampling rates and
processing. Both use metadata-based subsets. These results describe
the selected events. Nearby sites and earthquakes may be correlated.
The 101 seeds measure search variability within a recording. They do
not increase the number of independent earthquakes. The benchmark
assumes random access to a completed recording and does not evaluate
real-time alerting.

### Fitting the schedule

The [staged search](../selfhost/learn/extrema/staged.mkt) scores 35
schedules per budget and direction. Each schedule uses a uniform sample
without replacement for 1, 2, 4, 6 or 7 eighths of the budget, rounded
up. The remaining probes start at a stride of one sample or a time
interval of 10, 20, 40, 80, 160 or 320 ms. A training group contains all
the stations of one event. For each schedule it averages normalized gaps
over seeds 1000–1023 and then stations. A constant trace has zero gap.
The fit chooses the lowest mean loss across the supplied groups. Ties
favor adjacent refinement first, then shorter intervals.

Training losses are computed independently for each USGS event and
cached. Each fold selects only its training groups, using the same
event IDs for the original region and lag fits. The tuned control
restricts selection to one-sample strides. No search uses the test
record's minimum, maximum, histogram or amplitude scale in advance.

The full California fit selected 320 ms and a half-budget uniform
sample at 64 reads, then 320 ms and a quarter-budget sample at 256 and
512 reads, for both directions. This is the largest interval in the
candidate set. The experiment does not establish an optimal interval
beyond that grid.

At search time, 320 ms gives a first stride of 64 samples at 200 Hz
and 16 samples at 50 Hz. At each stride the search tries both sides of
the strongest observed reading with an unmeasured neighbor at that
distance. New readings can immediately propose neighbors. It divides
the remaining probes among successively finer strides, dividing the
stride by four and rounding down to at least one sample. Each new
stage reconsiders all observations. If a coarse stride runs out of
candidates early, the unused budget carries forward. Every search
returns the best original measurement. Only exhaustion certifies it.

For example, on the New Zealand records the 256-read model takes 64
uniform readings followed by 64 probes each at strides 16, 4 and 1.
The Rust library offers the same model through the API below until its
port. Supply a training group per event and a read callback for the unseen
record.

```rust
use makoto_learn::extrema::{
    Direction, series::multiscale::{Model, TrainingGroup},
};

fn peak(
    past: &[Vec<(u32, &[f64])>],
    hz: u32,
    new: &[f64],
) -> Result<(usize, f64), String> {
    let seeds: Vec<_> = (1000..1024).collect();
    let groups = past.iter()
        .map(|event| TrainingGroup::measure(Direction::Max, 256, event, &seeds))
        .collect::<Result<Vec<_>, _>>()?;
    let model = Model::fit(&groups.iter().collect::<Vec<_>>())?;
    let report = model.search(new.len(), hz, Some(42), |i| Ok(((), new[i])))?;
    Ok((report.best.index, report.best.value))
}
```

## Reproduce offline

Run from the repository root with a [bootstrapped seed](../selfhost/README.md#start-without-rust)
and Python 3. The source guides give the archive details and commands to
rebuild the extracts online.

```sh
for folder in events geonet
do
    python3 -B "crates/makoto-learn/examples/extrema/data/seismology/$folder/refresh.py" --check || exit 1
done
mkdir -p target/extrema
work=$(mktemp -d)
sh selfhost/learn/extrema/build.sh target/selfhost/makoto-seed "$work/earthquakes" earthquakes
"$work/earthquakes" crates/makoto-learn/examples/extrema/data > target/extrema/earthquakes.csv
sh selfhost/learn/extrema/studies-check.sh target/selfhost/makoto-seed
report=crates/makoto-learn/examples/extrema/earthquakes.py
python3 -B "$report" < target/extrema/earthquakes.csv > target/extrema/earthquake-summary.csv
python3 -B "$report" --events < target/extrema/earthquakes.csv > target/extrema/earthquake-events.csv
```

The 4,620 station rows summarize 466,620 test searches. Each method uses
seeds 0–100. The [scorer](../selfhost/learn/extrema/score.mkt)
checks every trial for duplicate reads and exact budget use. It compares
the best paid measurement with a separate exhaustive reference. Both
exact and 1% tail hits include cutoff ties. The station log gives native
gaps, normalized gaps, hit rates, training IDs and schedules. For example,
`2/8-320ms` means a quarter-budget uniform sample and an initial 320 ms
stride. Median nanoseconds include any adapter work and exclude ranking the
recording. Add `max` or `min` after the data folder to run one direction.
The comparison concerns how many measurements the searches use.

The [report script](../crates/makoto-learn/examples/extrema/earthquakes.py)
checks split membership against both source files and verifies that each
fit uses one schedule across its test stations. Negative differences
in percentage points favor the method over refinement. Wins compare
mean gaps per event, with a tie tolerance of 1e-8 percentage points.
The `all` rows average the three budgets within each event before pairing.

## Credits

California recordings are from the [USGS National Strong-Motion Project](https://escweb.wr.usgs.gov/nsmp-data/nsmn_eqdata.html).
New Zealand recordings are derived from GNS Science (2020),
[GeoNet Aotearoa New Zealand Strong Motion Data Products](https://doi.org/10.21420/X0MD-MV58).
Data © Earth Sciences New Zealand, licensed under
[CC BY 3.0 New Zealand](https://creativecommons.org/licenses/by/3.0/nz/).
The GeoNet extract removes declared filter padding and converts the
component accelerations to vector norms in cm/s².
