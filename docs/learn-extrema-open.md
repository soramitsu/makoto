# Searching scientific recordings in their original units

The [series API](../crates/makoto-learn/src/extrema/series.rs) accepts
arbitrary records and a scalar measurement to optimize. The Makoto
[example](../selfhost/learn/extrema/open.mkt) and
[benchmark](../selfhost/learn/extrema/open_policies.mkt) use three small,
pinned extracts. Both run offline from the repository root with a
[bootstrapped seed](../selfhost/README.md#start-without-rust). They rank the
measurements first and search the ranks. This preserves every comparison
and tie of the original values. Gaps and cutoffs are reported in the
original units.
For a comparison across 16 additional stars, 17 earthquake stations and
20 EEG participants, see the [transfer benchmark](learn-extrema-transfer.md).

```sh
work=$(mktemp -d)
data=crates/makoto-learn/examples/extrema/data
sh selfhost/learn/extrema/build.sh target/selfhost/makoto-seed "$work/open" open
sh selfhost/learn/extrema/build.sh target/selfhost/makoto-seed "$work/open_policies" open_policies
"$work/open" "$data"
"$work/open_policies" "$data" > open.csv
sh selfhost/learn/extrema/check.sh target/selfhost/makoto-seed
for file in crates/makoto-learn/examples/extrema/data/*/refresh.py
do
    python3 -B "$file" --check || exit 1
done
```

The loop checks each CSV against its SHA-256 digest. Run an
individual script without `--check` to download its original source files
and reproduce the extract. The scripts use the Python standard library,
check the source digests and verify the output before replacing a CSV.

## Inputs and credits

| Recording | Rows | Measurements |
|---|---:|---|
| [Kepler TrES-2, Q1 and Q2](../crates/makoto-learn/examples/extrema/data/astronomy/README.md) | 4,925 | Pipeline-corrected flux in electrons/s with original BKJD timestamps |
| [Parkfield earthquake, station 1748](../crates/makoto-learn/examples/extrema/data/seismology/README.md) | 8,200 | North, east and up acceleration in cm/s² at 200 Hz, plus their Euclidean norm |
| [Eyes-open EEG, S001R01](../crates/makoto-learn/examples/extrema/data/neuroscience/README.md) | 9,600 | Signed C3, Cz and C4 in µV at 160 Hz, plus the largest minus smallest of the three at each sample |

The light curve comes from [NASA's Kepler mission via MAST](https://archive.stsci.edu/missions-and-data/kepler)
under the [MAST data policy](https://archive.stsci.edu/publishing/data-use).
It retains finite, unflagged rows, the 4.8-day gap between quarters and a
baseline shift. The acceleration comes from the [U.S. Geological Survey
Parkfield archive](https://escweb.wr.usgs.gov/nsmp-data/data_sets/20040928_1715.html).
The EEG data and results contain information from G. Schalk's
[EEG Motor Movement/Imagery Dataset v1.0.0](https://physionet.org/content/eegmmidb/1.0.0/),
PhysioNet, 2009, available under the
[ODC Attribution License v1.0](https://physionet.org/content/eegmmidb/view-license/1.0.0/).
Keep the source and license with the results. Each recording link above
gives the extraction rules, original files, units and further credits.

## Choosing a projection

```rust
use makoto_learn::extrema::{Direction, series::{Goal, Plan, Strategy}};

fn main() -> Result<(), String> {
    // Irregular timestamps and three signed channels.
    let rows = [(3, [-4i16, 12, 8]), (7, [269, 21, 22]), (19, [8, -2, 0])];
    let mut plan = Plan::new(Direction::Max, rows.len(), Goal::Best);
    plan.strategy = Strategy::Sequential;
    let report = plan.search_by(&rows, |(_, channels)| channels[0])?;
    assert_eq!(report.best.index, 1);
    assert_eq!(report.best.record.0, 7);
    assert_eq!(report.best.value, 269);
    Ok(())
}
```

`search_by` borrows the winning record. To query a file or device, use
`plan.search(len, |index| Ok((record, value)))`. The record can also be
a timestamp, an owned identifier or `()`. A read error aborts immediately.
Scores may be primitive integers, finite `f32` or `f64`, or
[big-endian byte arrays](learn-extrema.md#maximizing-a-packed-reading).
Implement `series::Value` to supply an ordered key for another scale.
Search compares native keys and keeps the first observation on ties.
NaN and infinities fail on read or before sampling if used as thresholds.
Filter missing rows explicitly before choosing a budget. Neighbors and
blocks refer to row order, so two adjacent Kepler observations can be
separated by hours or days.

The [binary sensor API](learn-extrema.md) still validates counts in
`0..=256`. Its uniform and refined searches share the series engine.
Only that specialized path uses physical endpoint stops, count histograms,
bounded certificates and count-based event scans. These three examples
provide no guaranteed per-tick change limit. The separate transfer benchmark
uses relative ranks to apply the count learners across recordings.

## Comparing search strategies

The benchmark evaluates all nine measurements in both directions. The
three randomized fixed-budget methods use the same 101 seeds, 0 through
100, on each fixed series. The three caps are 64, 256 and 512 row reads.
One read returns all channels for one row.

| CSV method | Probe order and stopping rule |
|---|---|
| `uniform` | Draw distinct rows uniformly without replacement. |
| `stratified` | Split the recording into as many contiguous blocks as reads. Draw one row uniformly in each block. |
| `refined` | Start with the first 75% of the matching uniform probes. Use the remainder for neighbors of the strongest observations. |
| `prefix` | Read the first rows in order up to the cap. |
| `scan` | Read every row in order and check the result against independently sorted measurements. |
| `rank` | With a cap of 512, take 299 uniform draws for the most extreme 1% at 95% confidence. |

The two deterministic methods run once. The CSV reports the true
optimum, actual reads, mean and 90th percentile absolute gap in native
units, mean gap as a percentage of the observed range, exact hit rate
and 1% tail hit rate. Both rates count ties favorably. Timing covers the
in-memory search over ranks, excluding parsing, projection, ranking and
reference scoring.
`median_ns` is a single timing for a deterministic method. The seed trials
measure sampling variability on these particular recordings, with no
estimate of variation across stars, stations or participants.

### Results at 512 reads

Each cell gives the fraction of trials that recovered the exact value,
expressed as a percentage. A sampled match is established retrospectively
by the exhaustive comparison. Only the scan certifies it here.

| Measurement | Uniform | Stratified | Refined |
|---|---:|---:|---:|
| Minimum Kepler flux | 14.85% | 16.83% | 58.42% |
| Maximum Parkfield acceleration norm | 4.95% | 6.93% | 51.49% |
| Maximum EEG C3 voltage | 6.93% | 4.95% | 95.05% |

Across the 54 combinations of measurement, direction and cap, refinement
had the lowest mean absolute gap of the three randomized fixed-budget
methods in 51 cases. Stratification won the other three. Its probes also
cost less CPU in most cases. Sampling saves reads, but a linear scan of
these small in-memory arrays can be faster than managing the refinement
heap. The measured extremes include any remaining noise and artifacts.

## Applying a learned threshold to later observations

The example separately fits `series::fit_threshold` on the first fifth of
each recording. It finds the strictest observed cutoff giving at least
95% probability of a hit in 256 uniform reads without replacement on
that training segment. It selects an order statistic in the original units
and uses the same finite-population hit calculation as count calibration.

The example freezes the cutoff and measures hit rates and mean reads,
including misses, on the remaining four fifths for seeds 0 through 100.
That 95% training target need not hold on later samples or under adaptive
and stratified probing. The threshold test measures time to an acceptable
reading, a separate objective from recovering the true optimum.

For example, the Kepler training cutoff was 398,346.90625 electrons/s.
Uniform sampling hit it in 33 of 101 held-out trials, stratification in
30 and refinement in 90. On the Parkfield and EEG examples all three
strategies hit their respective cutoffs in all 101 trials. Those cutoffs
were much less selective on the later segments.
