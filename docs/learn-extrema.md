# Finding a maximum or minimum in a recording

Use [`extrema::series::Plan`](../crates/makoto-learn/src/extrema/series.rs)
for integers, floating-point measurements or custom scales. Select a
channel or compute a value from a structured record. The result keeps the
original row, its index and the value in the chosen units. The
[open data guide](learn-extrema-open.md) compares search strategies on
Kepler photometry, earthquake accelerograms and EEG recordings.

## Binary sensor counts

Use [`makoto_learn::extrema`](../crates/makoto-learn/src/extrema.rs) when
each query reads 256 binary sensors at one zero-based time. Supply the
recording length and a callback that returns the number of active sensors
as a `u16` in `0..=256`. The callback can capture a device handle.
Budgeted searches need repeatable random access. For a sequential source,
use [rolling windows or threshold events](#measuring-sustained-signals).

Try the [five synthetic recordings](#synthetic-recordings) from the repository root.

```sh
cargo run --locked --offline -p makoto-learn --example extrema
cargo run --locked --offline -p makoto-learn --example extrema_transits
```

```rust
use makoto_learn::extrema::{Direction, Policy, Target};

fn main() -> Result<(), String> {
    let counts = [128, 150, 117, 138, 150];
    for direction in [Direction::Max, Direction::Min] {
        let policy = Policy::new(direction, counts.len(), Target::Best);
        let result = policy.search(counts.len(), |time| Ok(counts[time]))?;
        println!("{direction:?} {} at time {} in {} calls",
                 result.best.count, result.best.time, result.calls);
    }
    Ok(())
}
```

Each search measures distinct times. The first measured time wins a tie.
An empty recording, zero budget, invalid target, failed read or invalid
count returns an error. The report gives the measured winner, total and
uniform calls, stop reason, threshold status, claim and replay seed.
Set `policy.seed = result.seed` on a mutable policy to repeat the order on
the same recording. Leaving the seed unset draws a fresh one for each run.

## Choosing a stopping rule

| Target | When the policy stops |
|---|---|
| `Target::Best` | Spend the full budget for the best measured count. Set the budget to the recording length for an exact answer. |
| `Target::Threshold(t)` | Stop on the first count ≥ `t` for Max or ≤ `t` for Min. On a miss, `threshold_hit` is `Some(false)` and the best observation is still available. |
| `Target::Rank { fraction: 0.01, confidence: 0.95 }` | Sample up to 299 times for the top or bottom 1%, counting ties favorably. A smaller budget gives a lower confidence, reported in `Claim::Sampling`. |
| `Target::Bounded { max_change: 2, gap: 1 }` | With a guaranteed change of at most two counts per tick, stop once no unmeasured time can improve the answer by more than one count. |

All modes respect the cap and stop at exhaustion or the physical limit
(256 for Max, 0 for Min). Only `Claim::Deterministic { gap: 0 }` certifies
an exact extremum. A bounded search checks measured pairs for contradictions
and reports the remaining gap even when the budget runs out. Its certificate
depends on the supplied bound holding at **every** tick. An observed slope
alone cannot justify it.

The first three modes use a sparse Fisher–Yates shuffle with memory
proportional to the calls made. For a fixed recording and uniform
sampling without replacement, the chance of missing the desired
fraction `q` in `B` calls is at most `(1 - q)^B`. Use
`rank_budget(len, q, confidence)` to plan the cap. This probability
describes the sampling plan. Replaying the same pseudorandom seed repeats
the same trial. A high rank can still leave a large count gap.

## Refining a sample

If high counts cluster in time, a promising reading can lead to a higher
neighbor. The same strategy works for minima. For example, to spend 384
reads exploring and up to 128 following nearby peaks, use

```rust
use makoto_learn::extrema::{Direction, Policy, Report, Target};

fn find_peak(row: &[u16]) -> Result<Report, String> {
    let mut policy = Policy::new(Direction::Max, 512, Target::Best);
    policy.seed = Some(0);
    policy.search_refined(row.len(), 384, |t| Ok(row[t]))
}
```

The second argument caps the uniform part **within** the policy budget.
After sampling, the search picks the best reading with an unread neighbor,
breaking ties by observation order. It checks the left side first and
updates priorities after every read. The heap and visited set grow with
the calls made. An isolated spike can be missed when too few reads go
toward exploration.

With `Target::Rank`, the uniform part also stops at the planned rank budget.
Only `report.uniform_calls` contribute to the confidence. Keeping the best
reading across both phases preserves that lower bound. With
`Target::Threshold`, a hit stops either phase. A calibrated hit probability
for uniform sampling does **not** apply to the local probes. Use ordinary
`search` for `Target::Bounded`, which chooses its own intervals.

## Learning where to spend a fixed budget

Three optional models change which times get measured. Fit each direction
separately. Keep the new recording out of training and expose it only
through its length and the read callback. Each search stops at its cap,
exhaustion or a physical limit and returns the first measured winner. Pass
`report.seed` in place of `None` to replay.

```rust
use makoto_learn::extrema::{Direction, LagModel, Report};

fn search(
    past: &[&[u16]],
    direction: Direction,
    len: usize,
    read: impl FnMut(usize) -> Result<u16, String>,
) -> Result<Report, String> {
    let model = LagModel::fit(direction, past)?;
    model.search(len, 1024, None, read)
}
```

### Learning time offsets

Use [`LagModel`](../crates/makoto-learn/src/extrema/lag.rs) when a reading
might predict nearby extremes. The model bins observed counts in groups
of four. For each group it estimates the probability of a top 1% reading
for maxima or bottom 1% for minima at offsets of 1, 2, 4, …, 256 ticks in
both directions. It includes ties at each recording's cutoff. It shrinks
each rate toward that recording's baseline using 4,096 pseudo-observations
and ranks offsets by the smallest improvement across training recordings.

It spends three quarters of the budget rounded up on uniform exploration.
The remaining calls go to the highest-ranked proposals from all readings
so far. Every call counts toward the cap. Only the initial uniform draws
contribute to `uniform_calls`. The model makes an empirical claim until a
physical limit or exhaustion proves the answer.

### Learning positions or phases

Substitute [`RegionModel`](../crates/makoto-learn/src/extrema/region.rs) for
`LagModel` when recordings share a time origin and extreme counts might
recur at similar positions or phases.

Fit needs at least two complete, nonempty recordings. For maxima it learns
from each recording's top 1% including ties. Minima use the bottom 1%.
An event at the cutoff gets weight one, with one extra unit per count
beyond it. Each recording contributes equal total weight.

The learner compares 16 or 64 equal parts of the recording and periods
of 16, 64, 256 or 1,024 ticks. For each choice, it ranks bins by their
share of tail weight minus their share of time. It learns the preferred
quarter of bins on all but one training recording, measures the excess
weight there on the omitted recording and rotates. It selects the highest
mean validation gain and refits on all training recordings.

The search samples half its budget from those preferred bins and half from
the remaining bins, without replacement. Odd budgets favor the preferred
group. If either group runs out, its spare calls move to the other group.
These draws are uniform within groups,
so the whole-recording `uniform_calls` field is zero.

Selection can make `validation_gain()` look positive by chance. Compare
the mean best measured count with uniform sampling on separate recordings
at the same budget before adopting this policy. Ordinary `Policy::search`
remains uniform by default.

### Combining regions and offsets

[`CombinedModel`](../crates/makoto-learn/src/extrema/combined.rs) fits
both models on the same two or more complete recordings. Choose
`Direction::Max` or `Direction::Min` at fit time. Each search uses a
single budget for exploration and follow-up measurements.

```rust
use makoto_learn::extrema::{CombinedModel, Direction, Report};

fn search_combined(
    past: &[&[u16]],
    direction: Direction,
    len: usize,
    budget: usize,
    read: impl FnMut(usize) -> Result<u16, String>,
) -> Result<Report, String> {
    let model = CombinedModel::fit(direction, past)?;
    model.search(len, budget, Some(42), read)
}
```

* `search` spends the first three quarters (rounded up) using the regional
  sampler. With 1,024 calls that means 384 preferred times and 384 other
  times if both groups have room. The lag model uses the remaining 256
  calls to follow promising offsets. Here `uniform_calls` is zero.
* `search_tiebreak` uses uniform exploration for the first 768 calls in
  that example. When pending lag proposals have equal scores, it prefers
  those targeting a learned region, then earlier observations.
  Here `uniform_calls` is 768.

Both searches skip duplicate and out-of-range proposals without spending a
call. Follow-up measurements can propose further offsets. To compare the
individual policies on the same fitted data, use `model.region().search(...)`
or `model.lag().search(...)`. Each invocation has its own budget.

## Learning a count threshold

Build a separate 257-bin `Histogram` for each complete training recording.
Use `histogram(row.len(), |t| Ok(row[t]))?` to validate the counts and
accumulate the bins in one pass. Given a cap and a
desired probability, `calibrate` finds the highest Max threshold or lowest
Min threshold that meets the probability on **every** training recording.
With `K` qualifying times out of `N`, the hit probability for `B` distinct
draws is `1 - choose(N - K, B) / choose(N, B)`, with the cap clipped to `N`.

```rust
use makoto_learn::extrema::{calibrate, Direction, Histogram, Report};

fn search_new_recording(
    training: &[Histogram],
    len: usize,
    read: impl FnMut(usize) -> Result<u16, String>,
) -> Result<Report, String> {
    let rule = calibrate(Direction::Min, training, 1024, 0.95)?;
    rule.policy().search(len, read)
}
```

Keep complete recordings aside for validation. `rule.evaluate(&held_out)`
computes the hit probability and mean calls including capped misses on a
held-out histogram. A learned threshold carries an empirical claim on a
new recording. Training performance cannot guarantee a new hit rate.

## Measuring sustained signals

Both scans read every tick once in time order. Each emits results as soon
as they are complete. A read failure stops the scan and leaves previously
emitted results intact.

- `windows(len, width, read, emit)` gives the minimum and maximum of each
  complete window with their absolute times. Equal counts favor the
  earliest tick still in the window. Two queues give linear time and
  O(width) space. To find the darkest five consecutive ticks, minimize
  the **maximum** of each five-tick window.
- `excursions(len, direction, threshold, read, emit)` groups consecutive
  threshold hits into runs using constant working space. Each run has a
  half-open time range, its most extreme reading and the sum of distances
  from the threshold in count-ticks. Equal readings at the threshold count
  toward duration and contribute zero to this sum.

The [transit example](../crates/makoto-learn/examples/extrema_transits.rs)
fits a low-count threshold on three light curves and searches a fourth.
It then scans that held-out curve separately to evaluate the rule, list dips
lasting at least five ticks and locate the darkest five-tick window. These
full scans cost additional reads.

## Synthetic recordings

The [generator](../crates/makoto-learn/examples/extrema/recordings.rs) uses
seeded integer arithmetic. Each series is an illustrative process in active
channels per tick. The tick duration is arbitrary. The
[search example](../crates/makoto-learn/examples/extrema.rs) uses 4,096
ticks and recording seed 42. Its 1% rank plan uses 299 uniform draws and
leaves 213 reads for nearby observations. Export the same panel with

```sh
cargo run --quiet --locked --offline -p makoto-learn --example extrema -- --csv > recordings.csv
```

| CSV column | Process | What to look for |
|---|---|---|
| `tides` | Two triangular cycles with periods 192 and 274 | Broad extrema and a guaranteed change of at most two per tick |
| `gates` | One binary gate is resampled per tick under alternating drive | Plateaus and a guaranteed change of at most one per tick |
| `transit` | Nine dim ticks every 997 ticks with background noise | Rare minima and the duration of each dip |
| `bursts` | A decaying pulse and two weaker echoes per 512 ticks | Closely spaced competing maxima |
| `noise` | 256 fresh pseudorandom bits per tick | A control with no imposed temporal structure |

## Benchmarks

```sh
cargo bench --locked --offline -p makoto-learn --bench extrema_search > search.csv
cargo bench --locked --offline -p makoto-learn --bench extrema_windows > windows.csv
```

The [search benchmark](../crates/makoto-learn/benches/extrema_search.rs)
runs both directions at caps of 64 and 512 reads on 4,096 and 65,536 ticks.
Each comparison pairs the same 65 recordings (seeds 42 through 106) with
the same search seeds (0 through 64). Uniform and refined use `Target::Best`.
Refinement reserves the last quarter of the cap for neighbors. Bounded
search requests a zero gap only where the generator guarantees a change
limit. The benchmark checks every reported bound against an exhaustive scan.

The CSV reports mean calls, mean absolute count gap from the true optimum
and median nanoseconds per search. `exact_pct` counts matches with the true
optimum, `certified_exact_pct` counts reports with a deterministic zero gap,
and `rank_hit_pct` counts results in the desired 1% tail (ties count).
Timing includes in-memory reads and policy overhead. Generation and
exhaustive scoring happen outside the timer.

For 4,096 ticks and 512 reads, the measured results were

| Signal and direction | Uniform mean gap | Refined mean gap | Uniform exact | Refined exact |
|---|---:|---:|---:|---:|
| Tides, Max | 1.569 | 0.154 | 50.77% | 92.31% |
| Gates, Max | 0.815 | 0.000 | 43.08% | 100.00% |
| Transit, Min | 5.831 | 3.015 | 21.54% | 63.08% |
| Bursts, Max | 10.908 | 0.862 | 21.54% | 81.54% |
| Noise, Max | 4.031 | 4.369 | 21.54% | 16.92% |

Refinement helped on clustered signals and cost more CPU per search. On
the noise control the uniform search had the smaller mean gap. Where a
change limit was available, bounded search certified the exact maximum in
an average of 68.62 calls for tides and 93.28 for gates in this panel.
These measurements describe the synthetic trials only.

The [window benchmark](../crates/makoto-learn/benches/extrema_windows.rs)
checks every count and tie position against independent slice scans for
widths 16 and 256 on 65,536 ticks. It reports the median time per window
over five passes for each implementation. Times vary with hardware and load.
