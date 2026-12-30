# Finding a maximum or minimum in a recording

Use [`extrema::series::Plan`](../crates/makoto-learn/src/extrema/series.rs)
for integers, floating-point measurements or custom scales. Select a
channel or compute a value from a structured record. The result keeps the
original row, its index and the value in the chosen units. The
[open data guide](learn-extrema-open.md) compares search strategies on
Kepler photometry, earthquake accelerograms and EEG recordings. The
[transfer benchmark](learn-extrema-transfer.md) trains regional and lag
models and compares them with adaptive refinement on unseen recordings.
For regularly sampled measurements with peaks at different times, the
[earthquake benchmark](learn-extrema-earthquakes.md) learns how far to
probe around promising observations. The [multiscale comparison on stars
and EEG](learn-extrema-multiscale.md) fits strides in retained rows for
irregular light curves and in milliseconds for regularly sampled EEG.
The [cross-domain comparison](learn-extrema-cross-domain.md) tests how
well those search schedules transfer to a field absent from training.
The [stride benchmark](learn-extrema-strides.md) compares learned
schedules with fixed starting strides from 16 to 2,048 samples.
The [pilot benchmark](learn-extrema-pilot.md) uses the initial uniform
readings to predict a starting stride for each search.
The [confidence and correlation benchmark](learn-extrema-confidence.md)
adds a check on the predicted gain and estimates local correlation length.
The [paired sampling experiment](learn-extrema-paired.md) spends part
of the same pilot budget on neighbors at several distances.
The [online refinement experiment](learn-extrema-online.md) estimates
correlation length again as more observations arrive and adjusts the
remaining strides.

## Maximizing a packed reading

If the 256 sensors encode one unsigned number, pass the 32 bytes to
`series::Plan` in **most significant byte first** order. One active high
bit can outweigh all 255 lower bits together. The comparison keeps all
256 bits, including the last bit when every earlier bit ties.

```rust
use makoto_learn::extrema::{Direction, series::{Goal, Plan}};

fn maximum(
    len: usize,
    budget: usize,
    mut read: impl FnMut(usize) -> Result<[u8; 32], String>,
) -> Result<(usize, [u8; 32]), String> {
    let plan = Plan::new(Direction::Max, budget, Goal::Best);
    let result = plan.search(len, |t| Ok(((), read(t)?)))?;
    Ok((result.best.index, result.best.value))
}
```

Each call reads one time. The default plan samples distinct times uniformly
and keeps the first measured winner. For an exact scan, use
`Strategy::Sequential` with `budget = len`. For little-endian input, reverse
the bytes before scoring. If sensors instead have calibrated weights, sum
the weights of active sensors in the callback and return that scalar as
the score. The count API below gives every sensor equal weight.

### Learning where to query a packed reading

Use [`series::packed::Model`](../crates/makoto-learn/src/extrema/series/packed.rs)
when you have at least two complete past recordings with a common time
origin. Keep the recording you plan to search out of training.

```rust
use makoto_learn::extrema::{Direction, series::packed::{Model, Reading, Strategy}};

fn learned_max(
    training: &[&[Reading]],
    len: usize,
    budget: usize,
    read: impl FnMut(usize) -> Result<Reading, String>,
) -> Result<(usize, Reading), String> {
    let model = Model::fit(Direction::Max, training)?;
    let result = model.search(Strategy::Weighted, len, budget, Some(42), read)?;
    Ok((result.best.index, result.best.value))
}
```

Each successful search makes exactly `min(len, budget)` distinct reads.
All strategies retain the first measured winner by comparing the full
32 bytes. Pass the reported seed again to replay the search. With
`Direction::Min` the model reverses the feature scale and returns the
lowest original reading. A partial search makes an empirical claim.

| Strategy | Initial measurements | Remaining measurements |
|---|---|---|
| `Region` | All queries split between learned regions and the rest | None |
| `Lag` | 75% uniform | Follow learned offsets |
| `Combined` | 75% regional | Follow learned offsets |
| `Tiebreak` | 75% uniform | Prefer a regional target on tied lag proposals |
| `Weighted` | 50% uniform | Increase positive lag scores by 25% for observations in learned sections |
| `HalfLag` | 50% uniform | Follow learned offsets with the original lag ranking |

The initial share rounds up after capping the budget at the recording
length. For example, at 1,024 calls `Weighted` first samples 512 distinct
times uniformly, then spends 512 calls following offsets. Every new
measurement can propose further offsets.

`Weighted` divides each recording into 16 equal fractions of its duration.
It learns which four sections have the most excess mass in the high tail
of the training features. Inspect this selection with
`model.sections().prefers(time, len)`. The bonus depends on the section
of the **observed source** of an offset. It applies even if the proposed
target crosses a section boundary. Zero and negative scores keep their
original priority. Compare against `HalfLag` with the same seed to isolate
the effect of the section weights. The three original regional strategies
still use the independently selected time coordinate in `model.region()`.

These strategies reuse the [lag and region models](#combining-regions-and-offsets)
from count search. A compact feature directs the probes. For maxima it
counts leading ones, then uses the four bits following the first zero to
distinguish values in that range. This gives finer bins near full scale.
Codes saturate at 255, so even an all-ones prefix cannot stop the search.
The feature can lose predictive information on other distributions.
Compare with uniform `series::Plan` on held-out recordings at the same
budget before relying on a learned preference.

### Learning the split and regional bonus by budget

Use [`Model::fit_for_budget`](../crates/makoto-learn/src/extrema/series/packed/tune.rs)
when the query cap is known. Each returned `TunedPlan` stores its own cap
and the refitted models. The example returns the measured winner along
with the planned uniform count and the bonus as a fraction.

```rust
use makoto_learn::extrema::{Direction, series::packed::{Model, Reading}};

fn tuned_max(
    training: &[&[Reading]],
    len: usize,
    budget: usize,
    read: impl FnMut(usize) -> Result<Reading, String>,
) -> Result<(usize, Reading, usize, f64), String> {
    let plan = Model::fit_for_budget(Direction::Max, training, budget)?;
    let pilot = plan.pilot_calls(len);
    let bonus = f64::from(plan.bonus_eighths()) / 8.0;
    let result = plan.search(len, Some(42), read)?;
    Ok((result.best.index, result.best.value, pilot, bonus))
}
```

For several budgets use `Model::fit_for_budgets(direction, training, &budgets)`.
This shares feature extraction and fitting across budgets and returns one
plan per entry, in order. Training requires at least two nonempty historical
recordings and a nonempty list of positive budgets. Keep the recording to
be searched out of the entire selection process.

The learner tries uniform shares of 37.5%, 43.75% and 50%, each with a
12.5%, 25% or 37.5% bonus on positive lag scores from preferred sections.
Each validation fold omits one training recording when fitting the lag
ranks and preferred sections. The omitted recording supplies the values
of the targets proposed by those ranks. As the budget grows, the score
concentrates more on proposals that reach the very best readings.

The score estimates how much extra weight those proposals reach compared
with the fixed 50% pilot and 25% bonus. It approximates competition between
proposals and can overstate the benefit of repeated targets. A change must
clear a margin of twice the budget divided by the length of the shortest
training recording on every validation fold. This accounts for limited
data on either side of the split. Otherwise the plan uses the fixed policy.
`plan.score()` reports the mean improvement in this training score, with
zero for the fixed policy. Evaluate actual winners on independent recordings
to measure changes in aggregate value. At query time the same callback,
distinct-read budget, 256-bit comparison and replay rules apply.

### Starting the lag search at recurring phases

Use [`TunedPlan::search_phased`](../crates/makoto-learn/src/extrema/series/packed/phase.rs)
for recordings with a shared sampling interval and time origin. It uses
the same fitted plan, query cap, lag ranks and regional bonus as
`TunedPlan::search`. It changes where the pilot looks. In the example
above, replace the pilot and search lines with the following.

```rust
let pilot = plan.phased_uniform_calls(len);
let result = plan.search_phased(len, Some(42), read)?;
```

A phase is a time index modulo 1,024. During fitting, each training
recording gives a phase its share of extreme readings minus its share of
all readings. For maxima the most significant byte of an extreme reading
is `0xff`. For minima it is `0x00`. Adding the scores gives each recording
the same weight. The plan retains the eight highest scoring phases, with
earlier phases winning ties. It falls back to the original pilot if a
training row has no extremes or consists entirely of extremes, or if
fewer than eight phases have positive scores.

For a pilot of size `p = plan.pilot_calls(len)`, the first `ceil(p / 2)`
calls follow the same uniform sequence as the original search. The rest
sample unused times in the preferred phases without replacement. A
random permutation of the whole recording supplies any missing starts
when those times run out. Only the uniform prefix contributes to
`result.uniform_calls`. The lag search can follow up on any paid reading.
A 1,024-call plan with a 384-call pilot, for example, spends 192 calls
uniformly, 192 on phase starts and 640 on follow-ups.

The phase period, tail cutoff and number of preferred phases are fixed
design choices. The preferred phases are learned from the supplied
recordings. A shifted origin or a change in sampling rate can erase the
advantage. Compare against `plan.search` on separate recordings before
relying on phase alignment.

### Learning the period, count and pilot split by budget

[`TunedPlan::search_learned_phases`](../crates/makoto-learn/src/extrema/series/packed/phase/learn.rs)
chooses how much of the pilot to spend on recurring phases. For a
given cap, the total pilot size, lag ranking and regional bonus stay
the same as in `search_phased`. Fit one plan per budget on complete
historical recordings, excluding the one to be searched.

```rust
use makoto_learn::extrema::{Direction, series::packed::{Model, Reading}};

fn learned_max(
    training: &[&[Reading]],
    len: usize,
    budget: usize,
    read: impl FnMut(usize) -> Result<Reading, String>,
) -> Result<(usize, Reading), String> {
    let plan = Model::fit_for_budget(Direction::Max, training, budget)?;
    let result = plan.search_learned_phases(len, Some(42), read)?;
    Ok((result.best.index, result.best.value))
}
```

`plan.phase_settings()` returns the period, preferred count and training
score. The globally uniform prefix has `plan.learned_uniform_calls(len)`
calls. Subtract it from `plan.pilot_calls(len)` to get the number of
phase starts. A zero period means the entire pilot is uniform.
The original `search` and `search_phased` methods remain available on
the same plan.

The grid includes periods of 128, 256, 512, 1,024, 2,048 and 4,096 steps,
preferred counts of 4, 8, 16 and 32, and phase shares from 1/16 to 14/16.
For each training recording in turn, learn positions from the other
recordings and measure how often those positions contain extreme readings
in the omitted recording. Each extreme gets weight `1 + exp(-B * d)`,
where `B` is the budget and `d` is the unsigned distance to the desired
endpoint divided by 2²⁵⁶. The first unit gives the learner more examples
when very few values are close enough to win.

The score rewards higher weighted density than uniform. It penalizes
changes to the reference period and count, and pulls the split toward
half when there are few examples. A uniform pilot wins if no score
is positive or a training row has no variation in the extreme-byte
indicator. Preferred positions are then refitted on all training
recordings. Search rounds the number of phase starts down and fills
any shortage from unused times. The score estimates the value of
starting positions and omits interactions with lag follow-ups. Measure
actual winners on separate recordings to assess transfer.

### Learning individual weights within the preferred phases

Use [`TunedPlan::search_weighted_phases`](../crates/makoto-learn/src/extrema/series/packed/phase/weights.rs)
to favor times in positions that repeatedly produce near-endpoint
readings in the training recordings. It keeps the period, preferred
positions, total pilot size, uniform prefix, lag ranking and source
bonus of `search_learned_phases`. Both methods run on the same fitted
plan. For example, replace the search call in the preceding function
with the following.

```rust
let result = plan.search_weighted_phases(len, Some(42), read)?;
```

`plan.phase_weights()` returns a slice of `(phase, weight)` pairs ordered
by phase. The weights are positive and sum to one when a phase pilot
is available. An empty slice indicates a wholly uniform pilot. For
several budgets use `Model::fit_for_budgets` and inspect each plan
separately.

The existing selection step identifies positions using eight favorable
leading bits. The new weights use readings whose first eleven bits are
all ones for maxima or all zeros for minima. Within each training
recording, count each such event with weight `1 + exp(-B * d)`, where
`B` is the query cap and `d` is the normalized gap from the endpoint.
For each position measure the event weight above its expected share
of the recording. Scale by the estimated noise, with a floor of one
average event. Subtract twice the across-recording standard deviation
from the mean scaled excess. Clamp to [−4, 4] and normalize the
exponentials across the preferred positions. If any training recording
has no such events, use the original equal-weight sampler.

For each phase draw the probability of selecting a position is
proportional to its weight times the number of remaining times in
that position. Draw uniformly within it without replacement. Thus a
phase that starts with twice the per-time weight of another can run
out sooner. When the preferred pool is exhausted, fill the pilot from
unused times. All calls share the original cap and the winner is still
decided by all 256 bits. Only the first global uniform draws count in
`result.uniform_calls`.

## Binary sensor counts

Use [`makoto_learn::extrema`](../crates/makoto-learn/src/extrema.rs) when
each query reads 256 binary sensors at one zero-based time. Supply the
recording length and a callback that returns the number of active sensors
as a `u16` in `0..=256`. The callback can capture a device handle.
Budgeted searches need repeatable random access. For a sequential source,
use [rolling windows or threshold events](#measuring-sustained-signals).

Try the [five synthetic recordings](#synthetic-recordings) from the repository
root with a [bootstrapped seed](../selfhost/README.md#start-without-rust).

```sh
work=$(mktemp -d)
sh selfhost/learn/extrema/build.sh target/selfhost/makoto-seed "$work/panel" panel
sh selfhost/learn/extrema/build.sh target/selfhost/makoto-seed "$work/transits" transits
"$work/panel"
"$work/transits"
```

These programs use a [Makoto search](../selfhost/learn/extrema/search.mkt)
over recordings in memory. The API below belongs to the Rust
library, which still needs a port.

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

### Choosing regions for a query budget

Use [`RegionModel::fit_for_budget`](../crates/makoto-learn/src/extrema/region/budget.rs)
when the objective is the best sensor count after a known number of calls.
The returned `RegionPlan` stores that budget. Refit for each new direction
or budget and reuse the fitted plan across searches.

```rust
use makoto_learn::extrema::{Direction, RegionModel, Report};

fn search_by_budget(
    past: &[&[u16]],
    direction: Direction,
    len: usize,
    budget: usize,
    read: impl FnMut(usize) -> Result<u16, String>,
) -> Result<Report, String> {
    let plan = RegionModel::fit_for_budget(direction, past, budget)?;
    plan.search(len, Some(42), read)
}
```

For each of the same six time coordinates, fit the preferred bins while
leaving one training recording out in turn. On the omitted recording,
calculate the expected best count when spending 3/8 or 1/2 of the budget
in those bins, rounded up. The calculation uses the probability of missing
each count threshold in both groups when drawing without replacement.
This takes additional passes over the training data. The new recording
only supplies its length and the requested measurements.

The learner chooses the feature and allocation with the largest minimum
improvement over uniform across the omitted recordings. If every choice
fails to improve at least one recording, `plan.model()` is `None` and
the search uses ordinary uniform sampling. Otherwise it refits the selected
feature on all training recordings. `plan.validation_gain()` measures
improvement in sensor counts, with positive values favorable for both
directions. A gain during validation can disappear on another recording.

To choose the coordinate yourself, call
`RegionModel::fit_feature(direction, past, RegionFeature::Phase(16))`.
This learns which remainders modulo 16 to prefer and spends half the calls
there. Use the usual `model.search(len, budget, seed, read)` interface.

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

The [transit example](../selfhost/learn/extrema/transits.mkt)
fits a low-count threshold on three light curves and searches a fourth.
It then scans that held-out curve separately to evaluate the rule, list dips
lasting at least five ticks and locate the darkest five-tick window. These
full scans cost additional reads.

## Synthetic recordings

The [generator](../selfhost/learn/extrema/recordings.mkt) uses
seeded integer arithmetic. Each series is an illustrative process in active
channels per tick. The tick duration is arbitrary. The
[search example](../selfhost/learn/extrema/panel.mkt) uses 4,096
ticks and recording seed 42. Its 1% rank plan uses 299 uniform draws and
leaves 213 reads for nearby observations. Export the same panel with

```sh
"$work/panel" --csv > recordings.csv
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
sh selfhost/learn/extrema/build.sh target/selfhost/makoto-seed "$work/policies" policies
sh selfhost/learn/extrema/build.sh target/selfhost/makoto-seed "$work/windows" windows
"$work/policies" > search.csv
"$work/windows" > windows.csv
sh selfhost/learn/extrema/check.sh target/selfhost/makoto-seed
```

The [search benchmark](../selfhost/learn/extrema/policies.mkt)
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

The [window benchmark](../selfhost/learn/extrema/windows.mkt)
checks every count and tie position against independent slice scans for
widths 16 and 256 on 65,536 ticks. It reports the median time per window
over five passes for each implementation. Times vary with hardware and load.
