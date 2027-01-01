# Finding a maximum or minimum in a recording

These Makoto modules search a recording for its highest or lowest reading
under a budget of reads. They cover [counts of active
sensors](#binary-sensor-counts), [256-bit
readings](#maximizing-a-packed-reading) and any other measurement that can
be ranked. The [open data guide](learn-extrema-open.md) searches Kepler
photometry, earthquake accelerograms and EEG recordings in their original
units. The [transfer benchmark](learn-extrema-transfer.md) trains regional
and lag models and compares them with adaptive refinement on unseen
recordings. For regularly sampled measurements with peaks at different
times, the [earthquake benchmark](learn-extrema-earthquakes.md) learns how
far to probe around promising observations. The [multiscale comparison on
stars and EEG](learn-extrema-multiscale.md) fits strides in retained rows
for irregular light curves and in milliseconds for regularly sampled EEG.
The [cross-domain comparison](learn-extrema-cross-domain.md) tests how well
those search schedules transfer to a field absent from training. The [stride
benchmark](learn-extrema-strides.md) compares learned schedules with fixed
starting strides from 16 to 2,048 samples. The [pilot
benchmark](learn-extrema-pilot.md) uses the initial uniform readings to
predict a starting stride for each search. The [confidence and correlation
benchmark](learn-extrema-confidence.md) adds a check on the predicted gain
and estimates local correlation length. The [paired sampling
experiment](learn-extrema-paired.md) spends part of the same pilot budget on
neighbors at several distances. The [online refinement
experiment](learn-extrema-online.md) estimates correlation length again as
more observations arrive and adjusts the remaining strides.

## Running the examples

Each example on this page is a complete program. Save it as `mine.mkt`,
then build and run it from the repository root with a
[bootstrapped seed](../toolchain/README.md#start-without-rust).

```sh
work=$(mktemp -d)
sh toolchain/learn/extrema/build.sh target/toolchain/makoto-seed "$work/mine" ./mine.mkt
"$work/mine"
```

A program can use any module in the [extrema
folder](../toolchain/learn/extrema). List each `mod` after the ones it
depends on. An invalid argument, such as an empty recording or a zero
budget, stops the program at an assertion.

## Maximizing a packed reading

If the 256 sensors encode one unsigned number, store its 32 bytes in
**most significant byte first** order. One active high bit can outweigh
all 255 lower bits together. The [`packed`](../toolchain/learn/extrema/packed.mkt)
module compares all 256 bits, including the last bit when every earlier
bit ties.

```makoto
mod real;
mod draws;
mod heap;
mod region;
mod lag;
mod packed;

fn main() -> u8 uses alloc, io {
    // Four readings. The second and third differ in the last bit alone.
    let mut data = [0u8; 128];
    for i in 32usize..96 { data[i] = 255; }
    data[63] = 254;
    // Read three of the four times, in random order.
    let mut order = draws::new(4, 3, 2);
    let mut trace = [0usize; 3];
    for i in 0usize..3 { trace[i] = draws::next(&mut order); }
    print_uint(packed::winner(false, &data, 0, &trace) as u64);
    print_str("\n");
    0
}
```

This prints 2. `draws` picks distinct times uniformly. `winner` keeps the first
measured winner. Pass `true` for the lowest reading. For an exact answer,
put every time in the trace. For little-endian input, reverse the bytes
first. If sensors instead have calibrated weights, sum the weights of the
active sensors and [rank the sums](learn-extrema-open.md#choosing-a-projection).
The count search below gives every sensor equal weight.

### Learning where to query a packed reading

Fit a model when you have at least two complete past recordings with a
common time origin. Keep the recording you plan to search out of training.
The [`sensors`](../toolchain/learn/extrema/sensors.mkt) program learns
from three synthetic recordings, then compares every method on a fourth.
Its arguments are the direction and the number of calls.

```sh
sh toolchain/learn/extrema/build.sh target/toolchain/makoto-seed "$work/sensors" sensors
"$work/sensors" max 256
```

`packed::codes` turns readings into the codes described below.
`packed::fit(minimum, &codes, &starts, &rows)` learns from the listed
rows, where row `r` covers `starts[r]..starts[r + 1]`. Then
`packed::probe(&model, strategy, &data, base, len, seed, &mut trace)`
fills the trace and returns the winning time. Each search reads as many
distinct times as the trace has slots. The same seed repeats the search.
With `minimum` set, the model reverses the codes and returns the lowest
original reading. A search that skips some times cannot rule out a better
reading there.

| Strategy | Initial measurements | Remaining measurements |
|---|---|---|
| `REGION` | All queries split between learned regions and the rest | None |
| `LAG` | 75% uniform | Follow learned offsets |
| `COMBINED` | 75% regional | Follow learned offsets |
| `TIEBREAK` | 75% uniform | Prefer a regional target on tied lag proposals |
| `WEIGHTED` | 50% uniform | Increase positive lag scores by 25% for observations in learned sections |
| `HALF_LAG` | 50% uniform | Follow learned offsets with the original lag ranking |

The initial share rounds up. For example, at 1,024 calls `WEIGHTED` first
samples 512 distinct times uniformly, then spends 512 calls following
offsets. Every new measurement can propose further offsets.

`WEIGHTED` divides each recording into 16 equal fractions of its duration.
It learns which four sections have the most excess mass in the high tail of
the training codes. The nonzero entries of `model.sections` mark them. The
bonus depends on the section of the **observed source** of an offset. It
applies even if the proposed target crosses a section boundary. Zero and
negative scores keep their original priority. Compare against `HALF_LAG`
with the same seed to isolate the effect of the section weights. The three
original regional strategies still use the independently selected time
coordinate in `model.region`.

These strategies reuse the [lag and region
models](#combining-regions-and-offsets) from count search. A compact code
directs the probes. For maxima it counts leading ones, then uses the four
bits following the first zero to distinguish values in that range. This
gives finer bins near full scale. Codes saturate at 255, so even an all-ones
prefix cannot stop the search. The code can lose predictive information on
other distributions. Compare with uniform draws on held-out recordings at
the same budget before relying on a learned preference.

### Learning the split and regional bonus by budget

Use [`tuned::fit`](../toolchain/learn/extrema/tuned.mkt) when the query cap
is known. The plan stores the cap and the refitted model. `tuned::pilot`
gives the number of calls before the first offset and `plan.bonus` the
extra weight in eighths.

```makoto
mod real;
mod elementary;
mod draws;
mod heap;
mod region;
mod lag;
mod packed;
mod phases;
mod tuned;

fn main() -> u8 uses alloc, io {
    // Two past recordings of 1,024 readings and a new one. Every reading
    // repeats a random byte and a mark is followed by a peak.
    let mut row = [0u8; 3072];
    for i in 0usize..3072 {
        let r = draws::mix(i as u64);
        row[i] = (r % 128) as u8;
        if i > 4 && draws::mix((i - 4) as u64) % 61 == 7 { row[i] = 192 + (r % 60) as u8; }
    }
    let data = packed::paint(false, &row);
    let codes = packed::codes(false, &data);
    let starts = [0usize, 1024, 2048, 3072];
    let past = [0usize, 1];
    let plan = tuned::fit(false, &data, &codes, &starts, &past, 64);
    let mut trace = [0usize; 64];
    let best = tuned::probe(&plan, tuned::SPLIT, &data, 2048, 1024, 42, &mut trace);
    print_uint(tuned::pilot(&plan, 1024) as u64);
    print_str(" calls before the first offset, best reading at ");
    print_uint(best as u64);
    print_str("\n");
    0
}
```

Fit once per budget. Training requires at least two nonempty historical
recordings and a positive budget. Keep the recording to be searched out
of the entire selection process.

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
`plan.score` reports the mean improvement in this training score, with
zero for the fixed policy. Evaluate actual winners on independent recordings
to measure changes in aggregate value.

### Starting the lag search at recurring phases

Pass `tuned::PHASED` in place of `tuned::SPLIT` for recordings with a shared
sampling interval and time origin. The search uses the same fitted plan,
query cap, lag ranks and regional bonus. The
[`phases`](../toolchain/learn/extrema/phases.mkt) module changes where the
pilot looks. `tuned::uniform(&plan, tuned::PHASED, len)` gives the number of
uniform calls.

A phase is a time index modulo 1,024. During fitting, each training
recording gives a phase its share of extreme readings minus its share of
all readings. For maxima the most significant byte of an extreme reading
is `0xff`. For minima it is `0x00`. Adding the scores gives each recording
the same weight. The plan retains the eight highest scoring phases, with
earlier phases winning ties. It falls back to the original pilot if a
training row has no extremes or consists entirely of extremes, or if
fewer than eight phases have positive scores.

For a pilot of `p` calls, the first `ceil(p / 2)`
calls follow the same uniform sequence as the original search. The rest
sample unused times in the preferred phases without replacement. A
random permutation of the whole recording supplies any missing starts
when those times run out. Only the uniform prefix can support a
statement about the rank of the result. The lag search can follow up on any paid reading.
A 1,024-call plan with a 384-call pilot, for example, spends 192 calls
uniformly, 192 on phase starts and 640 on follow-ups.

The phase period, tail cutoff and number of preferred phases are fixed
design choices. The preferred phases are learned from the supplied
recordings. A shifted origin or a change in sampling rate can erase the
advantage. Compare against `tuned::SPLIT` on separate recordings before
relying on phase alignment.

### Learning the period, count and pilot split by budget

`tuned::LEARNED` also chooses how much of the pilot to spend on recurring
phases. For a given cap, the total pilot size, lag ranking and regional
bonus stay the same as with `tuned::PHASED`. Fit one plan per budget on
complete historical recordings, excluding the one to be searched.

`plan.learned` holds the period, the preferred positions, their share of
the pilot in sixteenths and the training score.
`tuned::uniform(&plan, tuned::LEARNED, len)` gives the globally uniform
prefix. Subtract it from `tuned::pilot(&plan, len)` to get the number of
phase starts. A zero period means the entire pilot is uniform.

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
actual winners on separate recordings to assess transfer. In the
[`sensors`](../toolchain/learn/extrema/sensors.mkt) example with 256 calls,
the peaks recur at five phases of 1,024. The learner picks a period of
4,096 with 16 positions, which leaves out some of the 20 places where
they fall. It finds the best reading in 2 of 101 searches. The fixed
period finds it in all 101. Both reach the top 1% every time.

### Learning individual weights within the preferred phases

Pass `tuned::WEIGHTED` to favor times in positions that repeatedly produce
near-endpoint readings in the training recordings. It keeps the period,
preferred positions, total pilot size, uniform prefix, lag ranking and
source bonus of `tuned::LEARNED`. Both run on the same fitted plan.

`plan.learned.weights` holds one weight for each entry of
`plan.learned.preferred`. The weights are positive and sum to one when a
phase pilot is available. An empty list indicates a wholly uniform pilot.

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
decided by all 256 bits.

### Reading a device

`tuned::probe` needs the whole recording in memory. To query a device,
hold one reading at a time instead. `tuned::begin` chooses the pilot
before any reading. After that `lag::next` gives each time and
`packed::note` records the 32 bytes read there. Replace the call to
`tuned::probe` in the example above with the loop below. It makes the
same calls. The two inner copies stand in for the device.

```makoto fragment
    tuned::begin(&plan, tuned::SPLIT, 1024, 42, &mut trace);
    let plain = lag::untied();
    let mut chase = lag::chase(1024, 64);
    let mut best = 0usize;
    // The reading in hand comes first and the best one second.
    let mut held = [0u8; 64];
    for i in 0usize..64 {
        let time = if i < tuned::pilot(&plan, 1024) { trace[i] }
            else { lag::next(&mut chase, &plan.model.ranked, &trace, &plain) };
        trace[i] = time;
        for j in 0usize..32 { held[j] = data[(2048 + time) * 32 + j]; }
        packed::note(&plan.model, &mut chase, &held, 0, time, 1024, plan.bonus, &plain);
        if i == 0 || packed::beats(false, &held, 0, 1) {
            best = time;
            for j in 0usize..32 { held[32 + j] = held[j]; }
        }
    }
```

## Binary sensor counts

Use the [`search`](../toolchain/learn/extrema/search.mkt) module when each
query reads 256 binary sensors at one zero-based time and returns the
number of active sensors, from 0 to 256.

Try the [five synthetic recordings](#synthetic-recordings) from the repository
root.

```sh
sh toolchain/learn/extrema/build.sh target/toolchain/makoto-seed "$work/panel" panel
sh toolchain/learn/extrema/build.sh target/toolchain/makoto-seed "$work/transits" transits
"$work/panel"
"$work/transits"
```

For a recording in memory, one call to `search::run` does everything.

```makoto
mod draws;
mod heap;
mod search;

fn main() -> u8 uses alloc, io {
    let counts = [128u64, 150, 117, 138, 150];
    for side in 0usize..2 {
        let p = search::policy(side == 1, 5, 5, 0);
        let mut trace = [0usize; 5];
        let r = search::run(&counts, 0, 5, p, &mut trace);
        if side == 1 { print_str("min "); } else { print_str("max "); }
        print_uint(counts[r.time]);
        print_str(" at time ");
        print_uint(r.time as u64);
        print_str(" in ");
        print_uint(r.calls as u64);
        print_str(" calls\n");
    }
    0
}
```

To query a device, ask the search for each time and tell it the count.
In this example `sensor` stands in for the device and now and then
returns a value it could not have measured.

```makoto
mod draws;
mod heap;
mod search;

fn sensor(time: usize, attempt: usize) -> u64 {
    if (time + attempt) % 50 == 0 { return 999; }
    draws::mix(time as u64) % 200
}

fn main() -> u8 uses alloc, io {
    let mut trace = [0usize; 64];
    let mut s = search::start(1000000, search::policy(false, 48, 64, 42));
    let mut failed = 0usize;
    while search::more(&s) {
        let time = search::next(&mut s, &trace);
        let mut attempt = 0usize;
        while !search::tell(&mut s, time, sensor(time, attempt), &mut trace) {
            attempt += 1;
            failed += 1;
        }
    }
    print_uint(s.report.score);
    print_str(" at time ");
    print_uint(s.report.time as u64);
    print_str(" with ");
    print_uint(failed as u64);
    print_str(" repeated reads\n");
    0
}
```

`tell` refuses a count above 256 and leaves the search as it was. Read the
same time again or give up. `s.report` always holds the best result so far.
For other measurements see [searching a device in original
units](learn-extrema-open.md#choosing-a-projection). A sequential source
cannot jump between times, so use [rolling windows or threshold
events](#measuring-sustained-signals) there.

Each search measures distinct times. The first measured time wins a tie.
The report gives the winning time and its score, the total and uniform
calls, the reason for stopping and the remaining gap. A score always
grows toward the requested end, so for a minimum it is 256 minus the
count. The same seed repeats the same search. Choose a new one for each
independent trial.

## Choosing a stopping rule

| Goal | Setting | When the search stops |
|---|---|---|
| Best reading | `search::policy(minimum, budget, budget, seed)` | At the full budget. Set it to the recording length for an exact answer. |
| Threshold | `p.threshold = search::score(minimum, count)` | On the first count at or beyond the threshold. On a miss the best reading is still available. |
| Top or bottom 1% | A budget of `chance::rank_budget(len, 1, 95)` | After up to 299 reads, for a 95% chance of a count in that tail, with ties counted favorably |
| Certified gap | [`bounded::run`](../toolchain/learn/extrema/bounded.mkt) with a change of 2 and a gap of 1 | With a guaranteed change of at most two counts per tick, once no unread time can improve the answer by more than one count |

All of them respect the budget and stop at exhaustion or the physical
limit (256 for maxima, 0 for minima). `r.stop` names the reason. Only
`r.gap == 0` certifies an exact extremum. A bounded search checks
measured pairs for contradictions and reports the remaining gap even when
the budget runs out. Its certificate depends on the supplied bound
holding at **every** tick. An observed slope alone cannot justify it.
`bounded` has the same `start`, `more`, `next` and `tell` steps for a device.

The first three use a sparse Fisher–Yates shuffle with memory proportional
to the calls made. For a fixed recording and uniform sampling without
replacement, the chance of missing the desired fraction `q` in `B` calls is
at most `(1 - q)^B`. Use `chance::rank_budget(len, percent, confidence)` to
plan the cap, with both in whole percent. This probability describes the
sampling plan. Replaying the same pseudorandom seed repeats the same trial.
A high rank can still leave a large count gap.

## Refining a sample

If high counts cluster in time, a promising reading can lead to a higher
neighbor. The same strategy works for minima. For example, to spend 384
reads exploring and up to 128 following nearby peaks, use
`search::policy(false, 384, 512, seed)`.

The second argument caps the uniform part **within** the budget that follows it.
After sampling, the search picks the best reading with an unread neighbor,
breaking ties by observation order. It checks the left side first and
updates priorities after every read. The heap and visited set grow with
the calls made. An isolated spike can be missed when too few reads go
toward exploration.

Only the calls in `r.uniform` contribute to a rank confidence. Keeping the
best reading across both phases preserves that lower bound. A threshold
hit stops either phase. A calibrated hit probability for uniform sampling
does **not** apply to the local probes. A bounded search chooses its own
intervals.

## Learning where to spend a fixed budget

Four optional methods change which times get measured. Fit each direction
separately. Keep the new recording out of training. Each search stops at
its cap, exhaustion or a physical limit and returns the first measured
winner.

```makoto
mod real;
mod draws;
mod heap;
mod search;
mod region;
mod lag;
mod recorded;
mod cohort;
mod learned;
mod counts;

fn main() -> u8 uses alloc, io {
    // Two past recordings of 2,000 counts and a new one. A dip to 80
    // comes eight ticks before a peak.
    let mut rows = [128u64; 6000];
    for i in 8usize..6000 {
        if draws::mix((i - 8) as u64) % 97 == 0 { rows[i] = 180 + draws::mix(i as u64) % 60; }
        else if draws::mix(i as u64) % 97 == 0 { rows[i] = 80; }
    }
    let starts = [0usize, 2000, 4000, 6000];
    let past = [0usize, 1];
    let model = learned::fit(false, &rows, &starts, &past);
    for method in learned::REGION..learned::TIEBREAK + 1 {
        let mut trace = [0usize; 256];
        let r = counts::run(&model, method, &rows, 4000, 2000, 42, &mut trace);
        learned::show(method);
        print_str(" ");
        print_uint(r.score);
        print_str("\n");
    }
    0
}
```

[`counts`](../toolchain/learn/extrema/counts.mkt) also has the steps
`start`, `more`, `next` and `tell` for a device. The
[transfer benchmark](learn-extrema-transfer.md) applies the same models to
relative ranks.

### Learning time offsets

Use `learned::LAG` when a reading might predict nearby extremes. The model
bins observed counts in groups of four. For each group it estimates the
probability of a top 1% reading for maxima or bottom 1% for minima at
offsets of 1, 2, 4, …, 256 ticks in both directions. It includes ties at
each recording's cutoff. It shrinks each rate toward that recording's
baseline using 4,096 pseudo-observations and ranks offsets by the smallest
improvement across training recordings.

It spends three quarters of the budget rounded up on uniform exploration.
The remaining calls go to the highest-ranked proposals from all readings
so far. Every call counts toward the cap. Only the initial draws are
uniform. Until a physical limit or exhaustion proves the answer, a better
reading may remain. The [`lag`](../toolchain/learn/extrema/lag.mkt) module
accepts up to 131,070 calls per search.

### Learning positions or phases

Use `learned::REGION` when recordings share a time origin and extreme counts might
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
These draws are uniform within groups, so `r.uniform` is zero.

Selection can favor a feature by chance. Compare
the mean best measured count with uniform sampling on separate recordings
at the same budget before adopting this method.

### Choosing regions for a query budget

Use [`budgeted::fit`](../toolchain/learn/extrema/budgeted.mkt) when the
objective is the best sensor count after a known number of calls. Refit
for each new direction or budget and reuse the plan across searches.

```makoto
mod real;
mod draws;
mod heap;
mod chance;
mod region;
mod budgeted;

fn main() -> u8 uses alloc, io {
    // Two past recordings of 1,600 counts, higher at every 16th tick.
    let mut rows = [0u64; 3200];
    for i in 0usize..3200 { rows[i] = 100 + draws::mix(i as u64) % 40 + if i % 16 == 5 { 60 } else { 0 }; }
    let starts = [0usize, 1600, 3200];
    let past = [0usize, 1];
    let plan = budgeted::fit(false, &rows, &starts, &past, 8);
    budgeted::show(&plan);
    let mut trace = [0usize; 8];
    budgeted::probe(&plan, 5000, 42, &mut trace);
    print_str(", first time ");
    print_uint(trace[0] as u64);
    print_str("\n");
    0
}
```

`probe` chooses all times before any reading, so it needs only the length
of the new recording. Measure them in order and stop at the physical limit.

For each of the same six time coordinates, fit the preferred bins while
leaving one training recording out in turn. On the omitted recording,
calculate the expected best count when spending 3/8 or 1/2 of the budget
in those bins, rounded up. The calculation uses the probability of missing
each count threshold in both groups when drawing without replacement.
This takes additional passes over the training data.

The learner chooses the feature and allocation with the largest minimum
improvement over uniform across the omitted recordings. If every choice
fails to improve at least one recording, `budgeted::uniform(&plan)` is
true and the search uses ordinary uniform sampling. Otherwise it refits the selected
feature on all training recordings. `plan.gain` measures
improvement in sensor counts, with positive values favorable for both
directions. A gain during validation can disappear on another recording.

To choose the coordinate yourself, rank its bins with `region::excesses`
and `region::prefer`, then sample with `region::draw`. This learns, for
example, which remainders modulo 16 to prefer and spends half the calls there.

### Combining regions and offsets

Two methods use both models. `learned::fit` needs two or more complete
recordings for them. Each search uses a single budget for exploration and
follow-up measurements.

* `learned::COMBINED` spends the first three quarters (rounded up) using the
  regional sampler. With 1,024 calls that means 384 preferred times and 384
  other times if both groups have room. The lag model uses the remaining
  256 calls to follow promising offsets. Here `r.uniform` is zero.
* `learned::TIEBREAK` uses uniform exploration for the first 768 calls in
  that example. When pending lag proposals have equal scores, it prefers
  those targeting a learned region, then earlier observations.
  Here `r.uniform` is 768.

Both searches skip duplicate and out-of-range proposals without spending a
call. Follow-up measurements can propose further offsets. To compare the
individual methods on the same fitted data, pass `learned::REGION` or
`learned::LAG`. Each search has its own budget.

## Learning a count threshold

[`calibrate::tails`](../toolchain/learn/extrema/calibrate.mkt) counts, for
one complete training recording, how many times reach each score. Given a
cap and a desired probability in percent, `calibrate::strictest` finds the
highest score that meets the probability on that recording. Take the lowest
over the training recordings, starting with `search::LIMIT` as the limit, to
meet it on **every** one. With `K` qualifying times out of `N`, the hit
probability for `B` distinct draws is `1 - choose(N - K, B) / choose(N, B)`,
with the cap clipped to `N`.

```makoto
mod draws;
mod heap;
mod search;
mod chance;
mod calibrate;

fn main() -> u8 uses alloc, io {
    // Three past recordings of 1,000 counts and a new one.
    let mut rows = [0u64; 4000];
    for i in 0usize..4000 { rows[i] = 60 + draws::mix(i as u64) % 120; }
    let mut limit = search::LIMIT;
    for r in 0usize..3 {
        let tails = calibrate::tails(&rows, r * 1000, 1000, true);
        limit = calibrate::strictest(&tails, limit, 100, 95);
    }
    let mut p = search::policy(true, 100, 100, 42);
    p.threshold = limit;
    let mut trace = [0usize; 100];
    let r = search::run(&rows, 3000, 1000, p, &mut trace);
    print_str("threshold ");
    print_uint(search::LIMIT - limit);
    if r.stop == search::REACHED { print_str(", reached in "); } else { print_str(", missed in "); }
    print_uint(r.calls as u64);
    print_str(" calls\n");
    0
}
```

Keep complete recordings aside for validation. `chance::miss` and
`calibrate::expected_draws` give the miss probability and the mean calls
including capped misses on a held-out recording. A learned threshold carries
an empirical claim on a new recording. Training performance cannot guarantee
a new hit rate.

## Measuring sustained signals

Both scans in [`scan`](../toolchain/learn/extrema/scan.mkt) read every tick
once in time order.

- `scan::peak(width)` keeps the best of the last `width` readings. Push one
  score per tick. From the first complete window on, `scan::score` and
  `scan::time` give its best reading. Equal counts favor the earliest tick
  still in the window. The queue gives linear time and O(width) space. To
  find the darkest five consecutive ticks, minimize the **maximum** of each
  five-tick window.
- `scan::run` finds the next run of consecutive threshold hits from a
  given time using constant working space. Each run has a half-open time
  range, its most extreme reading and the sum of distances from the
  threshold in count-ticks. Equal readings at the threshold count toward
  duration and contribute zero to this sum.

The [transit example](../toolchain/learn/extrema/transits.mkt)
fits a low-count threshold on three light curves and searches a fourth.
It then scans that held-out curve separately to evaluate the rule, list dips
lasting at least five ticks and locate the darkest five-tick window. These
full scans cost additional reads.

## Synthetic recordings

The [generator](../toolchain/learn/extrema/recordings.mkt) uses
seeded integer arithmetic. Each series is an illustrative process in active
channels per tick. The tick duration is arbitrary. The
[search example](../toolchain/learn/extrema/panel.mkt) uses 4,096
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
sh toolchain/learn/extrema/build.sh target/toolchain/makoto-seed "$work/policies" policies
sh toolchain/learn/extrema/build.sh target/toolchain/makoto-seed "$work/windows" windows
"$work/policies" > search.csv
"$work/windows" > windows.csv
sh toolchain/learn/extrema/check.sh target/toolchain/makoto-seed
```

The [search benchmark](../toolchain/learn/extrema/policies.mkt)
runs both directions at caps of 64 and 512 reads on 4,096 and 65,536 ticks.
Each comparison pairs the same 65 recordings (seeds 42 through 106) with
the same search seeds (0 through 64). Uniform and refined look for the best count.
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

The [window benchmark](../toolchain/learn/extrema/windows.mkt)
checks every count and tie position against independent slice scans for
widths 16 and 256 on 65,536 ticks. It reports the median time per window
over five passes for each implementation. Times vary with hardware and load.
