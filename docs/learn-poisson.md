# Fit Poisson mixtures with many empty bins

The [Makoto learner](../toolchain/learn/poisson/poisson.mkt) estimates the
expected count in a bin as a nonnegative sum of features. A bin might be
one region in one hour. Give it the feature totals over **all** bins, then
one row per observed event. Exact totals let the fit account for empty
bins without enumerating them. The size of the table depends on the number
of events and features.

## Try it

From the repository root, use a self-hosted Makoto compiler and a C11
compiler. The build refuses to overwrite an executable.

```sh
dir=$(mktemp -d)
sh toolchain/learn/poisson/build.sh --snapshot "$dir/fit" "$dir/tests"
"$dir/tests"
printf '10,20\n1,0\n1,0\n0,1\n' | "$dir/fit"
```

The result is `0.1875,0.05625`. Here two events used only feature one
and one used only feature two. The exposures are 10 and 20 units. A new
bin with features 2 and 4 has mean count
`2 × 0.1875 + 4 × 0.05625 = 0.6`. The expected training total is
`10 × 0.1875 + 20 × 0.05625 = 3`.

`--snapshot` verifies the stored starter's SHA-256 and compiles it privately.
To use an existing compiler, pass its path in place of `--snapshot`.
Run the unit and CLI refusal checks with
`sh toolchain/learn/poisson/check.sh target/toolchain/makoto-seed`.
Set `SANITIZE=1` to check address and undefined behavior on a supported host.

## Supply the table

The [command](../toolchain/learn/poisson/main.mkt) reads decimal CSV from
standard input with no header, spaces or quoting. End each row with LF.
Use one to 64 columns and at most eight million fields including the totals.
Numbers must be accepted by [float_parse](../std/float_parse.mkt).

* The first row holds strictly positive exposures. Each is the sum of
  one feature across every forecast bin, counted once even if several events
  occurred together.
* Each further row gives the features of one observed event's bin. Repeat
  the row if that bin had multiple events. Each field must be nonnegative
  and no larger than the column exposure. Each event needs some positive
  support. At least one event is required.
* Forecast features must be available at issue time. The caller is responsible
  for the exposures, units, issue times and chronological evaluation split.

The result is one row of coefficients, in feature order. Check exit status
before using it. Malformed inputs and exhaustion of the 1,000-pass limit
fail. This command fits rates. It makes no claims about independence of
events or calibration of probabilities derived from those rates.

## How it works

Let `E[j]` be exposure, `x[i,j]` the feature for event i and `w[j]` a
coefficient. Up to terms independent of w, the count log likelihood is

```text
sum_i log(sum_j w[j] x[i,j]) − sum_j w[j] E[j].
```

Writing each component's share as `w[j] E[j] / sum_k w[k] E[k]` separates
the total rate from the composition. The optimal total is the event count n.
A symmetric Dirichlet prior with parameter 3/2 on shares adds half an event
to each component in the expectation-maximization update. Starting with
equal shares, repeat

```text
r[i,j] = w[j] x[i,j] / sum_k w[k] x[i,k]
w[j]   = (0.5 + sum_i r[i,j]) n / ((n + 0.5 × columns) E[j]).
```

Rows with only one possible assignment contribute a fixed count on every
pass. The fit stops when no share moves more than 1e-12 or the budget is
exhausted. This tolerance measures the update size. It cannot guarantee
well-separated components or predictive skill.

## Call from Makoto

Include `poisson`, [real](../toolchain/learn/real.mkt) and
`std::binary64`. Values are IEEE 754 binary64 bits stored as `u64`.
Use positive zero or positive values between 2⁻¹⁸⁰ and 2¹⁸⁰.

* `poisson::fit(&exposure, &rows, budget, &mut weights)` takes a flat
  row-major event matrix. The output slice must match the exposure length.
  It returns the pass count or `None` for an invalid design. A count equal
  to the budget leaves convergence uncertain.
* `poisson::rate(&features, &weights)` evaluates one bin in the original
  feature units. Supply equal lengths and finite inputs in the same range
  as the fit.

## Rare events in groups

The [grouped learner](../toolchain/learn/poisson/grouped.mkt) works on
counts for bins with the same features. It has five operations. Fit
categorical effects on a positive reference rate, select a cutoff from
a separate calibration sample, measure how much information was lost
by grouping, encode a local burst or measure a change in a timed series.
Each uses one command line followed by CSV rows on
standard input. End every line with LF. The executable accepts at most
one million data rows.

```sh
dir=$(mktemp -d)
sh toolchain/learn/poisson/build.sh --grouped --snapshot "$dir/grouped" "$dir/tests"
"$dir/tests"
printf '0,2,0\n10,1,1,0\n10,2,2,0\n' | "$dir/grouped"
printf '1,4,3,40\n4,2\n2,0\n1,1\n4,0\n' | "$dir/grouped"
printf '2,3,0\n2,1\n8,4\n21,0\n' | "$dir/grouped"
```

### Fit with an offset

Start with `0,strength,0`. Each row is
`trials,hits,offset,level1,...,levelK`. Use 1–8 categorical predictors with
integer levels 0–31, a positive binary64 offset in [2⁻⁶⁰, 2⁶⁰] and integer
strength from 1 to 1,000,000. Counts are unsigned integers, trials must
be positive, hits cannot exceed trials and total trials must be at most
2⁵². At least one hit is required. Include all groups with zero hits.

The [fit](../toolchain/learn/poisson/factors.mkt) models an expected count
per trial. For group i with n trials and y hits, let

```text
rate[i] = offset[i] × intercept × product_j multiplier[j, level[i,j]]
mu[i]   = n[i] × rate[i].
```

It maximizes the Poisson log likelihood plus
`strength × sum(log(v) − v)` over non-reference multipliers v. This is a
Gamma prior with shape 1 + strength and rate strength. Level zero and
unseen levels have multiplier one. A whole factor can be updated together
because a group occupies only one of its levels. For a level, divide
its hits plus strength by its expected count at unit multiplier plus
strength. The intercept matches the unpenalized total.

The output line gives the intercept followed by 32 multipliers per factor
in column order. The example returns intercept 0.1 and unit multipliers.
Fitting stops at a maximum relative update below 1e-9. It refuses a
nonconverged fit after 4,096 passes or if coefficients leave the allowed
offset range. A second fit can use the first fit's rates as offsets when
learning a related, rarer outcome.

### Select a cutoff or abstain

Start with `1,budget,min_hits,min_percent`. Provide `trials,hits` for each
distinct calibration score, highest first. The caller merges exact ties.
[Selection](../toolchain/learn/poisson/select.mkt) returns the number of
whole groups to take. Zero means abstain. A malformed table fails.

* With both minima zero, take the longest prefix within a budget on
  total selections. Outcome labels play no part in this choice.
* Otherwise the budget limits false positives. Of the prefixes with
  enough hits and precision at least `min_percent` (0–100), choose the
  one with most hits. Prefer fewer false positives on a tie. At least
  one hit is required. The example takes three groups with three hits
  and four false positives.

Precision uses integer cross products. Totals must fit unsigned 64 bits.
Freeze the selected score cutoff before evaluation. An empirical budget
on calibration data cannot guarantee future precision or volume.

### Check the limits of a representation

Start with `2,required_hits,0` and supply `trials,hits` per identical
feature group in any order. A fixed decision based solely on these
features has to accept or reject the whole group. For a goal of 1–4,096
hits, the result is the smallest possible number of false positives to
reach at least that many hits. The example needs four. An unreachable
count fails.

The dynamic program stores the minimum cost for each hit count, merging
overshoots into the goal. It updates in descending order so each group
contributes at most once. This is a retrospective bound using known
outcomes. It emits no decision rule. It applies only to fixed decisions
on the specified groups. Other features, finer measurements or rules
that split a group have different limits.

### Measure concentration in nested windows

Use the [scan](../toolchain/learn/poisson/scan.mkt) to make a categorical
feature from counts in three recent windows and a longer history. All
four windows end at the same instant. Supply only records available by
then. Use equal observation effort per unit time or interpret changes in
coverage as a possible source of apparent bursts.

```sh
printf '3,720,1,6,24\n0,0,0,0\n0,0,1,1\n2,2,2,2\n' | "$dir/grouped"
```

The command is `3,history,w1,w2,w3`, with positive integer lengths
`w1 < w2 < w3 < history` in any one unit. Rows are
`count1,count2,count3,total` in nondecreasing order. History and total
may each be at most 100,000,000. The example returns levels 0, 2 and 4,
one per line. The grouped fit accepts these as a factor column. Include
the empty windows in the trial counts.

For a window occupying fraction p of the history, suppose a homogeneous
Poisson process produced n events in that history. Conditional on n, the
window count k is binomial with probability p. Multiplying the intensity
inside the window by r changes that probability to rp/(1+p(r−1)). The
log likelihood ratio in bits simplifies to

```text
k log2(r) − n log2(1 + p(r − 1)).
```

Take the largest result over the three windows and r in {4, 32}, then
subtract log2(6) to account for scanning six alternatives. A zero count in
the largest recent window gives level 0. Otherwise start at level 1 and
add one for each threshold reached at 0, 2, 6 and 14 bits. The calculation
uses integer arithmetic with 56 fractional bits for the logarithms.
Cases extremely close to a boundary can round differently from floating
point. No labels are used. The level describes concentration in the past.
Clustering, changes in observation effort and repeated tests across times
and locations preclude reading it as a future event probability.

### Compare a timed series with its history

The [instrument transform](../toolchain/learn/poisson/monitor.mkt) extracts
a categorical change feature from a regularly sampled series. Use it
before the grouped rate fit. An empty or stale series has its own code.
It never supplies a zero reading in place of missing data.

Start with `4,issue,step,freshness,0`. Supply up to 192 rows of
`sample_end,available_at,value` from one channel in strictly increasing
sample order. Before selecting the latest version per sample, remove any
version unavailable at the issue. The learner checks that
`sample_end <= available_at < issue` even in a prefix discarded after a
gap. Use positive integers for the issue, sampling interval and maximum
age, with one clock unit throughout. A sample exactly at maximum age
is fresh. Values must be integers in [0, 2⁵² − 1]. Use the same scale
and offset for the entire series. Subtract the offset from reported
medians and leave absolute deviations unshifted.

```sh
awk 'BEGIN {
    print "4,480,10,30,0"
    for(i=0;i<48;i++) print 10*i "," 10*i+5 "," (i>=45 ? 150 : 99+int(i/3)%3)
}' | "$dir/grouped"
```

The result is `6,15,1,150,100,1`. The six integers give the category,
number of previous blocks, inclusive tail count, latest block median,
historical median and historical median absolute deviation (MAD).
Undefined summary fields are zero. In this example the most recent block
has median 150 and the previous 15 blocks have median 100 and MAD 1.

Use only the uninterrupted suffix. Work backwards in blocks of three
samples, discarding up to two extra samples at the oldest end. Set aside
the newest block. The baseline is the median of the previous block medians.
Compute distances from that baseline and their median using only previous
blocks. For an even number of values, round the midpoint down. The tail
count starts at one and includes every previous block at least as far from
the baseline as the newest. Ties count against declaring an extreme.

| Code | Meaning |
| --- | --- |
| 0 | Fewer than 24 consecutive samples |
| 1 | Latest sample too old, checked before block counts |
| 2 | Zero historical MAD |
| 3 | Absolute change below four MADs |
| 4, 5 | Higher, lower by at least four MADs |
| 6, 7 | Higher, lower by at least six MADs and tail count ≤ total blocks / 16 |

Codes 6 and 7 take precedence over 4 and 5. The transform describes the
recorded series. Its tail count is a descriptive rank. Correlation, gaps
and repeated comparisons preclude interpreting that rank as a calibrated
probability of a future outcome. Record the time values actually became
usable, including processing and any data needed to compute each value.
