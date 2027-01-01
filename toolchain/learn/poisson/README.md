# Batch the instrument monitor

Build the [grouped learner](../../../docs/learn-poisson.md#rare-events-in-groups)
with `build.sh --grouped`. Command 5 runs the same [timed series
comparison](../../../docs/learn-poisson.md#compare-a-timed-series-with-its-history)
as command 4 for many independent channels in one invocation.

Send unsigned decimal CSV on standard input, ending each row with LF.

1. Send `5,series_count,0` once. The count must be 1–65,536.
2. For each series send `issue,step,freshness,row_count`, then exactly
   `row_count` rows of `sample_end,available_at,value`. Each series accepts
   0–192 rows. The batch accepts at most 1,000,000 samples.
3. Close the input and check for exit status zero. Output has one
   six-integer command 4 result per series in input order. A malformed
   series, truncated input or extra record rejects the entire batch
   without printing any results.

For example, an empty series followed by a stale one gives
`0,0,0,0,0,0` and `1,0,0,0,0,0` on separate lines.

```sh
printf '5,2,0\n100,1,5,0\n100,1,5,1\n80,99,32\n' | "$dir/grouped"
```

## Samples with bounded times

Use `6,series_count,0` when the instrument provides a time range for
each measurement. Keep the command 5 series headers and limits. Supply
`lower,upper,available_at,value` per sample in one integer clock unit.
The bounds are inclusive. They must satisfy
`lower <= upper <= available_at < issue`. The width `upper - lower`
may be at most one quarter of `step`. Both endpoints must fall in the
same half-open interval `[k × step, (k + 1) × step)`.

Bins must increase strictly. A missing bin restarts the run used for the
comparison. Each sample must pass the checks, including samples before
a gap. The monitor uses the bin start only to check continuity. It
measures the latest sample's age as `issue - lower`, the greatest
possible age. All six output fields retain their command 5 meanings.

For example, a last sample in `[475, 477]` is fresh at issue 480 with
maximum age 5 and stale at 481. The two results start with 0 (short
history) and 1 (stale).

```sh
printf '6,2,0\n480,10,5,1\n475,477,479,7\n481,10,5,1\n475,477,479,7\n' | "$dir/grouped"
```
