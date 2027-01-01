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
