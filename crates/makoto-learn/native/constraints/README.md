# Learning joint constraints on scalar records

This native Makoto learner fits an optional 32-bit answer from a finite
array of labels and a provider of complete rows. It judges a set of
three input locations together. Each output position learns its own set
and response function.

## Interface

Provide positive constants `FIELDS: usize` and `TRAIN_ROWS: usize` and a
function `training_row(i: usize, layout: u8) -> [u64; FIELDS]`. The
layout is an opaque argument for the provider. Include
[predict.mkt](predict.mkt) and [fit.mkt](fit.mkt) in the same module.

```makoto
let mut model = empty_model();
let report = fit_report(&mut model, &labels, count, layout);
let answer = predict(&model, &row);
```

- `labels` is a `[u32; TRAIN_ROWS]`. The fitter reads only the first
  `count` rows and labels. `fit` takes the same arguments and returns
  just the readiness flag. A failed refit invalidates the model.
- `report.fields` records the row width. `local` counts triples tried
  on neighboring columns and `tried` includes both passes. `retained`
  and `channels` count columns and varying locations in the second
  pass. They stay zero if the first pass solves every position exactly.
- `model.used` counts address slots, including any reuse across positions.
  `report.errors` counts training rows with any wrong or unresolved
  part. It equals `count` if the fit fails. Check `model.ready` first.
- Include [export.mkt](export.mkt) to print a `restore` function for a
  ready fit. Inference needs just `FIELDS`, the predictor, that function
  and rows in the same layout. Call `restore(&mut model)` once. The
  result of `predict` is `Option<u32>`.

## Search

A location selects a column and one of its 32 base-four places by
division and remainder. A constant output place becomes a literal.
For each of the other places in the answer, the fitter searches for
three distinct varying input locations. It imposes no relation between
their scales, or between the triples at different output places.

1. Cache all input columns. Slide a window of three columns in schema
   order and try every choice of one varying place per column. Retire
   each output place as soon as a triple fits it exactly.
2. For places still open, try triples of locations from an index spanning
   the record. This pass allows multiple locations in the same column.
   Up to 24 columns, include all varying columns. In larger schemas,
   include a column if its number of distinct whole values is 2 to 4
   or at least three quarters of the sample size, excluding constants.
   Visit the low counts first. This input-only restriction can miss
   distant dependencies. If more than 768 varying locations qualify,
   the fit fails.
3. For each triple, pair successive rows with identical **joint** values,
   using each row at most once. A disagreement costs at least one
   error. Reject an output place at 24 disagreements among the first
   64 pairs, or the available pairs if fewer. Packed counters check all
   pending places together. This order-sensitive shortcut can reject
   a useful noisy triple. No individual input is scored against a label.
4. For each surviving place, cancel pairs of unequal responses within
   each of the 64 joint keys. Stop if these unavoidable errors already
   prevent improvement. Verify the remaining proposals on the whole
   fitting prefix. Only a strict majority supplies a value. A single
   observation suffices for an otherwise empty key. Count unresolved
   observations as errors. Keep the first triple attaining the lowest
   error among survivors, allowing at most `floor(count / 6)` errors per
   place.

## Frozen representation and limits

Each projection encodes its own 4 × 4 × 4 grid by successive forward
differences modulo five along the three axes. Evaluation sums the 64
coefficients multiplied by the corresponding products of binomial
coefficients. This reversible encoding has the capacity of the full
grid. It carries no counts and shares no statistics between positions.
A missing key or a key without a strict majority encodes 4. If any
place evaluates to 4 or the fit failed, the whole answer is `None`.

The row cache alone takes `8 * FIELDS * TRAIN_ROWS` bytes on the stack.
The index adds approximately `768 * TRAIN_ROWS` bytes of location data.
The second search can take cubic time in the number of indexed locations
even before counting row comparisons. The learner assumes that the
selected local relationships persist on new rows. A good finite fit
cannot certify this.
