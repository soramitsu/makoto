# Joint tables with output history

[Fit](fit.mkt) · [Predict](predict.mkt) · [Export](export.mkt)

Learn a function from records of u64 scalars to u32 words. At each of
sixteen base-four positions the fitter can combine arbitrary input
places and any earlier output positions. The decoder works from low to
high. A later prediction can reuse several earlier computations.

## Use

Provide positive usize constants `FIELDS`, `TRAIN_ROWS`, `SOURCES` and
`CELLS`, a repeatable `training_row(index: usize, layout: u8) -> [u64; FIELDS]`
and a parallel `[u32; TRAIN_ROWS]` label array. Include the predictor
and fitter in the same module. Pass the length of the fitting prefix
as `count`, between one and the smaller of `TRAIN_ROWS` and 65,535.

```makoto
let mut model = empty_model();
let report = fit_report(&mut model, &labels, count, layout);
if !model.ready { return false; }
let answer = predict(&model, &row);
```

`fit` takes the same arguments and returns just the success flag.
`fit_window` takes an additional usize that limits how far back a
table can read, for comparison with shorter memories. Zero disables
feedback. By default the entire prefix is available. A failed refit
invalidates the model.

The report counts retained fields, raw candidate channels, tuples
scored, positions solved and disagreements across accepted tables.
A tie contributes the minimum error of a single winning symbol.
Measure whole-word coverage and accuracy separately.

## Search

1. Scan every column on up to the first 96 examples, before consulting
   any labels. Group fields by the number of occurrences of their most
   frequent raw value. Fill the `SOURCES` budget from the least populous
   groups first, preferring lower frequencies on ties. Sample evenly by
   column order within a group that only partially fits. Setting
   `SOURCES` to `FIELDS` keeps all fields.
2. Read each retained scalar at every base-four scale. A channel's
   dimension is one plus its largest symbol in the fitting prefix.
   Skip all-zero channels. Order by increasing dimension, then by
   insertion order. A raw channel uses `col` for the input index and
   `scale` for its divisor. A history channel uses `col == FIELDS`
   and stores its earlier output position, starting at zero, in `scale`.
3. At each output position, test a constant, single channels, pairs
   and triples. Only the product of their dimensions must fit `CELLS`.
   A pair or triple is scored even if its members have no association
   with the label individually. The search stops at the first exact
   solution. Otherwise keep the first tuple with the fewest mistakes
   among those with at most 12 in the first 96 examples and at most
   one in eight overall. If none qualifies, fitting fails.
4. Each joint key stores its unique most frequent output symbol.
   The error count is the number of rows minus the sum of the largest
   counts in each cell. This count never decreases, so a candidate
   can be discarded as soon as it cannot beat the current best.
5. Decode the selected table on the fitting rows and cache its
   predictions as a new candidate for later tables. Even if the
   supplied labels are noisy, only the fitted predictions enter the
   history. A tie on a training row disqualifies this channel.
   An unseen or tied key during prediction, an invalid reference or
   an out-of-domain symbol causes the whole prediction to return
   `None`. Every history reference must point strictly backwards.

## Export and limits

Include the exporter with the io capability and call
`export_model(&model)` to emit a Makoto `restore` function. Compile
that function with the predictor and matching `CELLS` and `FIELDS`.
Call `restore(&mut model)` once before predicting.

The field budget favors unusual repetition patterns. It can overlook
a useful member of a large group of similar columns. Search cost can
grow cubically with the number of channels. Allow native stack space
for 96 u64 values and counts per field plus
`(32 * SOURCES + 17) * TRAIN_ROWS` bytes of cached symbols and other
working arrays. Each table has its own parameters but the base, order,
three-channel limit and error cutoffs are fixed. Earlier decisions
are never revisited. Their mistakes can propagate across the word.
