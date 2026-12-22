# Joint tables for numerical records

[Fit](fit.mkt) · [Predict](predict.mkt) · [Export](export.mkt)

Learn a function from rows of u64 scalars to u32 answers. Each of
sixteen four-valued output symbols gets an independent set of input
coordinates and its own table of answers. A tuple can be useful
even if all its individual fields and pairs are uninformative.

## Binding a finite table

Provide positive usize constants `FIELDS`, `TRAIN_ROWS`, `CHANNELS`
and `CELLS`, a repeatable
`training_row(index: usize, layout: u8) -> [u64; FIELDS]` and an
aligned `[u32; TRAIN_ROWS]` array. Include the predictor and fitter
in the same module. Only rows and labels in the first `count` entries
are used. The count must be between one and 65,535 and fit the table.

```makoto
let mut model = empty_model();
let report = fit_report(&mut model, &labels, count, layout);
if !model.ready { return false; }
let answer = predict(&model, &row);
```

`fit` takes the same arguments and returns the success flag alone.
A failed refit invalidates the model. In a report, `fields` counts
retained columns, `channels` counts candidate input positions,
`tried` counts tuple evaluations across output positions, and
`solved` counts accepted tables. The `errors` total is the sum of
minimum training disagreements across those tables. A tied cell
counts as though a single most frequent symbol had been chosen.
Prediction abstains on that cell. Measure whole answers separately.

## Input budget

The fitter collects minima and maxima for every field before reading
any labels. It ignores constant columns and groups the others by
the number of base-four positions needed for their observed maximum.
It takes the least populous groups first, preferring shorter fields
on ties. If just part of a group fits, select evenly spaced columns
in their existing order. Each chosen field gets all its positions.
One entry of `CHANNELS` is reserved for the constant input.

A channel at scale s reads `(value / s) % 4`. Its table dimension
is one plus the largest symbol observed there. An all-zero channel
uses no search work. The storage for these input symbols includes
`CHANNELS * TRAIN_ROWS` bytes. Allow enough native stack space for
the input bank and the other local arrays.

## Joint search and inference

For each output symbol, search the constant, individual channels,
pairs and triples in order of increasing tuple length. Channels are
ordered by dimension. Skip tuples whose dimension product exceeds
`CELLS`. No single channel has to predict the answer to enter a
pair or triple. Input scales may differ from one another and from
the output scale. Multiple channels can come from one field.

For each joint key, count the four possible answers. The number of
examples minus the sum of the largest counts in the cells is the
minimum number of errors for that tuple. This count can only rise
as rows arrive. Stop scoring a candidate when it cannot improve on
the best so far. Accept at most one error in eight overall and at
most twelve errors in the first 96 rows. Keep the first minimum and
stop at zero errors. If no tuple qualifies for an output symbol,
the whole fit fails.

Each cell stores its unique most frequent answer. Empty cells and
ties store 4, which signals abstention. `predict` returns `None` for
any undecided cell, out-of-domain symbol or invalid fit. Otherwise
it assembles the sixteen symbols into one u32. There is no parameter
sharing between tables. For deployment include the exporter with
the io capability and call `export_model(&model)`. Compile the emitted
`restore` function with the predictor and matching `FIELDS` and
`CELLS`. Restore once on an empty model before inference.

## Limits

The budget can omit an important field in a populous group.
Reordering fields can change that sample. The fixed quaternary
encoding, tuple and cell limits, error thresholds and preference
for a short tuple restrict what can be learned. Concentrated noise
in the first rows can eliminate a good tuple. A rare or absent
combination can cause a wrong answer or an abstention on new data.
