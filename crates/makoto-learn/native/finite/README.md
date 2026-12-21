# Empirical fitting from finite records

[Fit](fit.mkt) · [Scoring](score.mkt)

This Makoto learner takes a finite array of u32 answers and a way to
read the corresponding complete records. It has no callback for
labelling new inputs, no target specification and no verification step.
A successful fit is an empirical model.

## Binding the examples

Declare positive usize constants `FIELDS` and `TRAIN_ROWS`. Provide
`training_row(i: usize, layout: u8) -> [u64; FIELDS]`. Each index must
always return the same record in the requested layout. The labels in
`answers: [u32; TRAIN_ROWS]` refer to the same indices. The layout
argument passes through unchanged.

Include the existing `native/certified/predict.mkt` model format and
`native/certified/export.mkt` writer with this directory's fit and
score files. The MK-21 archive puts all four files together. Only the
writer requires the io capability.

```makoto
let mut model = empty_model();
let ok = fit(&mut model, &answers, count, layout);
if !ok { return false; }
let correct = matches(&model, &answers, layout, count, TRAIN_ROWS);
export_model(&model);
```

Only rows with indices below `count` enter that fit. The example scores
the remaining rows by exact whole-word equality. For inference include
`FIELDS`, the prediction file and the emitted source. Restore once with
`restore(&mut model)` on an empty model, then call `predict(&model, &row)`.
Its widened u64 result reserves 2^32 for an invalid or incomplete path.

## Algorithm

The root receives all example indices in the fitting prefix and all
answer positions. Each node has a bit set of the examples reaching it.
It stores the positions where the observed answers agree. For each
remaining position, the learner separates those examples into two
classes according to that position of the answer. Within each class,
bitwise intersection and union across rows expose every input position
constant in that class.

A useful split varies in the region and stays constant in at least
one class. One child therefore has only one observed answer at the
selected output position. Ties use column order and then the lowest
eligible mask bit. Positions picking the same test share a pair of
children. One pass over the node's complete records routes examples
to its new children. No modified input is queried. Re-reading the
finite table produces no new labels.

The predictor assembles disjoint writes along active paths. Inputs may
influence multiple output positions and a position may use many inputs.
The search assumes useful single-bit splits and generalizes observed
agreement within a leaf. Noise, rare responses, spurious separators and
functions without a pure branch can cause failure or overfitting.
A missing separator or exhaustion of 8,191 nodes rejects the fit and
clears the model. Membership storage uses one bit per row per node,
rounded up to whole u64 words.
