# Additive multiclass votes for finite records

[Fit](fit.mkt) · [Predict](predict.mkt) · [Export](export.mkt)

This native Makoto learner maps a complete record of unsigned scalars
to a u32. Each of sixteen four-class classifiers learns separate
integer scores. Scores can combine evidence from different scalar
columns and widely separated parts of the same column. The classifier
receives categorical observations and class labels. It has no prescribed
correspondence between input and answer positions.

## Binding the examples

Supply a deterministic `training_row(i: usize, layout: u8) -> [u64; FIELDS]`
and a label array of type `[u32; TRAIN_ROWS]`. Use positive usize
constants `FIELDS`, `TRAIN_ROWS`, `CANDIDATES`, `SCREEN`, `TERMS` and
`EPOCHS`. Include the predictor, fitter and optionally the exporter.

```makoto
let mut model = empty_model();
let ok = fit(&mut model, &labels, count, layout);
if !ok { return false; }
let answer = predict(&model, &row);
```

Only rows and labels with indices below `count` are used. Prediction
uses the same column order as fitting. A failed fit invalidates the
model. A tie for first place in any classifier gives `None`.
For diagnostics, `fit_report` takes the same arguments and returns the
candidate count, number of completed classifiers and status. Status
0 indicates success, 1 an invalid request or insufficient storage,
2 failed feature selection and 3 the epoch limit.

## How it works

The input codec takes four-valued symbols at scales 1, 4, 16 and so
on through the observed range of each u64. The output codec pairs
places sixteen apart. In classifier j the label is the sum of bit j
and twice bit j+16. Thus even a copy of a wide scalar generally needs
evidence from two input symbols for one classifier. Both codecs use
only arithmetic. The scale and column of a candidate serve as its
address when reading records.

For each classifier separately, rank all input symbols by how much
they reduce class impurity. Retain up to `SCREEN` symbols. Greedily add
the one which most improves purity after grouping by the current
selection. A group's contribution is the sum of its four squared class
counts divided by its size, rounded down in units of 1/65,536.
Stop when every group has a single class. A lack of progress fails
the fit. Then try merging categories within each selected symbol in
increasing order, keeping a merge when all groups remain consistent.

Train a multiclass perceptron from zero. For each example, add an
intercept and the score vectors of the observed categories. On a
mistake or tie, raise the true class and lower its strongest rival by
one in the intercept and each contributing vector. Categories merged
during fitting receive identical updates. Accept only after a complete
pass with every true class strictly ahead.

`export_model(&model)` uses the io capability to write a Makoto
`restore` function. Include that function with the predictor and
constants `FIELDS` and `TERMS`. Call `restore(&mut model)` once on an
empty model. Each classifier has its own weights and intercept.
Inference only adds scores, selects winners and reconstructs the word.
No training rows or joint combinations are stored.

## Limits

The two encodings, marginal screening, greedy selection, merging and
additive class scores are inductive biases. Useful inputs with weak
marginal effects can be lost. Pooling can hide distinctions absent
from the examples. A nonseparable rule can fail even with complete
data. Finite agreement establishes no guarantee on new records.

`CANDIDATES` bounds the total number of input symbols. The fitter stores
one byte per candidate per training row on the stack, plus metadata
and scratch space. `TERMS` bounds the total selected symbols across
all classifiers. `EPOCHS` bounds the passes per classifier, including
the final pass without mistakes. Choose sizes suitable for the stack
and keep counts and weighted sums within the integer range.
