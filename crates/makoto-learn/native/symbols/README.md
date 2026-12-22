# Joint assignment of categorical inputs

[Fit](fit.mkt) · [Predict](predict.mkt) · [Export](export.mkt)

Fit a u32 response from complete rows of unsigned u64 values. The
learner treats each observation as a value in a 16-symbol alphabet.
It uses arithmetic division and remainder. A symbol's numeric order
has no effect on assignment scores or on the learned table entries.

## Interface

Supply `usize` constants `FIELDS` and `TRAIN_ROWS`, a row reader
`training_row(i: usize, layout: u8) -> [u64; FIELDS]` and a parallel
`[u32; TRAIN_ROWS]` array of labels. Include the prediction and
fitting sources in the same Makoto module.

```mkt
let mut model = empty_model();
let report = fit_report(&mut model, &labels, count, layout);
if !model.ready { return None; }
predict(&model, &row)
```

The reader is called once for each index in the fitting prefix.
Use the same field order for prediction. At least three columns and
one example are required. A failed refit clears readiness. `fit`
returns readiness alone. `fit_report` returns the number of columns,
the winning assignment score and the number of incorrect or missing
whole-word predictions on the supplied rows. `model.used` counts
occupied keys, including `model.ties` with ambiguous answers.

For deployment include the export fragment during training. Call
`export_model(&model)` with the io effect. Compile the emitted
`restore` function alongside the predictor with the same `FIELDS`.
Initialize an empty model and call `restore(&mut model)` once.
Prediction needs no training examples.

## Representation

Three distinct fields contribute one symbol each at every output
place. Each field can use its lower or upper eight hexadecimal
digits. Two roles advance through those eight places from least to
most significant. The third presents the first digit of its chosen
half at every place. The two advancing roles are interchangeable.
All positions use one learned table of 4,096 possible triples.

## Assignment

For every field, both halves and both kinds of role, accumulate a
16 by 16 contingency table over all N = 8 × count observations.
Let C(x,y) count input symbol x paired with response symbol y.
Let A(x) and B(y) be the marginal totals. The score is

```
sum over x,y of abs(N * C(x,y) - A(x) * B(y))
```

This is twice the total variation distance between the observed joint
distribution and the product of its marginals, scaled by N². The
objective is the sum of the three role scores. Every candidate
receives the same treatment, with no shortlist or complexity cost.

Dynamic programming computes the exact maximum of this additive
objective. A prefix has six states given by zero to two advancing
roles and zero to one repeating role already filled. At a new field
each state considers leaving it unused, using it as a stream, or
using it as the repeated symbol. Both halves extend the same previous
prefix. The field therefore occupies at most one role. These choices
exhaust all assignments on the longer prefix, and future scores depend
only on the open roles. The final state fills all three roles. There
are no irrevocable local choices, search budgets or pruning passes.
Equal scores keep the first assignment encountered.

## Fitting the lookup table

For the selected assignment count all 16 possible responses at each
triple. The most frequent response at each key minimizes symbol errors
for that assignment. A missing key stores 16 and a tied maximum stores
17. Either causes the predictor to return `None` for the complete
word. The other symbols are reassembled by multiplication and addition.

The optimum concerns the stated assignment score. It need not minimize
whole-word error. A dependence visible only when several fields are
combined can have zero individual scores. The model also assumes
aligned places, two advancing columns, one repeating symbol and one
shared response table. It cannot express arbitrary carries or location-
dependent mappings. Sparse data and conflicting labels can lead to
abstentions.

The main stack allocations are the input cache of
`8 * FIELDS * TRAIN_ROWS` bytes and the 256 KiB histogram. Counts above
200 million are rejected to keep six times the squared observation
count within u64. The compiler and available stack impose smaller
practical array limits.
