# Periodic decision trees for complete records

Train a u32 response from finite examples with anonymous u64 fields.
Each output position learns its own tree of arithmetic tests. Different
positions can choose unrelated fields, scales, routings and depths.
The model has no fixed number of operands or shared Boolean operation.

## Interface

Include [predict.mkt](predict.mkt) and [fit.mkt](fit.mkt) with positive
`usize` constants `FIELDS` and `TRAIN_ROWS` and a repeatable reader
`training_row(i: usize, layout: u8) -> [u64; FIELDS]`. Supply one
`[u32; TRAIN_ROWS]` label array. Only the first `count` rows and labels
participate. The reader interprets `layout`.

```mkt
let mut model = empty_model();
let report = fit_report(&mut model, &labels, count, layout);
if !model.ready { return None; }
predict(&model, &row)
```

`fit` takes the same arguments and returns readiness. An empty or invalid
fit clears readiness. A ready model can make mistakes. The report gives
the number of fields read, number of field and scale histograms examined
(`tried`), maximum path length in edges (`depth`) and number of incorrect
complete supplied words (`errors`). `model.used` counts all nodes including
leaves. These diagnostics describe the initial fit.

For export, include [export.mkt](export.mkt) and call
`export_model(&model)` with the `io` effect. It writes a Makoto
`restore` function for a ready model. For inference include that
function, the same constants and `predict.mkt`. Call
`restore(&mut model)` once, then `predict(&model, &row)` with the
same field encoding. An unready model returns `None`.

## Training

The learner caches the full u64 value of every scalar. For each field it
tries scales from the largest power of two at or below the observed maximum
down to one. A zero column still has scale one. Larger scales are constant
on the sample. The arithmetic category is

```text
floor(value / scale) mod 12
```

This uses the entire unsigned value without a low-word conversion, mask,
rotation or inversion. Twelve is a chosen period. It supports cycles
of length two, three, four and six as well as twelve. The method can
learn tests equivalent to individual bit decisions. Both this period and
the power-of-two scale grid are inductive biases.

At a node, count positives and negatives for each occupied category.
Order the categories by their fraction of positives using cross products
and break ties by category number. Test each cut in that order. Each
side gets a child that can split again on any field, including the same
one at a different scale. A split must lower the following cost.

```text
L(p, q) = (p+q) log2(p+q) - p log2(p) - q log2(q)
leaf    = L(positives, negatives)
split   = L(left) + L(right) + log2(FIELDS) + log2(rows here)
          + occupied categories - 2
```

The zero term is zero. Logs use fixed-point arithmetic with 12 fractional
bits. The penalty discourages spurious splits when many fields compete.
A leaf wins ties, then earlier fields, larger scales and earlier cuts.
Search can stop when even two pure children and the minimum penalty
cannot improve the current choice. All counts are independent of row
order. A change in column order can resolve a tie differently.

Leaves predict the more frequent bit with zero on ties. Route 2 denotes
an unseen category and uses the current node's majority. Predictions
concatenate the 32 decisions from most to least significant. The learner
can miss a joint dependency when the first split shows too little gain.

## Optional passes

- [complete.mkt](complete.mkt) supplies `complete_periods(&mut model)`.
  It finds the shortest divisor of twelve whose repeated routes agree
  with every occupied category in a node. It fills only empty entries
  that share a class with a known route. It returns a count of entries
  filled, including entries that may be unreachable. This extrapolates
  observed periodicity and can produce wrong answers on new data.
- [refine.mkt](refine.mkt) supplies
  `refine(&mut model, &labels, count, layout)`. Use the same fitting
  prefix and encoding. It measures the number of differing positions
  in each predicted and supplied word, then splits the histogram into
  two nonempty groups to minimize within-group squared deviations.
  Scores use 12 fractional bits and ties favor the lower cut. The
  second fit rebuilds all trees using the closer group. All input
  extrema still come from the original prefix. No error rate or spacing
  is supplied. This can discard valid difficult cases. The return value
  gives the largest distance retained, the number retained and whether
  a new fit replaced the model. A flat histogram with one occupied
  distance, invalid input or more than 1,048,576 rows skips this step.
  Check readiness again after a refit.

Neither pass runs automatically. Both modify the model in place and need
no validation labels. Export after applying any desired passes.

## Resources

Each split separates two nonempty groups. With n fitting rows, a tree
therefore uses at most 2n−1 nodes and has depth at most n−1. Storage
reserves that many nodes per output for `TRAIN_ROWS`. The stack also
holds approximately `8 * FIELDS * (TRAIN_ROWS + 1)` bytes for the column
cache and linear scratch space. Use a stack large enough for the model,
caller and cache. Fitting requires fewer than 2³¹ examples and fields
for the count arithmetic. Actual memory and runtime can bind much sooner.
The optional second pass has a smaller row limit to keep squared totals
within u64.
