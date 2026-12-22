# Growing trees for finite numerical records

[Training](fit.mkt) · [Inference](predict.mkt) · [Model export](export.mkt)

Fit a u32 response to a finite sample of records of u64 values. Each
output digit gets its own regression tree. Paths can read any field at
any input scale in the candidate base. The search has no field shortlist,
path length parameter or table indexed by combinations of input values.

## Binding the sample

Provide positive usize constants `FIELDS`, `TRAIN_ROWS`, `SIGNALS` and
`MAX_BASE`, a repeatable `training_row(index: usize, layout: u8) -> [u64; FIELDS]`
and a parallel array of u32 labels. Include the predictor and training
source in a single module. The fitter uses only the first `count` rows.

```makoto
let mut model = empty_model();
let report = fit_report(&mut model, &labels, count, layout);
if !model.ready { return false; }
let answer = predict(&model, &row);
```

`fit` has the same arguments and returns the success flag alone. A
failed refit invalidates the previous model. Report status 0 means
accepted, 1 means no base met the training criterion, and 2 means an
invalid request or insufficient storage. The report records the test
count, longest path, lookahead split count (`extra`) and number of
distinct rows with a wrong digit in the last attempted fit. Rejection
can precede the final output digit. Call `fit_options` with a final
`false` argument to disable the second pass.

## Fitting

1. Try integer bases from two through `MAX_BASE` in order. For each,
   read every field and allocate the low place even for all-zero
   columns. Generate threshold tests on each place through the largest
   observed value. A test takes the digit `(value / scale) % base`
   and compares it to a positive cut. Higher places beyond the observed
   maximum and unreachable top-place cuts cannot split training rows.
   No field names, widths or associations with the answer are supplied.
2. Grow one tree for each digit through the largest observed answer,
   starting with the least significant. At a mixed node, score every
   test on the rows reaching it. The gain is the sum of the two child
   scores minus the parent score. Each score is the squared sum of
   target digits divided by the number of rows, with 16 fractional
   bits. This gain measures the reduction in squared error before
   rounding leaf predictions.
3. Let L be the ceiling of log base two, T the number of tests, n the
   number of rows at the node, and b the candidate base. Require gain
   strictly above `max(0, 2 L(T) - L(n)) * (b - 1)^2 / 4`.
   This heuristic penalizes a large search on a small sample. Choose
   the largest qualifying gain, breaking ties in scan order. Partition
   the row indices and add two children. Otherwise emit the nearest
   integer to the mean, rounding halves up.
4. A row with any wrong digit already disagrees on the word. Reject a
   base as soon as more than a quarter of the fitting rows disagree.
   Stop at the first complete model with at least 75% word agreement.
   This is a training criterion. Evaluate unseen examples separately.
5. If no base qualifies, retry the same bases with lookahead. At a
   mixed node where no single split qualifies, score pairs of tests
   on different places of the same field. Consider every field and
   require all four branches to have observations. The joint gain
   must exceed three times the penalty for a single split, accounting
   for a parent split and two child splits. Commit only the first test
   of the best pair. Each child starts a fresh search over all fields.
   This can repeat at any depth. It can still miss an interaction
   spanning several fields with no useful first split.

Each child receives at least one row. A tree for n rows can therefore
have at most n leaves, n−1 splits and depth n−1. During fitting the node
array covers the full `2 * TRAIN_ROWS - 1` bound. No smaller cap on
input dependencies is imposed. The model has up to 32 trees because
a u32 has at most 32 positions for any supported base.

## Working storage

Every test has a packed trace of one predicate result per training
row. When there are more than 256 tests, compute counts and sums for
subsets of each eight-row block once per node. Indexing those temporary
sums by the trace bytes scores all tests. Small banks use a direct
row loop. The 256 possible byte patterns describe subsets of training
rows. Lookahead also uses a byte intersection index to count examples
passing both tests. These caches store no predictions for joint inputs
and disappear after fitting.

Choose `MAX_BASE` between 2 and 255. Allow `SIGNALS` entries for all
thresholds encountered at each attempted base. Each entry has a split
description and one byte per eight examples. Exhaustion returns status
2 without fitting a truncated feature set. Makoto array lengths limit
`SIGNALS` to 65,535 and `2 * TRAIN_ROWS` to 65,535. Native stack space
can impose lower limits. Use a positive count within the sample.

## Deployment

Include the exporter with the io capability. Call `export_model(&model)`
for a ready model and `export_tree_capacity(tree_capacity(&model, 0))`
to emit the required `TREE_NODES` constant. For several models pass
the running maximum as the second argument of `tree_capacity` and emit
the constant once. Give each restore function a distinct name.
Compile the generated constant and function with `FIELDS` and the
predictor. Initialize with `empty_model()` then `restore(&mut model)`.

The decoder walks forward through threshold tests, accumulating digits
from high to low. It returns `None` on failed fits, invalid traversals
and overflow. A novel combination can reach a leaf and yield an
incorrect word. Greedy splitting can miss interactions with no useful
first split. The bases, numerical digit representation, separate trees,
squared-error score, penalty and acceptance threshold are assumptions.
