# Learning a preference over splits

[Record transposition](bank.mkt) · [Learning scores](policy.mkt) · [Resolution selection and fitting](fit.mkt)

This native Makoto module learns a table for ranking candidate tests.
It uses only fixed records with u32 labels. It retains a prior at the
level of representation, loss and transfer. It can learn different
rankings within that framework.

## Data binding

Define positive usize constants `FIELDS`, `TRAIN_ROWS`, `BATCH` and
`INPUT_LIMIT`. Provide `training_row(i: usize, layout: u8) -> [u64; FIELDS]`
for reproducible whole inputs. Include the frozen model format in
`native/certified/predict.mkt`. Exporting requires
`native/certified/export.mkt`. Neither fragment has a label provider.
The Kitten replay bundles both fragments with the learner.

Load `BATCH` examples for calibration. The first `cut` supply branch
frequencies. The rest supply feedback. Restrict the output positions
available to the policy using a mask. Check each boolean result.

```makoto
let blank = Column { col: 0, bit: 0, rows: empty_bits() };
let mut bank = Bank { size: 0, start: 0, count: 0, columns: [blank; INPUT_LIMIT] };
let mut policy = empty_policy(1);
let mut trace = Trace { forward: [0; MAX_STEPS], backward: [0; MAX_STEPS], last: 0 };
let loaded = load_bank(&mut bank, start, BATCH, layout);
if !loaded { return false; }
let ok = refine(&mut policy, &mut trace, &mut bank, &labels, cut, mask, layout);
if !ok { return false; }
```

Use a new block to fit with the frozen policy. The layout of any
subsequent query must match the layout of the fit. The learned policy
does not retain a layout or any column IDs. Set the final mask to
`ALL` to predict whole words.

```makoto
let ready = load_bank(&mut bank, base, n, layout);
if !ready { return false; }
let mut model = empty_model();
let fitted = fit_policy(&mut model, &policy, &bank, &labels, base, n, ALL);
if !fitted { return false; }
let word = predict(&model, &row);
```

## What the table learns

Every varying input bit supplies a candidate test. Its two coordinates
are the fractions of support labels with the current response bit set
in each branch. Round each rate to the nearest multiple of
`1 / steps` for the table address. Indexing keeps the branches in order.
There is no initial ordering among the cells. All start at 65,536.

For each test, estimate the parent and child rates from support rows
at 1/256 precision. On separate feedback rows compute the child's
squared prediction error and subtract it from the parent's. Record
the sum of these improvements for the cell, pooled over all positions,
tests and regions that visit it. Divide by the number of contributing
feedback cases and add the neutral offset. All cells with observations
can move above or below the starting score. Unvisited cells stay neutral.

Calibration processes each enabled output position in sequence. At
each mixed region it scores every varying test before choosing the
highest scoring one. The two groups of rows follow the selected
test into child regions. Calibration skips regions without feedback.
Only the numerical table is reused to choose splits in a new fit.

`refine` starts with one interval per axis, doubles the resolution,
and learns each table from scratch. It refits on the support rows
with both tie orders and counts exact masked answers on the feedback
rows. It retains the first resolution maximizing the smaller count
and stops on perfect agreement or at 64 intervals. These counts are
training diagnostics because the feedback also determined the scores.
The final fitter looks up scores without adapting them.

## Bounds and failure modes

The bank stores one bit per example per varying input bit, rounded
up to a whole u64 per block of 64 examples. Its allocation depends
on `INPUT_LIMIT` and `BATCH`. Oversized banks, missing separators and
model capacity exhaustion can prevent a fit. A failed fit clears
`model.used`. Always check the result before inference. Masked fits
write zeros outside the requested positions.

The search assumes greedy binary splits per output position. It
treats similar empirical response rates as interchangeable across
regions, even at different sample sizes. Small samples, ties,
interactions with weak marginal effects and distribution changes
can all lead to errors.
