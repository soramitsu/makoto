# Categorical rule lists from finite examples

[Fit](fit.mkt) · [Predict](predict.mkt) · [Export](export.mkt)

Learn a u32 response from complete rows of u64 scalars in native Makoto.
Each output bit has an ordered list of rules. A rule reads one input
category and answers zero, answers one, defers to the next rule or
abstains. The first decision wins. The model learns the input column,
position, category grouping and rule order separately for each bit.

## Use

Combine the prediction and fitting fragments with a deterministic
`training_row(index: usize, layout: u8) -> [u64; FIELDS]`, a matching
`[u32; TRAIN_ROWS]` label array and four positive usize constants.

| Constant | Capacity |
| --- | --- |
| `FIELDS` | Number of scalars in a complete row |
| `TRAIN_ROWS` | Rows in the supplied table |
| `PROBES` | Observed four-bit positions across all columns, at most 16 per column |
| `RULES` | Total rules across 32 lists, including 32 final defaults |

```makoto
let mut model = empty_model();
let report = fit_report(&mut model, &labels, count, layout);
if !model.ready { return false; }
let answer = predict(&model, &row);
```

Use 1 to 65,535 examples within the table capacity. The fitter reads
all rows in the specified prefix. It passes `layout` straight to the
row provider. `fit` takes the same arguments and returns readiness.
Insufficient capacity or an invalid count invalidates the model.
Allocate stack space for the trace bank, roughly `PROBES * TRAIN_ROWS`
bytes plus metadata, temporary records and model storage.

The report gives field and probe counts, accepted rounds, maximum list
length including the default, and the count of training words with
any mistake or abstention. A ready model can have training errors.
Prediction returns `None` for an unready model, an unobserved category
at a reached rule, or a tied default. Untested positions are ignored,
including high positions that were always zero during fitting.

For deployment, include the export fragment and call
`export_model(&model)` with io capability. Compile the printed
`restore` function alongside the predictor and matching `FIELDS` and
`RULES`. Initialize an empty model and call `restore(&mut model)` once.
List ends are exclusive, ordered from the most significant output bit.
Scale zero denotes a default. The low decimal digit of each serialized
action table describes category zero. Codes 0 and 1 answer, 2 defers
and 3 abstains.

## Fitting

1. Store the low nibble of every scalar and each subsequent nibble up
   through its observed maximum. Even an all-zero column contributes
   a probe. Each probe stores one category per example, with 16 possible
   categories. Every field remains eligible throughout the search.
2. For one output bit, begin with all rows. Each probe partitions the
   pending rows into categories. For total weight N and positive weight
   Y, use impurity `Y * (N - Y) / N`, zero for empty groups, calculated
   at 4,096 units of precision. Choose the greatest reduction in impurity
   after a penalty of `(ceil(log2(P)) + s - 1) / 2` full-weight examples,
   where P counts all probes and s counts occupied categories. Ties
   favor earlier probes. If no improvement remains, append a weighted
   majority default.
3. Order the winning probe's observed categories by their positive
   fraction. Evaluate every cut and minimize combined impurity.
   Give the side with the lower error rate its weighted majority answer.
   Pass the other rows to the next rule. Each split removes at least one
   pending example. There is no separate list depth parameter.
4. Work backwards through the list. For each category that received
   an immediate answer, try the remaining rules on the training rows
   that stopped there. Defer only if the suffix can answer every one
   of those rows and strictly reduces weighted errors.
5. Refit all lists together with updated row weights. For m incorrect or
   unknown positions in a word, use
   `w(m) = 1 + floor(255 * (256 - m*m)^2 / 65536)` for m below 16 and
   1 otherwise. Initial weight is 256. The loss for one record is the
   sum of `w(j)` over `0 <= j < m`. Accept only a strict reduction in
   total loss. Stop at zero errors or the first non-improving fit.
   Since integer loss is at most `count * 32 * 256`, the loop bound
   covers every possible improvement and one unsuccessful attempt.
   Every example keeps positive weight. No rows or probes are sampled.

## Assumptions and controls

This is greedy induction with fixed four-bit input groups, per-bit output
lists, majority decisions and a shared robust record loss. It can miss
useful interactions when no single probe improves the score. It makes
no guarantee of exact recovery or accurate extrapolation.

`fit_options` takes an extra `Policy`. The default enables every option.
Disable `reweight` for a single pass, `revise` to keep early decisions
fixed or `adjust` to charge a flat `7 * ceil(log2(P)) / 8` penalty.
Disabling `gentle` selects the earlier weight
`1 + floor(1020 / (m + 2)^2)` and loss `floor(4096 * m / (m + 2))`.
