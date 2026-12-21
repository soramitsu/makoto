# Soft-margin classification of complete records

[Fit](fit.mkt) · [Predict](predict.mkt) · [Export](export.mkt)

Fit a u32 response to records of unsigned scalars. Each output position
gets an affine score. Training can use errors and coefficients across
the whole word to revise the scores once. Prediction computes the
scores directly. It needs neither example rows nor a search procedure.

## Interface

Combine the prediction and fitting sources with positive usize constants
`FIELDS` and `TRAIN_ROWS`, a parallel array of u32 labels and a
deterministic `training_row(i: usize, layout: u8) -> [u64; FIELDS]`.

```makoto
let mut model = empty_model();
let report = fit_report(&mut model, &labels, count, layout);
if !model.ready { return false; }
let answer = predict(&model, &row);
```

Only indices below `count` are read. The fitter requests every scalar
of every row once and forwards the layout to the row provider. Use
the same layout for inference. Supply 1 to 65,536 rows within the array
capacity. Failed refits clear readiness. `fit` takes the same arguments
and returns readiness. A ready model can make mistakes.

| Quantity | Meaning |
| --- | --- |
| `report.fields` | Complete input width |
| `report.tried` | Directions scored across all positions and passes, including rejected refits |
| `report.width` | Largest number of retained directions in any one score of the chosen pass |
| `report.errors` | Wrong whole words on the supplied prefix after quantization |
| `model.used` | Total nonzero coefficients excluding intercepts |

For deployment add [export.mkt](export.mkt) and call
`export_model(&model)` with io capability. Compile its output with
the same constants and [predict.mkt](predict.mkt). Call
`restore(&mut model)` once on an empty model. The 32 exclusive end
offsets delimit coefficient slices from the high output position to
the low one. Zero scores produce a zero bit. An unready model,
out-of-bounds field or invalid slice gives `None`.

## Estimation

1. The fitter transposes the prefix into packed planes. For every
   scalar it considers each varying storage position and every product
   of two different varying positions in that scalar. A position gives
   +1 when clear and −1 when set. A product gives +1 on even parity
   and −1 on odd parity. These are first- and second-order Walsh
   characters. Packed XOR computes products during screening.
2. For each nonconstant output, let `n` be the row count, `o` the
   number of odd signs, `p` the number of positive labels and `j`
   the number of rows with both. Score each character by
   `abs(n*j - o*p)` times the field gain, initially 256. This is
   proportional to absolute centered association. Keep up to
   `ceil(sqrt(n))` positive scores in descending order. Earlier
   candidates win ties. All weights are learned after screening.
3. Include a constant coordinate and fit a soft-margin linear SVM
   for each output. Its objective is half the squared weight norm
   plus the sum of `C_i * max(0, 1 - y_i * score_i)`, where labels
   are ±1. The intercept participates in the norm. All initial
   `C_i` are 1. Starting from zero, cycle over rows. Add
   `(1 - y_i * score_i) / (1 + width)` to dual coordinate i, clip
   to `[0, C_i]` and update all primal coefficients by the change
   times the signed example. A constant target uses a unit intercept
   of the matching sign. Stop at a sweep without updates or after
   128 sweeps. The solver uses 16 fractional bits and rounds to eight
   for deployment. Discard zero coefficients.
4. If any whole words are wrong, refit from scratch. A row with
   `m` wrong positions gets `C_i = 1 / (1 + m)^2` rounded to the
   solver precision. The same value applies to all 32 scores. For a
   field with summed squared exported integer weights `E` across
   those scores, use gain `512 - floor(256 * 65536 / (65536 + E))`.
   This increases the rank of features in fields with substantial
   learned weight by at most a factor of two. Every field remains
   eligible. Keep the refit only if it makes fewer whole-word mistakes
   on the supplied prefix.

`fit_options` accepts two extra booleans. Disable `refine` to keep the
first pass. Enable it with `share` false to adjust row costs alone.

## Limits

The representation assumes signed storage coordinates and within-field
pair products. The fitted boundary can combine several fields, but a
pure cross-field parity can lack both a useful marginal signal and a
linear separator in this basis. The screen can omit weak signals.
The sweep limit and rounding make the optimizer approximate.
Reweighting favors errors spread across fewer records and assumes
that useful fields can recur across positions.

The input cache stores 64 planes of `ceil(TRAIN_ROWS / 64)` words
per field, plus one change mask. The scratch basis holds up to
`TRAIN_ROWS` packed directions and the model reserves space for
`32 * TRAIN_ROWS` terms. Allocate stack space for the cache, two models,
the basis and record construction. The 5,444-field, 1,024-row study
used a 65,520 KiB stack. Large array capacities can exhaust memory
well before the row-count check.
