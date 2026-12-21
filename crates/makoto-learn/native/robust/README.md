# Robust regression on complete records

[Fit](fit.mkt) · [Predict](predict.mkt) · [Export](export.mkt)

Fit one numerical u32 answer per row of u64 scalars. The model uses
integer arithmetic on field values and whole responses. There is no
storage inspection, output decomposition or rule that requires every
observation to agree. A fit may fail or make errors on future inputs.

## Binding a table

Include the predictor and fitter in the same module. Supply a repeatable
`training_row(index: usize, layout: u8) -> [u64; FIELDS]` and a
`[u32; TRAIN_ROWS]` label array. Use positive usize constants for
`FIELDS`, `TRAIN_ROWS`, `KEEP`, `TOP_BASE`, `TERMS` and `PASSES`.

```makoto
let mut model = empty_model();
let report = fit_report(&mut model, &labels, count, layout);
if !model.ready { return false; }
let answer = predict(&model, &row);
```

Only the first `count` rows and labels enter fitting. `fit` has the
same arguments and returns just the success flag. A failed refit
invalidates the predictor. In the report, `screened` counts retained
fields, `tried` counts designs evaluated, `matches` counts exact
training answers, and `support` counts coefficients that received
at least one proposal in the best design.

Include the exporter to emit `restore` with the io capability. For
inference use the predictor, matching `FIELDS`, `KEEP`, `TOP_BASE`
and `TERMS`, and the generated function. Call `restore(&mut model)`
on an empty model once. Prediction returns `None` for an invalid fit,
an unsupported context value or a total outside the u32 range.

## How the fit works

1. Score every field by squared covariance with the full label divided
   by input variance, ignoring common scale factors. For this screen
   alone, divide the field by one plus its maximum divided by 1,000
   using integer division. Ignore zero variance. Retain up to `KEEP`
   highest scores and use the original values in subsequent steps.
2. Try the intercept and all subsets of the retained fields in bases
   3 through `TOP_BASE`, skipping designs larger than `TERMS`. The
   subset counter encodes membership only. For a base b, fields whose
   observed maximum is below b repeat their whole value at every
   place. Take successive remainders and quotients by b for other
   fields. Stop when the quotients all reach zero.
3. Each row produces one histogram H. At place j, use the tuple of
   current input values as key k and add b^j to H[k]. Combine all
   occurrences of each key. The prediction is the signed sum of
   H[k] times w[k] across keys. A coefficient may be negative or
   larger than b, so the total can carry across places.
4. Start weights at zero. For each row, the key p at the highest place
   has the largest mass. Subtract all other weighted terms from the
   whole response and divide by H[p]. Round to the nearest integer
   with ties away from zero and clamp to ±4,294,967,295. This gives
   one proposal for w[p] per row. Simultaneously replace each weight
   with the lower median of its proposals. Weights without proposals
   stay zero. Stop when weights stabilize, all answers match or
   `PASSES` updates have run.
5. Among all designs and passes, keep the most exact whole responses.
   Break ties by fewer coefficients and then encounter order. Require
   strictly more than half the training answers to match.

## Limits

Use at most 2,048 fitting rows, `KEEP` up to 12 and `TOP_BASE` from
3 to 255. The histogram needs at most 41 occupied places for a u64.
Fitting stores one histogram per row, with `TERMS` u128 masses each.
Allow adequate stack space for these arrays. Subset search grows
exponentially with the number of retained fields.

The screen can miss useful fields with weak marginal association.
The model assumes aligned input places and reuses coefficients across
scales. Median updates can be unreliable when proposals are scarce,
biased or coordinated. They need not converge to the best model. A
strict majority gives no statistical confidence guarantee.
