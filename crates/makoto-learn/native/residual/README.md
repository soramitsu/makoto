# Whole-word residual learning

[Fit](fit.mkt) · [Predict](predict.mkt) · [Export](export.mkt)

Learn one u32 prediction per complete record. The saved function
starts with a whole number and adds a signed amount for each condition
that holds. Many terms can fire together. It stores no responses by
input key and has no classifier for individual output positions.

## Binding a finite sample

Supply positive usize constants `FIELDS`, `TRAIN_ROWS`, `SIGNALS`,
`TERMS`, `TESTS` and `SUPPORT`. Provide a deterministic
`training_row(index: usize, layout: u8) -> [u64; FIELDS]` and a
`[u32; TRAIN_ROWS]` array of observed responses. Include the
predictor and fitter in the same module.

```makoto
let mut model = empty_model();
let report = fit_report(&mut model, &labels, count, layout);
if !model.ready { return false; }
let answer = predict(&model, &row);
```

Only the first `count` examples enter fitting. The simpler `fit`
function takes the same arguments and returns the success flag.
A call to `fit_options` with a final `false` argument disables the
predicate deletion step for comparison.
A failed refit invalidates the predictor. Status 0 means every
training residual is zero. Status 1 means no eligible group could be
isolated. Status 2 covers invalid inputs and resource limits. The report
counts stored input signals, initial exact hits and remaining errors.

## Fitting signed corrections

1. Count exact whole-label matches for zero and each input column
   converted to u32. Keep the first maximum. If none match a single
   example and three examples are available, try a wrapping sum of
   two columns. The first pair that matches the first three labels
   supplies a starting point. If none matches, start at zero. Every
   observation still participates in the residual calculation.
2. For every scalar collect numerical tests of the form
   `(value / scale) % 2 == 1` at powers of two. An always-zero
   coordinate needs no storage. No width, field type or marginal
   score excludes columns from this scan. Record the tests' outcomes
   over the sample in packed traces.
3. Subtract the current prediction from each label. Pick the sign of
   the largest absolute error and sort the signed residuals from
   largest to smallest in that direction. Consider prefixes of at
   least `SUPPORT` positive magnitudes, keeping equal values together.
4. For each input test find the longest prefix on which its value is
   constant. Visit prefixes from longest to shortest, adding such
   tests to the conjunction when they exclude an outsider. When the
   surviving records equal the prefix exactly, that group qualifies
   for a correction. No separate limit is imposed on its arity.
5. A group of equal errors proposes the corresponding signed amount.
   Otherwise, consider the integers above the next smaller magnitude
   and at most the smallest magnitude within the group. Use zero as
   the lower endpoint if needed. Choose the integer in that interval
   divisible by the largest power of two. This
   favors round binary weights and prevents overshooting any example
   in the group. Choose the largest decrease in total absolute error,
   breaking ties in favor of a larger group.
6. Delete any predicate whose removal leaves the selected rows
   unchanged. Count how many predicates reject each example and
   update those counts after every deletion. Apply the signed
   correction to the selected records and repeat until exact or
   stalled.

## Inference and limits

The exporter needs the io capability. `export_model(&model)` writes
a Makoto `restore` function. Combine the emitted code with the
predictor and matching `FIELDS`, `TERMS` and `TESTS`. Call
`restore(&mut model)` on an empty model before prediction. The
`FIELDS` sentinel means a missing baseline operand. The final signed
sum is checked against the u32 range. Failed fits, invalid models
and out-of-range totals yield `None`.

`SIGNALS` bounds the number of input traces. Each uses one byte per
eight rows plus metadata. The temporary index uses 64 entries per
field. Allow sufficient stack space. `TERMS` bounds the number of
signed corrections and `TESTS` bounds the total number of predicates
across them. Exhaustion fails the fit. Inference uses neither traces
nor sample labels.

This method assumes a useful starting value and that successive
extreme errors can be isolated by conjunctions of binary input tests.
It is greedy. An accidental common attribute can enter the model.
Small groups, noisy labels and interactions requiring a different
ordering may defeat the search. Zero training error gives no
guarantee on an unseen object.
