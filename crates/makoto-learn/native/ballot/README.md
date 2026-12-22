# Voting over empirical maps in native Makoto

[Fit](fit.mkt) · [Predict](predict.mkt) · [Export](export.mkt)

Given a finite table of complete u64 records and u32 labels, learn a
collection of maps from tuples of input observations to responses.
Every stored vote comes from counts in the sample. There is no
catalogue of formulas on words. An observed key can involve many
fields, and any pattern of majority answers can occur across keys.

## Binding a table

Include the prediction and fitting fragments in one Makoto module.
Provide a repeatable `training_row(index: usize, layout: u8) -> [u64; FIELDS]`
and positive usize constants `FIELDS`, `TRAIN_ROWS`, `SIGNALS`, `AXES`
and `NODES`. Supply an array of `TRAIN_ROWS` u32 labels. The learner
uses the first `count` records and labels, with 4 ≤ count ≤ 65,535.

```makoto
let mut model = empty_model();
let report = fit_report(&mut model, &labels, count, layout);
if !model.ready { return false; }
let answer = predict(&model, &row);
```

`fit` returns readiness directly. The report counts allocated input
traces (`signals`), winning map widths summed over all response
positions (`winners`) and the largest winning width (`max_width`).
Readiness means the fit completed, irrespective of accuracy.
A failed fit clears readiness, including on a previously fitted model.

## Training

1. Scan all columns. For each, allocate a trace for every binary place
   through the highest nonzero place observed anywhere in the prefix.
   Pack eight rows per byte. The extra trace per place records joint
   presence with the next lower place of the same scalar.
2. Reserve the final floor(count / 4) rows for scoring. Process each
   of the 32 response positions separately. If the construction labels
   at this position are constant, use one unconditional map.
3. Rank every signal varying on construction rows by its association
   with the response. For a group of size n with x ones in the signal,
   p positives and c joint positives, the score is
   `floor(65536 * abs(n*c - x*p) / n)`. Empty groups score zero.
   Take the maximum of the unconditioned score and the sum across
   the two states of either adjacent place in that field, considering
   each neighbor separately. A tie follows column order then increasing
   scale. Even a score of zero remains eligible.
4. Keep the leading signal. When its two values have different strict
   majority answers, rank the rest again using the same statistic on
   the indicator of a wrong first prediction. This second ranking
   also uses only construction labels. Calling `fit_options` with
   `false` as its final argument disables the second ranking.
5. Starting with the empty tuple, add one signal at a time in order.
   Group construction records by their entire tuple and predict each
   group's strict majority. Score **only the number of correct reserved
   responses**. Ties and missing keys earn zero hits. Record every
   width with the highest score, without charging for length, storage
   or extra inputs. A plateau or a decline does not stop the search.
   A missing key stays missing after extending a tuple. Once fewer
   reserved rows have matching keys than the best score, no later
   width can tie. This is the only early pruning bound.
6. Recount the winning maps on all supplied rows, including the
   scoring rows. Store their common paths once in a prefix tree. A
   layer corresponds to a single tuple width for every record.

## Prediction and limits

Each matching winning width gets one vote unless its refitted counts
tie. An absent edge ends the path while preserving votes already cast.
A vote tie at any position, including no votes, yields `None` for the
whole word. Otherwise the 32 majorities give `Some(word)`.

With [export.mkt](export.mkt) and the io capability, `export_model`
prints a native `restore` function. For inference include only the
predictor, `FIELDS`, `AXES`, `NODES` and that exported function.
Links are one-based u16 indices with zero for absence. Vote codes
0 and 1 represent responses and 2 is silent. A serialized node is
`3 * (65536 * low + high) + vote`.

`SIGNALS` bounds the total traces, `AXES` the sum of maximum retained
widths and `NODES` the shared storage for observed prefixes, including
32 roots. Use at most 65,535 nodes. Exceeding a budget fails the fit.
The scratch arrays grow with the number of traces times the number
of records. Allow sufficient stack for the checked native build.

The inductive assumptions include binary coordinates, separate output
decisions, nearby places for ranking, a single ordering per response,
an ordered validation split and majority voting. The search compares
prefixes of that ordering. It can miss a useful interaction buried among
unrelated signals, even if a small table could express it. In a small
sample, large and irrelevant tuples can tie on the reserved rows.
