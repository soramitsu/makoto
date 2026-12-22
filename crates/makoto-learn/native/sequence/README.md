# Sequence learning from noisy numerical records

[Fit](fit.mkt) · [Predict](predict.mkt) · [Export](export.mkt)

Predict a u32 word as a sequence of categorical symbols. One set of
transition frequencies pools evidence across positions and examples.
A transition can read the previously emitted symbol. No baseline
prediction, signed correction or partition of residuals is involved.

## Interface

Provide positive usize constants `FIELDS`, `TRAIN_ROWS`, `KEEP`,
`TOP_BASE` and `EVENTS`, a deterministic
`training_row(index: usize, layout: u8) -> [u64; FIELDS]` and a
parallel array of `TRAIN_ROWS` u32 labels. Include the predictor
and fitter in one module.

```makoto
let mut model = empty_model();
let report = fit_report(&mut model, &labels, count, layout);
if !model.ready { return false; }
let answer = predict(&model, &row);
```

The report counts candidate evaluations in `tried` and exact words
on the reserved rows in `correct` out of `checked`. Calling `fit`
with the same arguments returns the success flag alone. A failed
refit invalidates the predictor.

## Fitting

1. Reserve the final quarter of the supplied prefix for selection.
   The rest is the construction sample. For each base from 3 through
   `TOP_BASE`, take the number of places needed for the largest
   construction answer, with a minimum of one. Read low places first.
2. Compare every column with the first two answer symbols using two
   input encodings. A stream advances to the next quotient. A held
   field repeats its first remainder. Both use the same candidate
   base. Score each encoding by the concentration of observed answers
   conditional on the input symbol. Retain the `KEEP` highest scoring
   columns, using the better encoding score for each column.
3. Start one search without feedback and a second with feedback.
   Each starts with no input fields. Try each unused field in both
   roles. Count next-symbol frequencies over all construction rows
   and places. A key is the ordered tuple of current input symbols,
   optionally preceded by the previous output. At the first place
   the feedback input is a distinct start symbol.
4. Grow each search greedily. For each key with counts c and total N,
   its contribution to the ranking score is the sum of c squared
   divided by N, scaled by 65,536 and rounded down. Larger scores
   favor concentrated conditional distributions. Stop when no
   addition increases the score or the shortlist is exhausted.
5. Every tried design competes on complete words in the reserved
   quarter. Predict each next symbol by its most frequent observed
   value. Stop checking a word at its first mismatch. In feedback
   mode, the previous symbol used at evaluation comes from the
   decoder. Only construction uses the previous observed label
   symbol. Prefer more correct words, then fewer observed transition
   keys, then the first candidate.
6. Accept only a strict majority of correct reserved words. Recount
   the winning transitions on the full supplied sample. There is no
   requirement that the final model fit every example. Contradictions
   are allowed. An absent transition or a tie for first place gives
   `None` for a prediction. A word exceeding the u32 range does too.

## Representation and use

The sparse index uses mixed-radix integer keys with a nonzero prefix.
Open addressing resolves collisions by comparing the full key. Only
observed transitions are allocated. The frozen model contains keys
and their most frequent symbols. A tie is represented by `TOP_BASE`,
outside the chosen alphabet. Decoding concatenates emitted symbols
by place value to reconstruct the word.

The exporter uses io. Call `export_model(&model)` to emit a Makoto
`restore` function. Include it with the predictor and matching
`FIELDS`, `KEEP` and `EVENTS`. Call `restore(&mut model)` once on
an empty model. Inference requires no fitting data or label provider.

## Limits

Use 4–4,096 examples, `KEEP` from 1 to 12 and `TOP_BASE` from 3 to
8. At least `21 * TRAIN_ROWS` events suffice for any candidate
because a u32 takes at most 21 symbols in these bases. If storage
is smaller, designs that exhaust it are skipped and the final
recount can fail. Allow stack space for the sparse index, position
counts for every field, and the retained sample.

The first two symbols may miss important fields. Greedy search can
miss dependencies that appear only in combination. The model
assumes aligned streams, the same transition law across places and
at most one previous output symbol of memory. It uses the output
length observed in the construction subset. A sample with larger
future answers or a biased pattern of label replacements can lead
to wrong predictions even when the internal score is high.
