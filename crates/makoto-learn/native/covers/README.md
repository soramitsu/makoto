# Sequential covering for finite records

[Fit](fit.mkt) · [Predict](predict.mkt) · [Export](export.mkt)

Learn a u32 from complete rows of u64 values. A rule is a conjunction
of tests that sets an output position. Several rules can fire on the
same input. The predictor takes the union of their output masks and
the positions that were always set. Rule order has no effect at
prediction time.

## Using the library

Supply positive `usize` constants `FIELDS` and `TRAIN_ROWS`, a function
`training_row(i: usize, layout: u8) -> [u64; FIELDS]` and a parallel
array of u32 labels of length `TRAIN_ROWS`. Include the prediction
and fitting sources in the same Makoto module.

```mkt
let mut model = empty_model();
let report = fit_report(&mut model, &labels, count, layout);
if !model.ready { return None; }
predict(&model, &row)
```

The reader receives each index in the supplied prefix once. The caller
controls the field layout and uses that same layout for prediction.
`fit` returns readiness. `fit_report` returns the field count, the
number of full scans for rule extensions and the number of incorrect
whole training words. `fit_search` adds two Boolean arguments.
The first enables pairs and the second enables pruning. Use
`false, false` for single positions, `true, false` for joint tests
alone or `true, true` for the default. Invalid counts invalidate the previous fit.
An empty set of rules is a valid model and may incur errors.

For deployment include the export fragment during training and call
`export_model(&model)` with the io effect. Compile the generated
`restore` function with the predictor and matching constants. Call
`restore(&mut model)` on an empty model once, then reuse it for new
rows. A valid model always produces a word. An unavailable model
returns `None`.

## Fitting

All 64 positions of every field have a plane recording exactly which
rows contain a one. The learner processes the 32 response positions
separately. For each, remove the examples already covered by its
previously accepted rules. Begin a new conjunction with all remaining
examples. Each extension considers every scalar field again. Neither
the examples nor the candidate fields are sampled.

For a candidate test on the current rows, let P and Q count positive
and negative labels and let p and q count those passing the test.
Rank tests by `p*Q - q*P`, proportional to the difference of the
two class-conditional hit rates. A single position can be tested
for either value.

For every pair of positions in one field, the joint state is
`low_value + 2*high_value`. Learn which states pass by adding every
state with positive contribution to that same score. This maximizes
the score over all subsets of the four states. A position constant
on the current rows yields only duplicates of simpler tests in pairs.
The implementation scores every single and skips that redundant pair
work. Positions with zero individual gain can win jointly. The search
deducts `floor(9*(P+Q)/4)` from a pair's gain for the additional
address and subset bits. Ties prefer single positions, then scan order.
No extension is taken without positive adjusted gain.

After an extension, intersect the working rows with its matches.
Among all visited prefixes keep the first maximizing

```
4 * newly covered positives
- 8 * newly covered negatives
- total test cost
```

The single-position cost is `ceil(log2(FIELDS)) + 7`. A joint test
costs nine more units for the second position and a four-state mask
in place of the one-bit polarity. Stop extending when the remaining
positives cannot pay for a better prefix, no negatives remain or
no extension wins. Accept a prefix only at strictly positive score.
Remove its newly covered examples and repeat until no further rule
wins. False positives stay mistakes. Uncovered positions default
to zero.

## Reviewing the whole word

After fitting all positions, the default learner tries deleting
one test at a time from conjunctions of length two or more. It
recomputes every complete training prediction from the stored
planes. A deletion must correct at least one wrong word and keep
every correct word correct. This can repair a conjunction made too
specific by noisy observations. Tests are visited in reverse order.
Repeat until no deletion succeeds. Each successful pass reduces
the number of wrong words, so at most the number of training rows
in passes can improve the fit. This review uses the supplied labels
only. Its deletion checks are separate from the reported field scans.

## Size and limitations

Each selected test strictly reduces the working row count. Each
accepted rule covers more new positives than the number of tests
it contains, since each test costs at least seven units. This bounds
both temporary and final test storage by `32 * TRAIN_ROWS`. The loop
bounds follow from the finite data. There is no independent rule
width, rule count, sample budget or field shortlist.

The plane cache uses `FIELDS * 64 * ceil(TRAIN_ROWS/64) * 8` bytes
of stack, plus the model and scratch space. The caller must supply
sufficient stack. Counts above 4,294,967,295 are rejected so that
products of class counts fit u64.

The learner assumes binary observations, per-position output rules
and greedy extension. A single test examines one or two positions
of one field. A conjunction can mix many such tests across fields.
Weak or rare cases can fail to pay the test cost, which also grows
with the number of unrelated columns. Some interactions have no
useful first test. A perfect training fit does not establish the
response on unseen records.
