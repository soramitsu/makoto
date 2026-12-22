# Flat relations from finite observations

[Fit](fit.mkt) · [Prediction](predict.mkt) · [Export](export.mkt)

A relation records which output values have appeared with an input
key. The key for each response position is derived directly from
complete examples. The learner has no split order, loss function,
tuning phase or learned parameters shared between positions.

## Deriving a key

A fact is an input bit and the value it takes in every row of a
nonempty set. Compute these facts with bitwise intersection and
union of the whole scalar columns. For a set with no rows the
implementation contributes no facts.

For each output position and each of its two possible values, let
`C` contain the rows with that value.

1. Collect all facts of `C`.
2. Find all rows outside `C` satisfying every one of those facts.
   Collect the facts of this second set as well.
3. Take the union of the input positions mentioned by those facts
   for both response values. Remove globally constant positions.

Store the union as a list of scalar indices and masks. Project every
example onto that list. Each distinct projected tuple gets a two-bit
state recording whether zero, one or both appeared at this response
position. No candidates are ordered by prediction performance. These
are set operations on the original table. There are no parent nodes,
branches to traverse or rules inherited from a previous fit.

## Binding a table

Provide positive usize constants `FIELDS`, `TRAIN_ROWS`, `TERM_LIMIT`,
`GROUP_LIMIT` and `VALUE_LIMIT`. For training, supply
`training_row(i: usize, layout: u8) -> [u64; FIELDS]` and an array of
`TRAIN_ROWS` u32 labels. Each index and layout must consistently
return the same record. The fitter reads only indices below `count`.

```makoto
let mut model = empty_relation();
let ok = fit(&mut model, &labels, count, layout);
if !ok { return false; }
let answer = predict(&model, &row);
```

A successful fit means the finite relation was stored. It can contain
contradictions. An empty or oversized request or exhaustion of storage
returns false and leaves the model unavailable. Each selected scalar
mask consumes one term. Each distinct projected key consumes one group
and one u64 value per term in that projection. Storage is shared across
all 32 positions. A key can span multiple words.

`predict` returns `Some(word)` exactly when all positions have a single
observed value for the query key. Otherwise it returns `None`. On
a valid fit, `evidence` exposes the masks `zeros` and `ones`. Neither
mask containing a position means the key was absent. Both containing
it means the observations conflicted. Duplicating a row does not turn
a contradiction into a majority decision.

To export, include the writer with the io capability and call
`export_model(&model)`. Inference requires only `FIELDS`, the storage
limits, the predictor and the emitted source. Call `restore(&mut model)`
once on an empty model. Queries must use the fitted column layout.

## Inductive assumptions

The learner uses binary facts, one projection per output position and
two sets of facts per class. It assumes the selected coordinates suffice
for new objects with a previously observed key. This can discard a
relevant input, or keep accidental constants that lead to unseen keys.
For example, a complete two-bit XOR table yields no distinguishing facts
and an ambiguous key. Nothing here guarantees correctness off the sample.
