# Whole-word interpolation from sampled records

[Fit](fit.mkt) · [Coordinates](basis.mkt) · [Prediction](predict.mkt) · [Export](export.mkt)

This Makoto source library learns a deterministic u32 response from
anonymous scalar records. It uses XOR to combine records and to complete
missing answers from measured combinations. It does not need a category
list, a similarity measure, or a small hidden state.

## Data provider

Include the four source fragments in the same module as the provider.
Define `FIELDS` and `TRAIN_ROWS` as usize constants. Implement

- `training_row(index: usize, layout: u8) -> [u64; FIELDS]` for a
  reproducible stream of complete records.
- `label(row: &[u64; FIELDS], layout: u8, task: u8) -> u32` for a whole
  response, including on interventions and XOR combinations.

The provider handles all type conversions and any normalization of
substituted inputs. Zero is the reference value in every field. Layout
and task pass through to the provider. Use a fresh model and independent
counters for each fit and audit.

```makoto
let mut model = empty_model();
let mut stats = evidence();
let ok = fit(&mut model, &mut stats, layout, task);
if !ok { return false; }
let mut check = evidence();
let done = audit(&mut model, &mut check, layout, task);
if !done || check.errors != 0 { return false; }
export_model(&model);
```

Export needs the io capability. Inference needs only `FIELDS`, the
basis and prediction files and the exported `restore` function. Initialize
with `empty_model()`, then call `restore(&mut model)` once. Check the u64
return of `predict(&model, &row)` for `OUTSIDE` before converting to u32.
The sentinel indicates a record outside the sampled span or an invalid
table address. The MK-17 example in the sibling miner checkout at
`research/learn_spots/closure/replay.sh` stages this arrangement.

## Interpolation rule

Screen fields using whole-response comparisons. Among the resulting
records, retain each training vector that is independent under XOR.
Keep the original vectors as generators. Elimination constructs an
invertible change of coordinates on the observed span, with one selector
per independent generator. It never discards a direction to reduce rank.

Write f(S) for the answer on the XOR of the records indexed by S.
Probe all sets of size zero, then one, then two and so on until all
training answers agree or the next complete order exceeds the budget.
The stored table retains every answer in these layers. Within a layer
the combinations are ordered by largest index, then second largest,
and so on. For increasing indices i₁ through iₖ, the zero-based address
within the layer is the sum of C(iⱼ, j) for j from 1 through k.

The assumption is bounded interaction order under XOR. Define the
interaction on S to be the XOR of f(T) for every subset T of S. The
same transform inverts itself since each strict subset is repeated an
even number of times. If interactions of order greater than d vanish,
the answer on a set of size w is determined by the stored answers
through order d.

For w at most d, return the observed value. For w greater than d, each
stored k-subset of the selected generators occurs once for every
superset of size at most d inside the selection. The sum of those
binomial counts modulo two is C(w−k−1, d−k) modulo two by Pascal's
identity. The predictor uses that parity to XOR whole answers directly.
Neither the coefficient tensor nor separate output bits are fitted.

## Limits

This implementation has room for 128 selected columns, 128 independent
directions and 65,535 complete responses. An additional independent
direction fails the fit. A dependent observation is allowed. Even the
smallest full order-16 table would require 65,536 entries. The limits
are storage constraints, with no truncation or low-rank approximation.
Screening can miss rare effects, and a successful replay alone cannot
certify the assumed interaction order on unseen inputs.
