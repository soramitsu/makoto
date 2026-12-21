# Learning intersections of transformed words

[Fit](fit.mkt) · [Predict](predict.mkt) · [Export](export.mkt)

Learn one u32 from complete rows of u64 scalars. The saved predictor
combines whole words. The fitter learns which fields participate, when
a factor applies, which distances to rotate and which positions to mix
or invert. It never divides a scalar into a prescribed sequence of
groups. Factors can overlap and the intersection is independent of
their order.

## Interface

Combine the predictor and fitter with a deterministic
`training_row(index: usize, layout: u8) -> [u64; FIELDS]`, a matching
`[u32; TRAIN_ROWS]` label array and four positive usize constants.

| Constant | Purpose |
| --- | --- |
| `FIELDS` | Number of scalars in every complete row |
| `TRAIN_ROWS` | Table capacity, with 1 to 65,535 rows used per fit |
| `SLOTS` | Interned distinct u64 values, up to 65,536 slots |
| `FACTORS` | Candidate bank and saved model capacity, use 2 to 60 |

```makoto
let mut model = empty_model();
let report = fit_report(&mut model, &labels, count, layout);
if !model.ready { return false; }
let answer = predict(&model, &row);
```

`fit` takes the same arguments and returns readiness. The fitter reads
every field of every record in the given prefix, passing `layout`
through to the row provider. It stores complete scalars using u16
indices and checks hash collisions against the u64 values. Allow stack
space for the column cache, the pool, and two banks of u32 predictions
of size `FACTORS * TRAIN_ROWS`. Invalid counts, capacity exhaustion or
zero correct training answers leave the model unready. A failed refit
disables the previous prediction. Check readiness before using a report.
Its fields count input scalars, eligible equality gates, distinct
candidate traces, wrong training words and the selected mode. The
gate and candidate counts are zero when a preliminary identity wins.

For deployment, include the exporter and call `export_model(&model)`
with io capability. Compile its printed `restore` function with the
predictor and matching `FIELDS` and `FACTORS`. Initialize an empty
model and call `restore(&mut model)` once. Prediction returns
`Option<u32>` and uses no examples.

## Model and search

A constant table gives a constant. For a varying response, first try
exact wrapping addition (mode 2) and XOR (mode 3) on two low u32
operands. Index the possible right operands by column sums or XORs of
row-dependent rotations. Each signature commutes with its operation.
Check a matching pair against all complete labels before accepting it.

Otherwise search for an intersection (mode 1). Begin with `live`, the
bitwise union of all training labels. Each factor intersects the answer
with a transformed low word x. A factor may be unconditional or enabled
by equality of a complete u64 field to one observed value. A field with
d distinct values supplies gates if d exceeds one and each value
occurs at least d times. Gates are learned separately for each factor.
An unseen gate value leaves all factors requiring another value inactive.

For right rotation R, a factor computes

```text
R(x, first) XOR (R(x, second) AND mix) XOR flip
```

A proposed factor must preserve the ones in a training label for
the intersection to be correct. This gives simultaneous constraints
on whole masks. Proposals accumulate over successive passes.

1. Try raw and complemented fields with zero violations on active rows.
2. Try all primary rotations that vary across every position in
   `live` within the gate. Where labels require ones, collect masks
   of positions with primary values zero and one. Their intersection
   identifies the positions needing a second rotation. Try every
   other rotation on those positions. A consistent polarity determines
   the inversion mask. No second rotation is needed elsewhere.
3. Relax the raw and complemented proposals. Require variation over
   `live` and allow violations on at most two thirds of the rows
   where the factor would clear a live position.
4. If even the best answer has no whole-word matches, try to recover
   transformed factors in the presence of conflicting labels. For
   each rotation pair, two rows conflict when both require a one,
   their primary values differ and their secondary values agree at
   the same position. Match each such row to the first incompatible
   retained row and remove the pair from mask inference. No pair
   shares a row. The remaining constraints are compatible. Derive
   masks from them and check the proposal against **all** active
   rows. At most a quarter may violate it. Each disjoint pair forces
   at least one violation, giving an early rejection bound.
   `fit_options` accepts an extra boolean to disable this pass.

After each pass, search subsets of the accumulated proposals. Ignore
neutral factors and keep the first of identical training traces.
Minimize the number of incorrect whole words, breaking ties in favor
of fewer factors. Adding a factor can never restore a missing one.
The count of rows already missing required ones bounds the errors
of every extension. Skip unchanged intersections and branches unable
to improve the incumbent. The traversal allows a descent and a
return per subset and has exponential worst-case cost. Stop after
the first exact pass.

## Limits

The search is exhaustive within a proposal bank. Proposal construction
is restricted by the word operations, gate repetition rule, observed
output span, variation tests and error tolerances. Arithmetic operands
use only the low 32 bits. An output position never set in training
stays clear in an intersection. Two rotations with a learned mask
cannot express every rearrangement. Pair removal and tied fits can
depend on row or field order. Readiness alone gives no accuracy
guarantee on new records.
