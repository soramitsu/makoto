# Empirical implications on complete records

[Fit](fit.mkt) · [Predict](predict.mkt) · [Export](export.mkt)

This Makoto learner fits layered implications to finite records of
u64 scalars with u32 responses. It can answer combinations missing
from training and can abstain on incompatible implications.

## Binding examples

Supply positive usize constants `FIELDS`, `TRAIN_ROWS`, `SIGNALS`,
`RULES`, `LAYERS` and `BUCKETS`. Provide a repeatable
`training_row(index: usize, layout: u8) -> [u64; FIELDS]` and an
aligned u32 label array. Include the predictor, fitter and optionally
the exporter in the same module.

```makoto
let mut model = empty_model();
let ok = fit(&mut model, &labels, count, layout);
if !ok { return false; }
let answer = predict(&model, &row);
```

The fit uses just the first `count` rows and labels. To specify a
subset, supply an array of row indices with
`fit_rows(&mut model, &labels, &indices, count, layout)`. Only the
first `count` indices are used. The returned report includes the
number of stored input signals and the number of output positions
resolved. `fit_report` returns the same diagnostics for a prefix.
Status 0 indicates success, 1 means no available rule resolved a
remaining disagreement, and 2 marks an invalid input or exhausted
capacity. A failed fit invalidates the previous predictor.

## Learning

A signal records the value of a single raw storage bit over the
selected rows. Every field enters this scan. Positions are numbered
from the most significant end, 0–63 for inputs and 0–31 for answers.
Wrapping doubling exposes the next storage bit and also assembles
the predicted word. Packing eight observations per byte saves space.
The row indices and the pair index use integer division or remainder
for storage. No divisors or numerical bases are fitted to responses.

Each output position starts with all rows pending. A unanimous answer
becomes the default. Otherwise, for each input signal and each of its
two states, inspect the pending rows exhibiting that state. A nonempty
set with just one answer yields an implication. Keep every such
implication in the same layer. Only after the scan ends, remove all
rows covered by these implications and repeat. If the layer explains
all the rows, an input that matches none of its rules lacks a default.

If no single signal yields an implication, try all pairs. Accept
each pair for which the answer always indicates agreement or always
indicates disagreement. A bucket index finds candidate pairs by
comparing traces up to a possible reversal of polarity. Each candidate
must pass an exact comparison over all pending rows. Bucket collisions
can increase work but cannot establish a match.

A new record uses the first matching layer for each output position.
All rules firing within that layer must agree. No match and no default,
or conflicting rules, give `None` for the whole word. This policy uses
no votes or ranking by frequency. A condition can leave other input
values unconstrained so a new combination can still trigger it.

## Export and limits

`export_model(&model)` uses the io capability to emit a Makoto
`restore` function. Include that function with the predictor and
matching `FIELDS`, `LAYERS` and `RULES`. Call `restore(&mut model)`
on an empty model. Inference uses no sample indices or labels.

- `SIGNALS` bounds traces containing at least one set bit. All-zero
  positions are implicit. The fitter scans whole words and never
  rejects a field based on its range or number of distinct values.
- `RULES` and `LAYERS` bound storage across all output positions.
  `BUCKETS` sizes the temporary pair index. The array bounds and
  native stack need to accommodate the chosen capacities.
- The prior is a binary view of native storage, separate output
  decisions, and successive layers of empirically pure conditions.
  A pair is tried only when no single observation resolves any
  remaining rows. An accidental implication may give a wrong answer
  on a new record. Some functions admit no such explanation.
