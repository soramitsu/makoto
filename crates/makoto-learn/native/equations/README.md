# Whole-word equations from finite examples

[Fit](fit.mkt) · [Predict](predict.mkt) · [Export](export.mkt)

Fit one u32 response to each row of u64 scalars. A model turns
multivalued input tuples into a vector of numerical features. Its
prediction is the dot product of that vector with a single vector
of learned u32 weights, using wrapping arithmetic. All coefficients
are fitted jointly from equations with whole labels on the right.
A weight can affect several output positions and carries are allowed.

## Interface

Include the prediction and fitting fragments in one module. Provide a
deterministic `training_row(index: usize, layout: u8) -> [u64; FIELDS]`,
a parallel u32 label array and positive usize constants as follows.

| Constant | Purpose |
| --- | --- |
| `FIELDS` | Number of complete scalar inputs |
| `TRAIN_ROWS` | Label array capacity |
| `SOURCES` | Maximum cached fields and model axes |
| `CHANNELS` | Capacity for field and phase combinations |
| `CELLS` | Maximum product of tuple alphabet sizes |
| `TERMS` | Maximum number of coefficients in a system |
| `WORK` | Subset traversal steps per search pass |

```makoto
let mut model = empty_model();
let report = fit_report(&mut model, &labels, count, layout);
if !model.ready { return false; }
let answer = predict(&model, &row);
```

Use 2 to 65,535 rows within the array capacity. Only the fitting
prefix is read. `fit` takes the same arguments and returns readiness.
A failed refit invalidates the previous prediction. Include
[export.mkt](export.mkt) with io capability to print a `restore`
function. Deploy it alongside the predictor and matching `FIELDS`,
`SOURCES` and `TERMS`. Unseen context values outside the fitted range
and streams exceeding the fitted length return `None`.

## Input hypotheses

A constant label gives a constant model. Otherwise scan every field.
If the schema fits the source budget, all varying columns are eligible.
In larger schemas retain varying scalars with maximum below four or
observed span above 255. Also admit bytes with a repeated value if every
repeated value has identical complete labels. This last test uses the
labels to check an exact functional dependency. No individual score
orders the fields. Cache exhaustion fails the fit.

Try bases four and three with starting phase zero, then those bases
with cyclically displaced phases. Values always smaller than the base
act as intact context fields. Other inputs supply sequences of
remainders under repeated division by the base. Their lengths come
from their observed maxima. Multiple streams in a tuple must have
equal lengths. Each field gets at most one phase. The search visits
subsets depth first, contexts before numerical inputs and otherwise
in field and phase order. The cell budget limits the joint alphabet.
A prefix can fail the consistency test and still have useful extensions.

For a candidate, records with equal contexts and equal starting symbols
must have congruent labels modulo the trial base. This is a search
restriction. Even an expressible equation can fail that constraint.
The remainder test only rejects proposals. It never supplies an output
digit to the prediction function.

## One equation per example

Let b be the base, L the length, C the number of context combinations
and D the number of possible joint stream symbols. At place j, read
each stream at (j + phase) modulo L. Encode that tuple as k in
0 through D−1. Select the coefficient block for the whole context.
Place a one in its intercept column. Symbol zero is the reference
and adds no feature. Try two designs in order.

* **Shared weights** use C × D coefficients. For k above zero, add
  b to the power j to feature k. Repeated symbols accumulate.
* **Free weights** use C × (1 + L × (D−1)) coefficients. For k above
  zero, add one to feature j × (D−1) + k. The weights are unrestricted
  whole numbers even when associated with one input place.

Build the system in u32 arithmetic, eliminating previous pivot columns
as rows arrive. A pivot is usable if it has a multiplicative inverse
modulo 2³². The code checks that the product is one. Require full
column rank through reversible pivots, solve by back substitution and
verify every example in the candidate panel. This includes equations
skipped during elimination. There must be more rows than coefficients.
The first successful system wins. There is no error ranking, length
penalty or vote among solutions.

## Corrupted labels

When complete-table search fails, retry aligned, shared designs by
sampling without replacement. For each tuple with every starting key
observed, a deterministic shuffle supplies one representative per key
and 20 further distinct records. Try up to 8,192 shuffles per tuple.
Reject remainder conflicts early. Only the representatives can supply
pivots. Require their full rank and exact whole answers for them and
all 20 extra records. Those checks participate in selection. They are
internal training data. Other supplied rows can disagree. Repeated
trials can select a spurious fit, especially for a common response.

The optional `fit_options` with final argument `false` reproduces an
earlier comparison. It disables the repeated-byte test and, after
trying all rows, retries on the odd and even index subsets separately.

The report gives cached `columns`, candidate panels reaching the
consistency test (`tried`), systems attempted (`solves`), incomplete
search passes (`limited`) and attempted random panels (`draws`).
`omit` identifies the last panel type. Zero uses all rows, one and
two omit even and odd indices respectively, and three uses resampling.

The representation, search order, finite budgets and generalization
from an exact panel are inductive assumptions. Constant fields, missing
combinations, interactions among discarded bytes and uneven lengths
can defeat the search. Storage includes a square matrix of size
`TERMS`, cached source values, symbol traces and 256 row indices
per field. Allow enough stack for the native build.
