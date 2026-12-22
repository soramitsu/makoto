# Lexicographic thresholds on complete records

[Fit](fit.mkt) · [Predict](predict.mkt) · [Export](export.mkt)

A model orders observations separately for each of 32 output bits.
It learns a boundary in each order, then adjusts those boundaries
together to reduce the number of wrong complete answers. A prediction
uses only the comparisons that lead to each selected boundary.

## Using the learner

Supply positive `FIELDS: usize` and `TRAIN_ROWS: usize` constants and
`training_row(i: usize, layout: u8) -> [u64; FIELDS]`. Include the
prediction and fitting sources in the same module. The layout goes
directly to the row provider. The labels have type `[u32; TRAIN_ROWS]`.

```makoto
let mut model = empty_model();
let report = fit_report(&mut model, &labels, count, layout);
let answer = predict(&model, &row);
```

Only the first `count` rows and labels enter the fit. Use `fit` for a
Boolean success flag, or pass a final `false` to `fit_options` to
measure the independent initial boundaries. A failed refit clears
readiness. A ready model can make errors. The result is `Option<u32>`.

| Field | Meaning |
| --- | --- |
| `report.fields` | Complete scalar width |
| `report.signals` | Individual bit positions that vary over the fitting rows |
| `report.tried` | Distinct internal boundaries evaluated initially, summed over nonconstant outputs |
| `report.sweeps` | Whole-word sweeps including the last unchanged one, zero in independent mode |
| `report.width` | Longest stored comparison path |
| `report.errors` | Wrong whole words in the fitting prefix, or `count` if unavailable |
| `model.used` | Total stored comparisons |

Call `export_model(&model)` with the optional export source and I/O
capability. Compile the emitted `restore` function with the predictor
and the same constants. Call `restore(&mut model)` once before serving
rows in the original layout. No labels, fitting arrays or example
provider are needed at inference.

## Constructing an order

1. Read every column once per row. Pack each storage bit across rows
   into u64 blocks. Constant positions cannot distinguish any examples.
2. For each varying output bit, consider every varying input bit and
   the parity of every pair of varying bits within a field. For a
   direction active on `x` rows, an output set on `y` rows, and `b`
   joint occurrences among `n` examples, use `abs(n*b - x*y)`. Reverse
   the direction when the signed difference is negative. All scores,
   including zero, are eligible. Ties go to the earlier field, then
   single bits, then lower position indices. The per-field streams
   recompute their successors to avoid a fixed candidate list.
3. Start with one interval containing every row. Each successive
   direction orders the lower side before the higher side within
   **each still tied interval**. The new boundary's rank is the total
   number of rows below it. Its training loss is the number of set
   outputs below the rank plus clear outputs above it. Later refinements
   preserve the two sets at that rank. Save the splitting test and
   its parent for every boundary.
4. Both constant decisions are candidates. Choose the least loss,
   then the shortest path, then the lower rank. Even a perfect split
   leaves all other attainable ranks eligible. The scan finishes when
   all rows are distinct or the direction streams are exhausted.
   Since individual bits can distinguish any two unequal records,
   `d` distinct records yield exactly `d - 1` internal ranks. An output
   constant in training goes straight to its zero-loss endpoint.

## Joint adjustment and stopping

For fixed orders and `n` rows the integer objective is

```text
(64*n + 1) * wrong_words + wrong_bits + stored_comparisons
```

The last two terms sum to at most `64*n`. Repairing a whole word
therefore takes precedence. Scan output positions from low to high.
With the other 31 positions fixed, a wrong bit costs one plus
`64*n + 1` if all other bits are correct on that row. Otherwise it
costs one. A scan over sorted row IDs evaluates both endpoints and
every internal rank, charging the corresponding path length. Move
only for a strict improvement. The final unchanged sweep establishes
a coordinatewise optimum for the learned orders.

Each changing sweep decreases the objective by at least one. Its
largest possible value is below `(n + 1) * (64*n + 1)`. This gives
a termination bound including the final sweep, with no user-selected
iteration limit. The result can depend on the ranking and sweep order.
There is no guarantee of a global optimum across joint choices or
other orders.

## Prediction and resource use

Follow the path to the selected boundary. At the first departure
from that path, a lower branch predicts zero and a higher branch
predicts one. At the last split use the branch itself. Unseen
records use the same comparisons. A decision contains no lookup
of a local class distribution.

A path can have at most `n - 1` tests because each split removes at
least one row from the continuing interval. The export reserves
`32 * TRAIN_ROWS` slots. The main fitting cache uses approximately
`8 * 64 * FIELDS * ceil(TRAIN_ROWS / 64)` bytes, plus field masks,
temporary directions and 32 arrays of linear size in the row count.
The 5,444-column, 1,024-row example requests a 65,520 KiB stack on a
64-bit host. Memory and compute grow with the schema and rows.
Duplicates can force the scan to exhaust every stream.

The ranking assumes marginal association is useful. A single
lexicographic boundary can miss balanced interactions, and optimizing
the observed answers does not certify behavior on new records.
