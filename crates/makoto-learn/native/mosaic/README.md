# Growing categorical keys from finite examples

[Fit](fit.mkt) · [Predict](predict.mkt) · [Export](export.mkt)

Learn a u32 response to a complete row of u64 scalars. For each of
sixteen base-four output symbols, learn a tuple of input coordinates
and a flat table of observed keys. The learner adds a coordinate to
the entire tuple at a time. A key can span multiple fields, several
places in one field and more than 32 symbols.

## Interface

Supply positive usize constants `FIELDS` and `TRAIN_ROWS`, a deterministic
`training_row(i: usize, layout: u8) -> [u64; FIELDS]` and a parallel
array of u32 labels. Include the prediction and fitting sources.

```makoto
let mut model = empty_model();
let report = fit_report(&mut model, &labels, count, layout);
if !model.ready { return false; }
let word = predict(&model, &row);
```

Use a nonempty prefix within the label array. The fitter reads each
row once and forwards the layout to the provider. Use the same
layout when predicting. `fit` takes the same arguments and returns
readiness. A failed refit invalidates the model. A valid model can
make mistakes or abstain.

| Diagnostic | Meaning |
| --- | --- |
| `report.fields` | Width of the complete input |
| `report.tried` | Coordinate scores across all actual scans, including exact identity scores |
| `report.width` | Longest tuple selected for any output symbol |
| `report.errors` | Wrong or unanswered whole words on the fitting prefix |
| `model.used` | Total occupied keys across tables |
| `model.length` | Number of u64 words in the serialized model |

## Search and stopping

Each scalar supplies all 32 coordinates `(value / 4^j) % 4`, for
j from 0 through 31. The four values are unsigned categories. A
candidate appends one symbol to every existing key. Dense group IDs
and frequency histograms suffice to evaluate the resulting table.
No input features are multiplied together. The only squares in the
objective are of response counts.

Start with one group containing the entire prefix. For an observed
key with count n and response counts c0 through c3, estimate the
probability of each row's own response after leaving that row out.
Add half a count to each of the four categories. A row of class y
gets probability `(cy - 1/2) / (n + 1)`. Adding these probabilities
over the key gives its credit.

```text
credit = floor(2^24 * (2 * sum(cy^2) - n) / (2*n + 2))
```

Sum credit over all occupied keys. For the add-one comparison, call
`fit_options` with an extra final argument of `false`. This changes
the credit to `floor(2^24 * sum(cy^2) / (n + 3))`. Empty keys
contribute zero in both cases. Each score uses all fitting examples.

On every scan compare the current score to every single-coordinate
extension. An input coordinate constant on the fitting rows has
exactly the current score. The cache identifies that case by tracking
which storage positions ever differ from the first row. All varying
coordinates get a full histogram evaluation, including earlier losers.
There is no candidate shortlist or association cutoff. The largest
strict improvement wins, with field order then increasing scale
breaking ties.

A strict improvement must divide some existing group, since an
unchanged grouping has unchanged credit. Thus n rows admit at most
n−1 accepted moves. The loop allows those moves and the final check.
A pure table can stop immediately. In a pure cell each row's credit
before rounding increases with cell size, so subdivision cannot help.
Rounding down once per cell preserves this inequality. Neither an
epoch budget nor a chosen maximum tuple width determines termination.

The result is a local optimum for appending one coordinate. The
learner never removes an earlier choice or explores a non-improving
step. A target that needs several simultaneous additions can defeat
it. Each observed key stores its unique most frequent response.
Ties and unseen keys cause the whole prediction to return `None`.

## Storage and deployment

The cache holds `FIELDS * TRAIN_ROWS` u64 values and a change mask per
field. Four frequencies share a u64, so the row-count guard prevents
any lane from overflowing. Makoto's array-size limit is tighter here.
The scratch histogram has `4 * TRAIN_ROWS` entries, so use at most
16,383 rows of allocated capacity on a compiler limited to 65,535
array elements. Stack space can impose a lower limit. The full
5,444-field, 1,024-row study requests a 65,520 KiB stack.

Each table has at most n observed keys. A key occupies at most
`ceil(TRAIN_ROWS / 32)` words. The paged buffer reserves room for
the worst case, including two header values, field and scale per
coordinate, then the answer and packed key per occupied cell.
The sixteen tables run from most to least significant symbol. Each
key packs coordinates in selection order, starting a new word after
32 symbols. Storage scales quadratically with the row capacity.

Include [export.mkt](export.mkt) and call `export_model(&model)` with
io capability. Compile the printed `restore` function with the same
constants and [predict.mkt](predict.mkt). Restore once into an empty
model and call `predict` for each input. Only the used prefix is
emitted. The predictor needs no fitting rows or label provider.
