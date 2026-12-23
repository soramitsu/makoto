# Learning periodic byte lookups

These native Makoto fragments train a model of a function that returns
one byte from its input as a `u32`. The address of the returned byte
depends periodically on another input byte. The learner infers the key,
period and mapping from local experiments. It does not receive the
index expression or an array base. The classroom example is
`research/learn_spots/routing` in the sibling workspace.

## Plan and label

Use `guided/readset.mkt` and `paths/{codec,analyze}.mkt` to resolve the
entry's input columns. The encoder and field maxima describe full records.
With [design.mkt](design.mkt) included, the planner can compute the number
of calls before generating any objects.

```makoto
let reads = trace_reads(&source, &codec, &entry);
if !reads.valid || reads.count > FIELDS { return 1; }
let limits = widths();
let n = route_rows(&reads.fields[0..reads.count], &limits);
if n == 0 { return 2; }
```

The design accepts 3 through 256 distinct byte columns. The application
exports their sorted addresses as `READS`, their count as `READ_COUNT`,
and `n` as `TRAIN_ROWS`. For each row index `i`, generate a fresh full
background and call `tag_reads(&mut row, &fields, i)` with `fields = READS`.
Check its return value. Rebuild the object and call the local teacher once.
The fitter can regenerate the same records from the seed and row numbers.

For N payloads plus one selector, the design uses 2N rows. Through N = 128
each column visits N consecutive low-to-high values and N high-to-low
values. The tag of column j at step i within a pass is i + j on the
first pass and 255 − (i + j) on the second. Each row distinguishes all
candidate columns. Each pass covers every residue modulo N at every
possible selector position. Above 128, the first 256 probes visit every
byte value in each column, then the remaining probes reverse direction.

## Fit and freeze

Include [predict.mkt](predict.mkt), [fit.mkt](fit.mkt) and
[export.mkt](export.mkt). Call `observe` on each reconstructed record.
It rejects tag collisions after the object round trip. Pass the resulting
probes and whole answers to `fit`. For each answer, the fitter identifies
the one input column with that value. It eliminates that column from the
possible selectors. For each remaining candidate it tries periods from
the number of distinct returned columns through `READ_COUNT - 1`. It
requires one consistent origin per residue, coverage of every residue and
exactly one possible selector. The smallest consistent period wins.
An ambiguous, incomplete or inconsistent fit returns `None`.

After checking all training answers, export the model with `export_model`.
The frozen stage needs only `FIELDS`, `READ_COUNT`, the predictor and
`restore()`. The first `period` entries in `routes` are absolute record
addresses. Unused capacity stores the sentinel `FIELDS`. Prediction
reads the selector and fetches the byte at its learned address.

The number of teacher calls is linear in N. Storing all projected probes
takes quadratic space in N. Matching labels is quadratic and the period
search is at worst cubic. Prediction uses a constant number of record
accesses. Fits rely on a stable periodic mapping, an unchanged payload
byte and a separate key. Transformations, multiple selectors or behavior
limited to unseen inputs can cause rejection or incorrect generalization.
