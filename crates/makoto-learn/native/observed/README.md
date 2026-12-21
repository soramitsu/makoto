# Exact recall of finite observations

[Implementation](observed.mkt) · [Independent tests](tests.mkt)

Use this native Makoto module when a new input can have any u32 answer.
A successful fit returns a partial function on whole records. The
inductive step is deliberately absent. The only premise for answering
a repeat is that a record has one stable, correctly observed answer.

## Data binding

Provide positive usize constants `FIELDS` and `TRAIN_ROWS` and a
function `training_row(i: usize, layout: u8) -> [u64; FIELDS]`.
It must reproduce the same complete record at the same index and layout
for the lifetime of the model. Encode each distinct input distinctly.
Keep the table or its lossless representation with the index.

```makoto
let mut model = empty_observed(layout);
let ok = fit_observed(&mut model, &labels, count, layout);
if !ok { return false; }
let answer = recall(&model, &row);
```

The fit processes the first `count` entries of `labels: [u32; TRAIN_ROWS]`.
Pass a query in the same layout. `Some(word)` means exact recall and
`None` means the input is absent from a valid fit. Both zero and the
largest u32 are valid answers. To extend the fit, call
`observe(&mut model, index, answer)` on a row from the same immutable
table. Identical records share an entry even if their row IDs differ.

Check the return value of either fitting operation. A conflicting
label or out-of-bounds request returns false, clears the entry count
and sets `valid` to false. An invalid model refuses further additions
and returns no answers until a fresh fit.

## Cost and checks

Each entry stores a table index, a wrapping sum and an answer.
A query scans the entries and re-reads a full record only on equal
sums. Every returned label requires equality at all positions.
Index space grows linearly with the table capacity. If all sums
collide, each query can require as many full comparisons as there
are distinct stored objects.

For an independent test package, concatenate the implementation and
`tests.mkt`. The tests supply their own three-record table, including
a collision and a duplicate. They also check invalidation and refitting.
