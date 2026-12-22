# Shared Boolean operations

Fit one Boolean operation to all 32 positions of an unsigned response.
The caller supplies complete observations. The learner has no field names,
label provider or target-specific verifier.

## Using the learner

Include [predict.mkt](predict.mkt) and [fit.mkt](fit.mkt) with positive
`usize` constants `FIELDS` and `TRAIN_ROWS`. Supply the following row reader.

```mkt
fn training_row(i: usize, layout: u8) -> [u64; FIELDS]
```

Pass the corresponding `[u32; TRAIN_ROWS]` labels and prefix length.
Only rows and labels at indices below `count` are read. The reader
interprets `layout`. A typical call inside a function returning `Option<u32>` is

```mkt
let mut model = empty_model();
let report = fit_report(&mut model, &labels, count, layout);
if !model.ready { return None; }
predict(&model, &row)
```

- `fit` takes the same arguments and returns readiness. To require an exact
  fit, call `fit_options(&mut model, &labels, count, layout, false)`.
- `report.fields` counts collected columns. `tried` counts direct field
  tuples and calibrated tuples with rotations across both passes. Several
  operation codes and mask assignments can be tried per tuple.
- `arity` counts operand slots. A ready zero-operand model is a constant.
  `errors` counts wrong supplied words for a ready model and equals
  `count` on failure. A failed refit clears readiness. `model.relaxed`
  records whether the second pass was entered.
- [export.mkt](export.mkt) supplies `export_model(&model)` for callers
  with the `io` effect. It writes a Makoto `restore` function for a ready
  model. Inference needs only `FIELDS`, the original row encoding,
  `predict.mkt` and that function. Restore into `empty_model()` once and
  call `predict` on each row. An unready model returns `None`.

## Search and assumptions

1. Cache the low 32 bits of every scalar and retain its observed extrema.
   A column with minimum zero and maximum one broadcasts its low bit to
   all positions. An absent operand supplies zero. Identical response
   words yield a literal.
2. Enumerate single fields, distinct pairs and distinct triples in that
   order. A triple needs two fields with observed maxima above 255.
   If a required word has mixed upper 24 bits, a pair of bytes or
   broadcast flags cannot produce it. The relaxed pass applies this
   exclusion only when two adjacent words both have mixed upper bits.
3. For input bits `x, y, z`, bit `x + 2*y + 4*z` of the operation code
   supplies the answer. Each training word requires certain code bits to
   be set or cleared. Combine these constraints over all positions and
   examples. A conflict eliminates the tuple in the exact pass. Unspecified
   bits default to zero. Prediction evaluates the code on entire words.
4. If direct tuples fail, enumerate pairs of fields with maxima above
   255, optionally accompanied by one observed flag. Try every right
   rotation of each word. For a rotated word `v`, the transformed input is
   `v ^ (rotate_left(v, 1) & mix) ^ flip`. For each shared operation
   (16 binary or 256 ternary), retain compatible choices of the two mask
   bits per operand at each position. These position-specific masks act
   on **inputs**. The same code produces all output positions.
5. If enabled after exact search fails, require at least one correct
   **whole word** in every consecutive pair of rows. The first and last
   rows do not wrap. Direct trials test codes against this condition.
   Calibrated trials propagate forced matches, then branch on any violated
   pair, requiring one row or the other to match completely. Backtracking
   preserves both possibilities. Recheck the candidate on all fitting rows
   before accepting it.

The first feasible tuple wins. Enumeration order resolves ties. No score
ranks partial solutions. Counts of errors are diagnostic. Prefix conflict
checks only reject impossible assignments. The fallback assumes isolated
errors and depends on row order.

Storage for the column cache is approximately
`FIELDS * (4 * TRAIN_ROWS + 16)` bytes on the stack. Provide sufficient
stack space for the cache and the caller. The search can be expensive.
The backtracking stack holds 481 entries because each branch removes a
state from at least one of 32 positions with 16 states each. The loop has
a guard of `2^64 - 1` steps per solve. A failed search gives no certificate
about functions outside this family. Finite observations can admit several
rules with different predictions.
