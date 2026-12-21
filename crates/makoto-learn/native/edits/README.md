# Learning conditional changes to a whole response

[Input parts](moves.mkt) · [Fitting](fit.mkt) · [Prediction](predict.mkt) · [Export](export.mkt)

This native Makoto library learns a deterministic u32 response from
complete scalar records. It needs a provider that can answer queries on
modified inputs, including all zeros. The library has no field names,
teacher expressions, per-output-bit labels or interaction order setting.

## Calling the learner

Include the four source files in the module that owns the provider.
Declare positive usize constants `FIELDS` and `TRAIN_ROWS`. Supply two
deterministic functions. The learner passes layout and task through.

- `training_row(index: usize, layout: u8) -> [u64; FIELDS]` returns a
  complete record for each index below `TRAIN_ROWS`.
- `label(row: &[u64; FIELDS], layout: u8, task: u8) -> u32` converts
  substitutions to the appropriate object and evaluates the teacher.

```makoto
let mut model = empty_model();
let mut stats = evidence();
let ok = fit(&mut model, &mut stats, layout, task);
if !ok { return false; }
export_model(&model);
```

Export requires io. For inference include only `FIELDS`, moves, predict
and the emitted source. Call `restore(&mut model)` on an empty model.
Use `predict(&model, &row)` for each input. It widens u32 answers to
u64 so `OUTSIDE` (2^32) can signal unsupported values.

## How it works

1. Start with all columns zero. On a disagreement between a full row
   and the row restricted to selected columns, substitute prefixes to
   isolate one more column whose value changed the answer.
2. Within each selected column, split masks whenever two bits have
   different presence histories in the training rows. Sort by number of
   parts in a column, breaking ties by column index and then mask value.
   An observed group must be entirely on or entirely off at prediction.
3. Starting at zero, insert the active parts in that order. For part
   `t` and an earlier context `x`, measure the word change
   `D(t,x) = label(x) XOR label(x with t)`. Intermediate labels cancel
   in pairs. If all the changes apply correctly, their XOR with the
   initial label gives the final answer for **any** function.
4. To learn each change, try a constant plus XOR contributions from
   individual free parts. Check both opposite corners, flip each free
   part at both corners, and challenge the result with up to 12
   training contexts. When the checks disagree, require a part to be
   absent in one branch and present in the other. Repeat on both
   branches. Prefer a conflicting earlier column, then the largest
   conflicting mask in the current column. If only a combined probe
   disagrees, split on the first free part.
5. Each accepted contribution becomes a rule with required and forbidden
   parts. Its condition can mention every available part. Matching
   rules XOR their whole u32 changes into the answer. The final
   predictor stores no teacher calls or split tree.

A successful fit also repeats every query with prediction enabled and
rejects any mismatch. The counts in `Evidence` describe one fitting
pass. The audit makes as many label calls again.

## Scope

The search favors a manageable number of contexts in which changes
combine by XOR. Local agreement on the probes is a heuristic. A rare
exception can evade all the probes, and a missed column or a poor part
ordering can also defeat the learner. No global degree is assumed.
Limits are 128 parts, 8,192 saved rules and 300,000 change queries
including the base label. The query budget is checked between nodes.
Exhaustion rejects the fit. Use independent validation for unseen data.
