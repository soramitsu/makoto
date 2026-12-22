# Learning similarities from response profiles

The learner takes a complete record of categorical tokens and a deterministic
whole-word teacher. A token names a category in one column. The learner
never compares the numeric magnitudes, digits or bits of those names.

## Using the Makoto sources

Include [matrix.mkt](matrix.mkt), [predict.mkt](predict.mkt),
[kernel.mkt](kernel.mkt), [fit.mkt](fit.mkt) and optionally
[export.mkt](export.mkt) in the module with the data provider. These are
private source fragments. 

The provider declares `TOKENS` and `TRAIN_ROWS` as usize constants. Use at
least 48 rows. It supplies three functions.

- `training_row(index: usize, layout: u8) -> [u8; TOKENS]` supplies a
  reproducible complete record.
- `levels(layout: u8) -> [usize; TOKENS]` gives each column's alphabet
  size in 1 through 256, with categories numbered from zero.
- `label(row: &[u8; TOKENS], layout: u8, task: u8) -> u64` returns the
  u32 response widened to u64. It must accept interventions on tokens.

The learner forwards the opaque layout and task identifiers to the
provider. Start with a fresh model. A second pass reproduces the queries
to check the saved parameters. Reject a failure or any replay error.

```makoto
let mut model = empty_model();
let mut stats = stats_zero();
let ok = learn(&mut model, &mut stats, layout, task, false);
if !ok { return false; }
let mut check = stats_zero();
let done = learn(&mut model, &mut check, layout, task, true);
if !done || check.errors != 0 { return false; }
export_model(&model);
```

Export uses the io capability. Inference only needs the token count,
matrix, predict and the exported source. Call `restore(&mut model)` on an
empty model once, then `predict(&model, &row)` per request. Score the full
residue before narrowing to u32.

## How the learned kernel drives inference

Screen by replacing groups of columns and comparing whole labels.
At each stage, try appending each remaining column to the prefix. Cross
sampled prefixes with sampled suffixes. Prefer the smallest positive
matrix rank and retain independent rows and columns. Denote their square
intersection by H. At the last stage use the scalar 1 in place of H.

For each possible category x at this stage, measure the matrix Y(x) of
responses for the selected previous prefixes and next suffixes. Flatten
it and append a constant one to form a profile. K(x,y) is the dot product
of those two profiles. The supplied form of this kernel fixes a geometry
on response vectors. The entries on input categories come entirely from
the measured labels and the selected contexts.

Pick independent profiles as landmarks L. With G = K(L,L), save
K(x,L) for each category. Save a stack of matrices computed by applying
the inverse of G along the landmark dimension of Y(L), then multiplying
each matrix on the right by the inverse of H. At prediction time the
stored similarities weight these matrices. Because the landmark
profiles span the measured profiles, the resulting transition is exactly
Y(x) times the inverse of H on the measured data. Start with scalar 1
and propagate the state through all transitions to obtain one response.

All interpolation arithmetic is modulo 2^61 − 1. A singular inverse,
insufficient observed rank or a storage limit can prevent a fit. The
current bounds allow 24 selected columns, 48 sampled contexts per side,
up to 127 response entries in a profile plus the constant, 48 landmarks
per column and 49,152 stored residues. Full-rank sampled cuts are rejected
because their rank could be underestimated. Rare dependencies can evade
screening or replay. Generalization to unqueried combinations requires
that the selected histories and continuations span the relevant behavior.
