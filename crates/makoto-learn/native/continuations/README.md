# Learning from partial inputs and their completions

[Input parts](moves.mkt) · [Observations](probes.mkt) · [Fitting](fit.mkt) · [Prediction](predict.mkt) · [Export](export.mkt)

The learner builds a finite-state transducer for a deterministic u32
response. It reads input parts one at a time. Each transition writes
the portion of the answer that is now settled and chooses where to
continue. Two histories can reach the same state when they agree on
the remaining response for all sampled completions.

## Binding a provider

Include the five Makoto sources in the module that owns the data.
Define positive usize constants `FIELDS` and `TRAIN_ROWS` and supply
two reproducible functions.

- `training_row(index: usize, layout: u8) -> [u64; FIELDS]` supplies a
  complete record for each index below `TRAIN_ROWS`.
- `label(row: &[u64; FIELDS], layout: u8, task: u8) -> u32` returns
  one whole answer. The provider must support interventions, including
  zero and mixtures of previously observed input parts.

The layout and task identifiers pass through to the provider.

```makoto
let mut model = empty_model();
let mut stats = evidence();
let ok = fit(&mut model, &mut stats, layout, task);
if !ok { return false; }
export_model(&model);
```

Export needs the io capability. For inference use only `FIELDS`, moves,
predict and the emitted source. Initialize an empty model and call
`restore(&mut model)` once. Then `predict(&model, &row)` gives a u32
widened to u64. Check for `OUTSIDE` (2^32) before narrowing.

## Construction

1. Compare each full record with a version retaining only selected
   columns. On disagreement, substitute prefixes of the record to
   locate another column that matters. Group bits in each selected
   column until their observed presence histories distinguish them.
2. Start with the empty and full inputs and up to 24 training records.
   Toggle each observed part in those contexts. The affected output
   positions guide the reading order and the timing of writes. A part
   with no observed effect stays eligible for every varying position.
   Matching influence across columns suggests consecutive reads.
   If neither part alone changes the zero answer, test the pair first.
3. Start one stream for the variable portion of the entire word.
   For each possible next input, complete the partial record with each
   probe's remaining parts. Once a position has no observed dependency
   left, save its value from the zero completion on the transition.
   Compare the rest of the returned words for exact equality, in
   order. Reuse an existing successor on equality and otherwise create
   a new one. A single representative prefix supplies later queries.
4. If the whole stream exceeds capacity, retry with disjoint groups of
   positions that agree throughout the observed answer histories.
   Each stream can still depend on every input part. Output masks
   partition the writes. OR places those values beside each other.
   There is no addition of response changes, interpolation or voting.
5. Repeat the query sequence against the frozen predictor. On errors,
   add up to 24 distinct failed inputs to the completion probes and
   rebuild once. The revised predictor must agree with both sequences.
   Holdout answers never enter this process.

`Evidence` counts the fitting passes, including abandoned stream
attempts. An unrevised fit also pays for one complete audit. A revised
fit pays for the first audit and another audit of both passes.

## Limits

The ordering and timing heuristics depend on observed interventions.
Agreement on finitely many completions can conceal a distinguishing
suffix. Two parts that never separate in training stay together.
The predictor accepts new combinations of complete parts. It rejects a
partial part or a previously unseen bit in a selected column.
It cannot detect a missed dependency on an ignored field. Correctness
on unseen inputs requires further evidence.

Storage allows 128 input parts, 16 simultaneous states at a layer
per stream, up to 32 streams, and 8,192 states in total. Failure to fit
within those bounds or failure of the final audit rejects the model.
