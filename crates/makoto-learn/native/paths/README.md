# Generating training examples through helpers and indexed reads

These native Makoto source fragments extend the direct scanner in `guided`.
They take a local entry point and its record encoder, find the input columns
it might read and generate full objects for labeling. The fitting and
prediction stages need no access to the teacher. The classroom example in
the sibling checkout is `research/learn_spots/paths/replay.sh`.

## Planning

Include `guided/readset.mkt` for its tokenizer and `ReadSet`, then
[codec.mkt](codec.mkt) and [analyze.mkt](analyze.mkt). Set `FIELDS` to the
record length. Supply the source module, the encoder and an entry name as
byte slices. The entry takes one object. The codec source should contain its
size constants followed by one record encoder.

```makoto
let reads = trace_reads(&source, &codec, b"query");
if !reads.valid || reads.count > FIELDS { return 1; }
let n = design_rows(&reads.fields[0..reads.count], &limits);
```

The analyzer walks only functions reachable by named calls. Each call binds
actual origins to its own parameters. Immutable aliases can carry objects,
arrays, scalar indices and ranges through further calls. A trailing value
can carry an origin back to the caller. The scan includes both branches of
a conditional. An explicit return makes a helper's scalar result unknown
for index narrowing. It retains the reads that computed that result.

The encoder must assign directly to `row`, optionally widening to `u64` or
encoding a flag with 1 and 0. Arrays use contiguous literal copies starting
at element zero or a nonnested loop starting at zero. Both the input
subscript and the destination offset must use the loop variable. Bounds
may be decimal literals or named `usize` constants defined as products of
literals. A record column can have only one writer.

A literal subscript selects a single column. A final unsigned remainder
by a positive decimal literal includes the possible in-range elements.
An unknown scalar selector includes the whole mapped array. This is
a conservative sampling choice. It does not prove the teacher is safe
to execute. Only run trusted, deterministic, compilable functions on
inputs for which they are defined.

The scanner supports a subset of Makoto. It has 128 live bindings,
128 bytes per path and 48 nested expression or call levels. Unsupported
forms include mutable aliases, indirect calls, recursion, contracts in
reachable signatures and encoders that compute transformed values.
Check `valid` before consuming a plan. The compiler separately checks
the source that will label examples.

## Generation and fitting

Include `guided/design.mkt` for `design_rows` and `vary`. Define `READS`,
`READ_COUNT` and `TRAIN_ROWS` from the plan. The application supplies
`input_record(i, balanced)` to construct a complete record, varying the
planned fields with `vary` when balanced, and generating ordinary random
objects otherwise. [inputs.mkt](inputs.mkt) selects the mode for each row.
Mixed generation replaces the all-zero and all-one group with ordinary
objects when there are at least four groups. One full label per record
comes from calling the local entry point.

[fit.mkt](fit.mkt) consumes `select_inputs` projections of the generated
records, the generated `u32` labels and the array of scalar maxima.
The last argument to `fit` enables a second search pass. For each output
bit, try one bit from each discovered scalar. For unresolved outputs,
allow one of the scalars to contribute a second bit. Each accepted
projection must observe every joint pattern and give a consistent answer
for that position. The first match wins. If any output remains unresolved
the fitter returns `None`. Enumeration grows with the product of the
scalar widths. Generating examples costs at least 2^k rows for k columns.

[export.mkt](export.mkt) writes a `restore()` function. The frozen
[predictor](predict.mkt) needs only the plan constants, the restored
model and an encoded object. It uses the fitted masks and packed answer
table. Neither teacher code nor training labels enter prediction.
The finite fit can still fail away from the observed inputs.
