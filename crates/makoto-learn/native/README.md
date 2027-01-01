# Learning from whole scalar responses in Makoto

This source library fits a deterministic record-to-u32 function in native
Makoto. It uses active queries, so the provider must accept interventions.
It has no dependency on a Rust learning API or an operation catalogue.

For fixed labeled tables, [finite](finite/README.md) fits an empirical
predictor and [observed](observed/README.md) returns a word only on a
complete record match. [Bias](bias/README.md) learns how to rank splits
on a calibration block before fitting fresh records. [Relations](relations/README.md)
collects the observed answers for each projected key and abstains on
missing or conflicting entries. [Words](words/README.md) searches for
expressions predicting the entire u32 at once. [Radix](radix/README.md)
learns an arithmetic digit table shared across places with any number
of context columns that fit the table budget. [Votes](votes/README.md)
trains independent multiclass perceptrons on input and output symbols
with different groupings. [Factors](factors/README.md) searches input
groups jointly, deriving output divisors from whole label differences
and backtracking when the remaining quotient cannot be explained.
[Implications](implications/README.md) learns simultaneous rules over
raw storage observations, including relationships between pairs.
[Robust regression](robust/README.md) fits a single integer response
using input histograms and median updates from whole-label residuals.
[Joint tables](contrast/README.md) searches combinations of input
symbols without ranking fields by their correlation with the label.
Each response symbol learns an independent table at arbitrary input scales.
[Residual learning](residual/README.md) scans every field and adds signed
corrections to one whole-word prediction. Each correction can depend on
a conjunction of input tests and can carry across output positions.
[Sequence learning](sequence/README.md) estimates categorical transitions
from noisy examples and chooses a radix, input streams and optional
feedback by comparing complete predictions on reserved examples.
[History learning](history/README.md) fits a separate table for each
output position. It searches combinations of inputs at arbitrary
scales and predictions from anywhere in the preceding output.
[Growing trees](growth/README.md) tries successive numerical bases
and grows paths from all fields. Its exported model stores only
the splits and leaves selected during training.
[Whole-word partitions](partition/README.md) searches combinations
of complete scalar keys and assigns a whole-word formula to each
observed key. It minimizes rule storage plus whole-answer errors.
[Voting over empirical maps](ballot/README.md) ranks binary observations
and learns majority answers for tuples of increasing width. All widths
tying for the highest validation score vote equally.
[Whole-word equations](equations/README.md) fits a single wrapping
linear combination of multivalued input features by elimination.
It can sample a smaller system when the labels conflict.
[Categorical rule lists](cascade/README.md) consider every field
and learn when to answer or defer to another rule. Repeated fits
adjust each record's influence using its errors across the whole word.
[Intersections of transformed words](weave/README.md) use learned rotations,
mixing masks and whole-field conditions. A subset search minimizes
wrong complete words and can combine several overlapping factors.
[Streaming partition search](stream/README.md) scores full scalar values,
individual positions and pairs at each tree node. It retains the
current winner and uses storage derived from the example dimensions.
[Soft-margin classification](spectrum/README.md) fits affine scores on
signed features. A second pass can adjust row costs and field rankings
using errors and coefficients across the whole response.
[Growing categorical keys](mosaic/README.md) adds unsigned coordinates
to a flat lookup table for each base-four output symbol. Every field
remains eligible until no single addition improves leave-one-out credit.
[Shared Boolean operations](operations/README.md) solves for one operation
across a whole word using up to three fields. An optional second pass
allows isolated errors by enforcing a match in every adjacent pair.
[Periodic decision trees](periodic/README.md) learns separate trees on
arithmetic residues of full u64 inputs. A tree can use any number of
fields as the examples permit. Optional passes extend repeating routes
or refit on rows selected by disagreement with the first predictions.
[Prime root counts](../../../examples/learn-reciprocity/README.md) illustrates
two exact searches on integer tables. One infers the smallest supported
modulus. The other looks for a unique affine rule using the coefficients
of a product of two Dedekind eta functions. A separate
[proof checker](../../../toolchain/reciprocity/README.md) replays
certificates for the two all-prime statements.
[Affine hulls](hulls/README.md) learns whole-word maps from observed
XOR differences. It can intersect up to three maps in each of two
groups and compare predictions against noisy whole-word labels.
[Sequential covering](covers/README.md) learns overlapping conjunctions
of tests on any fields. It can group joint states of two positions
within a scalar and prune tests by checking complete training words.
[Categorical assignment](symbols/README.md) optimizes distinct roles
for three scalar fields by dynamic programming. It learns one shared
table of 16-valued symbols and abstains on tied or missing entries.
[Joint constraints](constraints/README.md) tests triples of independently
located base-four values. Each output place stores its own coefficients
and can abstain on unresolved combinations.
[Lexicographic thresholds](lexicographic/README.md) ranks comparisons
on complete records, evaluates every boundary in each resulting order
and adjusts the boundaries together to reduce whole-word errors.
These learners require no label provider for new inputs.

[Source-guided generation](guided/README.md) matches scalar reads in a
function to its record encoder and designs balanced training examples.
It can also learn scalar conversions from paired observations for the
lexicographic predictor.

[Helpers and indexed reads](paths/README.md) follows local function calls,
immutable bindings and array subscripts through the record encoder. It
generates a mixture of structured and pseudorandom examples and learns
projections for a standalone predictor.

[Periodic byte lookups](routing/README.md) gives each read a distinct
value and learns which input byte supplies each answer. It uses two
generated examples per payload to learn the selector and mapping.

[Grouped probes](probes/README.md) learns classes from observed responses
and measures simultaneous changes to fit a local quadratic model. Each
coordinate may affect both class membership and the numerical answer.

[Indexed reads](traces/README.md) observes the address during training
and covers each local byte domain completely. A frozen model combines
the learned address and response tables, including rare joint effects.

[Learning from final answers](partitions/README.md) extracts input
groups, a polynomial degree bound and optional equality conditions.
It learns the routing and joint response from whole-word labels without
tracing the index or covering entire byte domains.

[Redacted programs](templates/README.md) parses the index and response
expressions and removes operator identities and literal placements.
Final answers on generated objects determine a consistent assignment,
including for mixed keys and nested conditional expressions.

[Lookup synthesis](synthesis/README.md) keeps expression structure and
literal inventories inside source analysis. A separate solver learns
response regions and routing programs from the layout and 4N + 192
final answers on locally generated records.

## Binding the data source

Include these private source fragments in the module that owns the
data. The MK-15 example in the sibling checkout at
`research/learn_spots/responses/replay.sh` stages this arrangement.
It builds a separate Makoto executable using the ordinary compiler.

- Define `FIELDS: usize`, `TRAIN_ROWS: usize` and
  `PROFILE_SIZE: usize = TRAIN_ROWS + 1`. The last profile entry is zero.
- Implement `training_row(index: usize, layout: bool) -> [u64; FIELDS]`
  and `label(row: &[u64; FIELDS], layout: bool, task: u8) -> u64`.
  Return a u32 widened to u64. Both functions must be reproducible.
  Layout and task pass through to the provider.
- Include [landmarks](landmarks.mkt), [predict](predict.mkt),
  [profile](profile.mkt), [fit](fit.mkt) and optionally [export](export.mkt).
  The exporter needs the io capability.

Use a new model for each fit. Reject any failed step or replay mismatch.

```makoto
let mut model = empty_model();
let mut stats = observations();
let ok = fit(&mut model, &mut stats, layout, task);
if !ok { return false; }
let mut replay = observations();
let checked = audit(&mut model, &mut replay, layout, task);
if !checked || replay.errors != 0 { return false; }
export_model(&model);
```

For inference include only the field count, landmarks, predict and the
emitted source. Call `restore(&mut model)` once on an empty model, then
`predict(&model, &row)` per row. Compare the full u64 residue to the
expected value during evaluation. Out-of-range predictions are errors.

## Assumptions

The similarity starts at one. Each additional order multiplies the
previous value by the count of shared set bits and adds one. The
learner grows a basis from mislabeled examples, increasing the order on
a singular extension or a missed example. The combination across fields
uses the full Cartesian product. Limits are 65 landmarks per scalar and
16,384 responses per model. Failure can mean a missed dependency, an
unrepresentative profile, a singular pivot, or insufficient capacity.
An exact replay alone cannot establish behavior on unobserved records.
