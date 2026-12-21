# Learning covers with certified outputs

[Fit](fit.mkt) · [Point-label proposal](propose.mkt) · [Prediction](predict.mkt) · [Export](export.mkt)

This native Makoto library represents a function from anonymous scalar
records to u32. Each node describes a region of the input space and
some of the answer positions to obtain there. It writes the positions
already settled and sends the rest to complementary pairs of children.
There are two ways to construct this same representation.

## Learning with a stability check

Include predict, fit and export in the module containing the provider.
Define positive usize constants `FIELDS` and `TRAIN_ROWS`. Supply
the following deterministic functions.

- `field_masks(layout: u8) -> [u64; FIELDS]` gives the valid bit mask
  of every scalar, including fields the teacher ignores.
- `training_row(index: usize, layout: u8) -> [u64; FIELDS]` supplies
  complete objects. The learner selects a representative by cycling
  through the rows and applying the conditions on the current path.
- `label(row: &[u64; FIELDS], layout: u8, task: u8) -> u32` returns a
  whole answer. The provider must support interventions.
- `invariant_positions(row: &[u64; FIELDS], free: &[u64; FIELDS],
  layout: u8, task: u8) -> u32` returns a mask, with a one only where
  every completion agrees with the answer for `row`. Each one in
  `free` is independently unconstrained. Return zero when uncertain.

```makoto
let mut model = empty_model();
let mut stats = evidence();
let ok = fit(&mut model, &mut stats, layout, task);
if !ok { return false; }
export_model(&model);
```

A successful fit is sound conditional on the provider's guarantees.
An incomplete but sound stability check may cost more nodes or fail
to produce a model. A false positive can permit a wrong write. Use
an independent verifier where possible. Layout and task are opaque
identifiers, passed through to the provider.

## Why the cover works

The root requests the whole answer. At each node, only positions
certified over the entire current region can be copied from a point
label. To find a split, progressively restrict input bits to their
representative values by binary search over prefix length. An adjacent
pair of prefixes where the mask first settles some pending positions
identifies an input bit to test. These restrictions are temporary.
The two children inherit just the single new condition, clear or set.
Both must establish the requested positions again over their respective
regions. Sibling pairs only receive positions still unassigned.

For any input, exactly one branch of each applicable pair is active.
Induction over the finite cover gives exactly one certified write for
each output position. The search never identifies two partial records
on the strength of equal sampled answers. The predictor simply assembles
the disjoint writes. It returns `OUTSIDE` (2^32) if the active writes
overlap or leave a gap.

## Proposing from complete records alone

Include predict, propose and export with the two size constants and
`training_row`. Supply `propose(&mut model, layout, &answers)` with
the u32 labels for those rows in order. This function uses no
interventions, stability queries or access to the teacher.

On the examples matching a path, unanimous positions are tentative
writes. For a disputed position, find the first varying input bit that
is constant in one of the two response classes. One branch of that
test then has only one observed response at this position. Positions
choosing the same test share a pair of children. The routine can fail
if no such separator exists.

**A successful proposal is only a candidate.** Require an independent
whole-domain check before accepting it. Two teachers can agree on
every example and disagree elsewhere. No amount of checking the same
labels can settle which teacher the candidate represents.

## Use and limits

The model holds up to 8,191 nodes. Discard the partial model on failure.
Export requires io. For inference include just `FIELDS`, predict and the
generated source. Call `restore(&mut model)` on an empty model, then
`predict(&model, &row)` for each input. Validate the widened u64 response
before narrowing to u32. The evaluator assumes a structurally valid
model. A complete cover can grow exponentially when individual input
tests expose little about the final answer.
