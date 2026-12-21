# Streaming partition search from finite examples

[Fit](fit.mkt) · [Predict](predict.mkt) · [Export](export.mkt)

Learn a u32 function of complete u64 records. Each response position
has a categorical decision tree. At a mixed node the learner streams
possible ways of partitioning the examples. It keeps the cheapest
choice seen so far. The number of proposals examined does not
determine the storage required.

## Use

Combine the predictor and fitter with a repeatable
`training_row(index: usize, layout: u8) -> [u64; FIELDS]` and positive
usize constants `FIELDS` and `TRAIN_ROWS`. Supply a parallel
`[u32; TRAIN_ROWS]` label array. The fitter reads one complete row for
each index in the requested prefix and forwards the layout argument.

```makoto
let mut model = empty_model();
let report = fit_report(&mut model, &labels, count, layout);
if !model.ready { return false; }
let answer = predict(&model, &row);
```

Use 1 to 65,536 records within the table capacity. The upper bound
comes from the u16 identifiers for distinct scalar values in a column.
`fit` takes the same arguments and returns readiness. Invalid requests
clear readiness. A successful fit can make mistakes. The report gives
the number of input fields, partition scores evaluated across all nodes
(`tried`), maximum path depth in edges, and count of wrong complete
training words. `model.used` counts nodes including leaves.

For deployment, include the exporter and call `export_model(&model)`
with io capability. Combine the printed `restore` function with the
predictor and the two constants. Initialize an empty model and call
`restore(&mut model)` once. Prediction uses no training examples.

## Search

Each of the 32 trees starts with all training rows. At a node, store
the more frequent answer, with ties going to zero. A pure node is
finished. At a mixed node compare keeping the leaf with partitions
from **every field**.

* Each distinct complete u64 value gets a branch in the full-field
  partition. Values occurring just once are included.
* Each varying position supplies a two-way partition.
* Each unordered pair of varying positions within a field supplies
  a joint partition. There can be two, three or four occupied groups.
  The individual positions need no predictive power of their own.
  Constant positions only duplicate the unsplit or single partitions.

Choose the lowest local description cost. Ties keep the earlier
choice, starting with the leaf. There is no minimum group size,
accuracy cutoff, ranking shortlist or candidate budget. A split visits
all its nonempty children. Each child can select another field or
revisit any position in the same field. The predictor follows the
observed category and uses the current node's answer on an unseen key.
An unready model returns `None`.

## Description cost

For a group with p ones and q zeros, transmit the number of ones
and then the subset of rows carrying them. The ideal cost in bits is

```text
L(p, q) = log2((p + q + 1)!) - log2(p!) - log2(q!)
```

An empty group costs zero. A leaf costs L for its rows. A partition
costs the sum of its group costs plus a field reference of
`log2(FIELDS)` bits and a two-bit type charge. A single position costs
six additional bits and a pair costs `log2(2016)`, since a u64 has
2,016 unordered pairs. The fitter uses fixed-point log estimates with
12 fractional bits and prefix sums for log factorials. These choices
favor simpler splits. A weak split may lose to a leaf even if a deeper
tree could have explained the data.

## Storage and limits

The input cache transposes the raw u64 cells into 64 planes per
column, packing 64 records per block. A second index records equality
of complete values. The temporary hash table has twice the row capacity
plus one slot, with collisions checked against full values. Integer
masks and population counts accelerate counting over rows. They
supply no candidate word formulas to the predictor.

The scan reuses a row-sized histogram and at most 64 marginal counts.
It computes joint counts on demand. There is no list of proposed
pairs, formulas or rotations. The fitted model has space for
`2 * TRAIN_ROWS - 1` nodes per tree. With n rows there can be at most
n nonempty leaves. Each internal node has at least two children, so
at most n−1 internal nodes can be needed.

The input cache needs approximately ten bytes per scalar per row,
plus block padding. Allocate native stack space for that cache, the
model, scratch storage and the caller. The algorithm is greedy and
uses binary labels per output position. It can miss interactions across
fields if no field individually improves the cost. It makes no promise
about unobserved records.
