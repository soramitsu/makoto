# Stack-bounded inference on shared subtrees

Use [`dag::fill`](src/dag.spec.mkt) when a model reads a forest
with shared descendants. A reverse pass computes the two clipped
channels at **every** root. [`dag::predict`](src/dag.mkt) returns
one root and clears the caller's entire supplied score slice on
both success and failure.

The caller lends a slice of [`walk::Node`](../learn-inductive-visitors/src/walk.spec.mkt)
and one `Score` per node. Both entry points need no allocator,
recursive calls, traversal stack, reference counts or ownership
transfers. They take O(n) time, two payload bytes per slot for
the result table and O(1) additional space. Provide the storage
before entering the evaluator. A large local array in the caller
would still consume stack.

## A shared leaf

```makoto
use walk::Node;
use dag::Score;

fn example_sum() -> bool {
    let tree = [
        Node { supply: 1, demand: 8, left: 1, right: 1 },
        Node { supply: 3, demand: 7, left: 2, right: usize::MAX },
    ];
    let mut slots = [Score { supply: 99, demand: 99 }; 2];
    let answer = dag::predict(&tree, 0, &mut slots);
    answer.valid && answer.supply == 7 && answer.demand == 22
        && slots[0].demand == 0 && slots[1].supply == 0
}
```

Both edges count. The pass evaluates the child once and adds
its result twice. Supply and demand saturate independently at
255. An out-of-range child or root contributes zero.

For a full table, call `dag::fill(&tree, &mut slots)`. On success,
read any root directly from `slots`. If it returns false, discard
the entire table. It can contain a valid suffix from before the
rejected edge. The single-root API always clears all the supplied
slots, including on a length mismatch.

## Domain and proof

A child in the table must have a strictly larger index than its
parent. This is a topological ordering with parents first. Every
node is checked, even if the root has already saturated or cannot
reach the offending node. Self-links, backwards edges and a wrong
slot count reject the call. An empty table with zero slots is valid.

The [induction](src/dag.proof.mkt) uses n − i as the maximum
number of nodes on any path from index i. A child j > i has
n − j ≤ n − i − 1. The `stable` lemma therefore permits any
two scoring depths at least n − i, including at skipped indices.
`insert` extends a previously proved suffix by one slot. Each
slot is exactly `walk::value` for both channels. The public
`deep` lemma gives equality at any greater depth. The recursive
specification and these proof calls are erased.

The [iterative visitor](../learn-stack-visitors/README.md) remains
useful for shallower requests, cyclic inputs, arbitrary index order
and early saturation. It can traverse one path per occurrence of
a shared node. In a chain of n nodes where both links name the
next node, full unfolding has 2ⁿ − 1 visits. The table takes n
rows even if the second channel never saturates.

This supplies a different execution path for models that can
use the indexed representation. The result starts with borrowed
storage. It leaves conversion from boxes, provisioning, eventual
storage release, kernel behavior and deployment stack capacity
outside the proof. No endpoint in the XNU inventory is discharged
by switching the inference path.

## Choosing a visitor

The [adaptive visitor](adaptive/README.md) streams unary paths and
stops when both channels saturate. It uses the reverse pass when
it encounters a fork that still needs evaluation. For many roots
of one immutable input, `prepare` and `ready` let callers reuse
validation. See the [native comparisons](adaptive/bench/README.md)
for the tradeoff on shared graphs. The compiled stack bound for
the original reverse pass applies only to the audited binary.

## Validation

The library replayed all 300 native proof obligations. All 25
examples and tests agreed in the interpreter, checked native build,
ASan and TSan. The interpreter covered 55 of 58 executable lines.
Three isolated changes each left an open proof obligation. They
read the left slot in place of the right, allowed a self-link and
omitted cleanup after a rejected prediction.

The [clock-free audit](audit/README.md) isolates generated
prediction and cleanup from the timing and allocation harness.

The [benchmark and reproduction commands](bench/README.md) cover
shared descendants, nonconsecutive links, a long path and an
early-saturation control. The baseline always computes the same
two-byte score on these input families.
