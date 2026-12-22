# Adaptive prediction on paths and shared subtrees

[`adaptive::predict`](src/adaptive.spec.mkt) streams a unary path in
locals and stops once both clipped totals reach 255. At a fork that
still needs work it invokes [`dag::predict`](../README.md). Like that
entry point, it validates the complete slice and clears every supplied
score slot before returning. It accepts a missing root and returns
zero for both channels. A malformed graph, including an unreachable
backward link, or a wrong workspace length gives `valid: false` with
both channels zero.

Repeated queries on an immutable graph can amortize validation with
`prepare` followed by `ready`. The proof of the preconditions for
`ready` requires the entire input to stay forward-linked, the workspace
length to match, and all score slots to be zero. Every call restores
these conditions for the next one. Re-run `prepare` after a change
unless the caller can independently prove the required properties.

## Example

Both children of the second node refer to the same leaf. The
first channel saturates but the leaf still contributes twice to
the second channel.

```makoto
use walk::Node;
use dag::Score;

fn repeated() -> bool {
    let x = [
        Node { supply: 250, demand: 2, left: 1, right: 3 },
        Node { supply: 5, demand: 1, left: 2, right: 2 },
        Node { supply: 19, demand: 7, left: 3, right: 3 },
    ];
    let mut work = [Score { supply: 1, demand: 1 }; 3];
    let ok = adaptive::prepare(&x, &mut work);
    if !ok {
        return false;
    }
    let a = adaptive::ready(&x, 0, &mut work);
    let b = adaptive::ready(&x, 1, &mut work);
    a.supply == 255 && a.demand == 17 && b.supply == 43 && b.demand == 15
}
```

Depend on `adaptivefold` here, `dagfold` in the parent directory
and `induction` in `../../learn-inductive-visitors`. See
[`shared` and `saturated`](src/adaptive.mkt) for additional
examples including the first-channel cutoff and invalid input.

## Proof and work bound

The [probe](src/adaptive.mkt) starts with a depth budget equal to
the input length. That budget decreases even on an invalid cycle,
so the probe terminates before final validation. It carries two
clipped accumulators. For each channel, the initial recursive score
equals the clipped sum of its current accumulator and the remaining
recursive score. The [arithmetic lemmas](src/adaptive.proof.mkt)
prove this invariant for either choice of a single live child and
show why joint saturation ends the search even at a fork.

The probe declines to choose between two live children while either
channel is open. In that case a reverse table pass restarts at the
original root. This preserves multiplicity when two links share a
target, and also limits total work to one probe and one DAG pass.
Both entry points are O(n) worst case with n caller-owned two-byte
slots and constant additional storage. No recursive call, allocator
or traversal stack is needed at run time. The proof recursion is
erased. The [parent's machine-code audit](../audit/README.md) is
specific to its own build and supplies no numeric stack bound for
this package.

`predict` always performs complete validation and workspace cleanup.
`ready` costs only the inspected prefix length on unary paths or
joint saturation. In particular, it can return in constant time for
a saturated root. A long unary prefix followed by a fork may be
slower than calling `dag::predict` directly.

## Validation

The library replayed all 519 native obligations including dependencies.
All 36 tests and examples agreed in the interpreter, checked native,
ASan and TSan. Interpreter line coverage was 104/106. Three isolated
mutations each left open proof obligations. They stopped at saturation
of one channel, omitted workspace clearing, and returned a successful
probe after failed validation.

The [native benchmark](bench/README.md) compares the checked and
repeated-query paths, the original DAG evaluator and the DFS visitor.
