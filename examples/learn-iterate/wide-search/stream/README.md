# Minimum hidden models in linear workspace

`stream::learn` jointly searches for an autonomous transition rule,
a fixed interval sensor, a hidden trajectory and a delay in every
reading window. It works for the same [single-orbit model](../README.md)
as `wander::learn`. The new proof covers both rejection of all sizes
through the cap and minimality of a fit.

Use the [replay extension](replay/README.md) to check a submitted fit
or eliminate all possible cycle lengths before opening the search.
Use the [older tape](../complete/README.md) when you need to inspect
individual reasons for rejection after the run.

## Example

Three readings at successive ticks are `0, 0, 1`. Two different
states must produce zero. Reusing the first one at the second tick
would repeat zero forever.

```makoto
use wander::Band;
use wander::Sample;
use wander::Visit;

fn main() -> u8 {
    let a = Band { lo: 0, hi: 0 };
    let b = Band { lo: 1, hi: 1 };
    let log = [
        Sample { first: 0, last: 0, value: a },
        Sample { first: 1, last: 1, value: a },
        Sample { first: 1, last: 1, value: b },
    ];
    let mut path = [Visit { state: 0, delay: 0, saved: a }; 3];
    let mut sensor = [a; 3];
    let mut ids = [0usize; 3];
    let m = stream::learn(&log, &mut path, &mut sensor, &mut ids, 3, true);
    if m.status == 2 && m.states == 3 { 0 } else { 1 }
}
```

Depend on `jointstream` at this directory and `widesearch` at its
parent. Give `path` and `ids` exactly one slot per sample. The length
of `sensor` is the inclusive state cap. `tried` counts row attempts,
including those of the successful orbit. The budget limits these
attempts. Lower bounds, rollback and validation also take time.

| Status | Meaning |
| --- | --- |
| 0 | Malformed input or failed internal check |
| 1 | No explanation within the cap |
| 2 | Minimum-size fit. Read the first `states` sensor entries and the returned visits. |
| 3 | Budget exhausted. Increase fuel to retry. |

One can spend zero attempts on a definitive rejection if a lower
bound already exceeds the cap. With `fast=true`, the search combines
[unit-gap conflicts](../unit/README.md) and [interval packing](../packing/README.md).
Both schedules check every conflict used to prune a subtree and apply
the exact [delay cutoff](../window/README.md), including at `usize::MAX`.

## What replaces the tape

Let L be the number of observations and C the state cap. The search
uses L visits, L indices and C intervals plus a constant number of
scalars. A visit saves the prior interval so a backtrack can undo one
intersection. No work array scales with the budget or number of
excluded branches. The search, rollback and conflict checks are
iterative. Proof recursion and the rival inputs disappear during ghost
erasure. On the measured 64-bit build the buffer fields take
`40L + 16C` bytes, excluding the input, slice descriptors and runtime
overhead.

The [public proof entry point](src/stream.spec.mkt) is `stream::certify`.
Its final three arguments are ghost values for an arbitrary competing
path, sensor and model. They have no preconditions and never guide
the executable. For **each** rival satisfying `wander::explains`,
a rejection proves `rival.states > C`. A fit proves
`result.states <= rival.states` as well as `wander::explains` for
the returned witness. `learn` calls this same routine with empty
ghost arguments. Code that needs to use the inequalities in its own
proof can call `certify` with a particular competitor, as in
[the boundary test](src/stream.mkt).

The [induction](src/stream.proof.mkt) works as follows.

1. Normalize each competing delay to a representative with the same
   destination. Visit sizes and cycle entries in increasing order.
2. At the rival's size and entry, the active prefix is either earlier
   lexicographically, or ties the rival's choices and hidden states.
   On a tie, the next attempted delay cannot exceed the rival's.
   A write to a path slot preserves the prefix before that slot.
3. On an empty intersection, find two disjoint readings at the same
   state. Every extension of that prefix would contradict a fixed
   sensor. A tied prefix is therefore impossible. Proof of rejection
   does not depend on trusting the cached intersection.
4. At a strictly earlier prefix the next sibling is safe to try.
   If all siblings are spent, the shorter prefix must itself be
   earlier. Strict order on the empty prefix is impossible, so
   exhausting a whole orbit rules out a rival at that orbit.

This is a proof of definitive answers. The number of branches can
still be exponential, and the machine-sized budget can be too small.
There is no proof here that a specific budget always reaches a
definitive answer. The conclusion concerns the observed trajectory
under the stated model. It cannot identify unreachable states or
guarantee the original teacher's behavior on new inputs.

## Reproduction

From the repository root with the pinned Makoto 0.2 tools, stage only
the library sources. The [native comparison](bench/README.md) adds
the tape, an independent oracle and the release commands.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan" KAMOTSU_JOBS=3
src=examples/learn-iterate/wide-search
for d in . packing window unit stream stream/replay
do
    mkdir -p "$out/$d"
    cp -R "$src/$d/src" "$src/$d/Kamotsu.toml" "$out/$d/"
done
for pkg in "$out/stream" "$out/stream/replay"
do
    kamotsu --package "$pkg" fmt --check
    kamotsu --package "$pkg" proof-coverage --report "$pkg/goals.json"
    kamotsu --package "$pkg" test --native --sanitize --coverage-report "$pkg/lines.info"
done
```

The library replayed all 1,561 goals. All 53 cases agreed in the
interpreter, checked native execution, ASan and TSan. Interpreter
coverage was 189/204 executable lines. In disposable copies, reversing
the state comparison, shortening a delay window, skipping a cycle
entry, reporting rejection at fuel exhaustion, overstating the size
bound and ignoring a delay each left a proof goal open.

In the [18-row test](bench/README.md#measuring-space-on-a-branching-rejection),
the search rejected with 752 bytes of buffer fields. The tape
required an additional 262,142 cells, or 16,777,088 bytes, and failed
one cell short. Each release launch checked 91,125 solver answers
against exhaustive small transition and sensor tables.
