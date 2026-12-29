# Unified S1 package check

[Unified.check](Unified.lean) takes a bound, a model of the arithmetic
kernel, the prelude and a package containing Core bytes, Ofuda bytes
and named evidence files. Its result does not depend on any inventory,
goal, selector or signed matrix supplied by the caller. The concrete
audit uses bound 64 and `Example.kernel`.

## Why the domains are disjoint

The checker looks only at Core and the bound when deciding whether to
use the mixed counter checker. The decision is made before inspecting
a single certificate. The other route uses the [existing dispatcher](AGGREGATE.md)
for fixed aggregates, scalars and whole-word ownership.

* `Unified.selects` shows that every successful
  [mixed replay](CounterMatrixPacket.lean) selects the mixed route.
* `Unified.excluded` proves that successful recognition of the mixed
  program rules out the old checker for **every** previous bound,
  arithmetic model, prelude and choice of evidence for that Core.
  The type table requires aggregate handling. The counter declaration
  at slot 9 returns a 16-bit value, while the old aggregate interface
  admits only unit results.
* `Unified.exactUnion` proves that a successful run is equivalent to
  success of either constituent checker. This preserves every earlier
  acceptance. A failed witness cannot cause a switch to another checker.
* `Unified.sound` gives a unique Core projection and the matching
  package theorem. `Unified.excludes` rules out acceptance when that
  conclusion fails for a projection.

The [earlier guarantees](Aggregate.lean) cover scalar, whole-word loan,
box and fixed-array procedures. The [mixed guarantees](CounterAll.lean)
include the unit entry, all ordinary declarations, dispatch, the
two scalar procedures, cut completion and the nested loop simulation.
The [generator](COUNTER-GOALS.md) computes ordered statements, raw
syntax and metadata from Core. The integrated checker also computes
matrices from that syntax, authenticates the evidence ledger and
checks the conclusions of the selected rules. For direct arithmetic
the entailment concerns the projected premises and claim. Bounds and
congruence use the proved numerical inequality with the indicated
equality and length hypotheses. The separate 80 direct proofs in the
goal archive establish the full original propositions on the three
mixed releases.

## Results

The [VM](UnifiedVM.lean) ran the same checker over 37 distinct Core
files and 37 distinct Ofudas with the evidence files in both orders.
It rejected an empty Core, a trailing zero in Core, a damaged Ofuda
and removal of the first receipt on each package. All 148 checks
failed closed. The 273 receipt occurrences use 245 distinct payloads.

| Selected route | Packages | Ordinary declarations | Receipts |
| --- | ---: | ---: | ---: |
| Scalar | 12 | 30 | 81 |
| Whole-word ownership | 17 | 49 | 99 |
| Fixed aggregates | 5 | 14 | 13 |
| Mixed counters | 3 | 21 | 80 |
| Total | 37 | 114 | 273 |

The 37 releases form the earlier qualification census. The theorem
ranges over arbitrary inputs accepted by the four routes. The census
does not measure coverage of all Makoto programs. Arbitrary Core can
include other combinations of field moves, nested loans, recursion,
destruction, intrinsics and control flow. Extending the semantics and
connecting it to the production interpreter remain open S1 work.

## Reproduce

Run from the repository root with `KAMOTSU` set to a compiler built
from this checkout. The [Makoto driver](../../../native/s1_counter_proof)
checks the four routes and keeps the original package order when
matching VM verdicts. The archive comparison checks
all module and script identities, parent reports, the regenerated goal
archive, package and payload identities and the census. It does not
execute Lean. The `--matrices` path defaults to the `core-matrices`
directory beside `core-goals`.

```sh
e=target/services-02
set -- --bundle "$e/qualification-sail-20261221/s1" \
  --parent "$e/qualification-inner-20261221/s1" \
  --loans "$e/qualification-effects-20261221/s1" \
  --boxes "$e/qualification-effects-20261221/boxes" \
  --agreement "$e/qualification-effects-20261221/agreement" \
  --integrated "$e/qualification-integrated-20261222/core" \
  --dispatch "$e/qualification-dispatch-20261221/s1" \
  --aggregates "$e/qualification-concrete-20261222/core" \
  --recognized "$e/qualification-retry-20261221/recognized-release" \
  --counters "$e/qualification-concrete-20261222/core-counters" \
  --goals "$e/qualification-closure-20261222/core-goals"
bash formal/lean/audit/S1/unified.sh "$@" \
  --archive "$e/qualification-closure-20261222/core-unified"
```

A fresh replay needs Lean 4.30.0 and `leanchecker`. It checks 456
parent modules and then rebuilds the three mixed matrix modules and
the dispatcher. It audits 55 and 27 theorem declarations respectively
and checks three transitive dependency sets. Repeated `--checked TREE`
options allow reuse of the earlier object directories after verifying
their source text. The recorded run trusted the freshly checked goal
and aggregate object trees in this way.

```sh
work=$(mktemp -d)
bash formal/lean/audit/S1/unified.sh "$@" \
  --work "$work/replay" --jobs 2
```
