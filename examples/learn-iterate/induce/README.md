# Learning a nonlinear update from state transitions

[partition](src/partition.mkt) takes observations of `(x, y) → (y, z)`.
Each row supplies two exact signed 32-bit inputs and an inclusive interval
for `z`. A singleton interval is an exact observation. The caller supplies
no candidate functions, program bank, initial states, coefficients or
tree depth. Training discovers the number of regions, the axis and cut
at each split, and the admissible next values in each region.

The modeling assumption is a deterministic, piecewise constant update of
the last two values with axis-aligned regions. A query outside the training
grid follows the same cuts. Such extrapolation is a prediction. Finite
samples alone cannot identify an arbitrary teacher on unseen inputs.
Training needs complete transition pairs and assumes every output interval
is reliable. It does not infer hidden inputs, bridge unknown time gaps, or
discard outliers.

## A held-out trajectory

Here the signs disagree exactly when the next value is +1, with zero
grouped with negative values. The learner sees only four corners. It
splits first on `x <= 0` and then on `y <= 0` in both children. Starting
from `(0, 3)`, every input pair in the rollout is unseen. The generated
sequence is `1, -1, 1, 1, -1`.

```makoto
use partition::Node;
use partition::Sample;

fn main() -> u8 {
    let rows = [
        Sample { x: -4, y: -4, low: -1, high: -1 },
        Sample { x: 4, y: -4, low: 1, high: 1 },
        Sample { x: 4, y: 4, low: -1, high: -1 },
        Sample { x: -4, y: 4, low: 1, high: 1 },
    ];
    let mut t = [Node { axis: 0, cut: 0, a: 0, b: 0, low: 0, high: 0 }; 7];
    let mut label = [0usize; 4];
    let fit = partition::learn(&rows, &mut t, &mut label, true);
    if fit.status != 2 || !partition::audit(&rows, &t, fit.used) {
        return 1;
    }
    let mut path = [0i32, 3, 0, 0, 0, 0, 0];
    let filled = partition::rollout(&t, fit.used, &mut path);
    if filled != 7
        || path[2] != 1
        || path[3] != -1
        || path[4] != 1
        || path[5] != 1
        || path[6] != -1 {
        return 2;
    }
    0
}
```

The library's `noisy` example repeats this exercise with eight intervals.
Each label is uncertain in isolation. For example, `[-2,-1]` and `[-1,0]`
intersect at -1. The [driver](bench/src/main.mkt) also checks 12 unseen
points after learning an alternating sequence of 12 stripes. That case
grows to 23 nodes with 11 consecutive splits along one path.

## Using the learned tree

For `N` samples give `learn` exactly `N` scratch labels and up to `2N−1`
node slots. The labels need no initialization beyond providing storage.
Each split sends two disagreeing observations to different children,
so there can be at most `N` leaves. Smaller buffers work when the learned
tree fits. Only use the first `fit.used` nodes on success.

| `fit.status` | Meaning |
| --- | --- |
| 0 | Inconclusive. This includes empty data, inadequate scratch space, a mismatched label length or a failed internal consistency check. |
| 1 | Rows `fit.a` and `fit.b` have the same inputs with `a.low > b.high`. A reversed interval can witness its own contradiction. |
| 2 | Certified tree. Call `predict`, `rollout` or `audit` with `fit.used`. |

- `predict(&t, n, x, y)` returns the leaf index. Inspect its `low` and
  `high`. The sentinel `n` means the queried path was invalid. Use
  `audit(&rows, &t, n)` to check the entire tree against the original rows.
- `rollout(&t, n, &mut path)` uses the first two entries as seeds and
  returns the filled prefix length. It stops before an invalid step or
  a nonsingleton interval. The suffix and initial entries stay unchanged.
- The flat array doubles as a work queue during training. Internal
  nodes point strictly forward. Training and inference run iteratively
  with caller-owned memory. Inference takes time proportional to the
  visited depth and constant extra stack space.

## Learning and verification

In each region the largest lower endpoint and smallest upper endpoint
give the intersection. A nonempty intersection becomes a leaf with two
witness row indices. Otherwise choose the wider input separation between
the witnesses, breaking ties in favor of `x`, and split at its integer
midpoint. Endpoint ties use the first matching row. Row order may affect
the learned partition. This greedy procedure can produce unbalanced trees.

The pairwise reference (`fast = false`) seeks the largest disagreement
`low[i] − high[j]`. For a fixed lower endpoint the maximizing opponent
always has the smallest upper endpoint. `fast = true` reuses that witness
across all candidates. The [contracts](src/partition.spec.mkt) and
implementation prove both scans compute the specified endpoint folds
and the same improvement predicate. For `m` active rows among `N` samples
this reduces the scan from `O(mN)` to `O(N)` per region. Both paths pay
the same cost to route and audit the learned tree.

A successful fit requires a separate replay of all observations. The
[proofs](src/partition.proof.mkt) establish total routing for any query
on a well-formed tree and characterize each leaf's interval exactly.
Every permitted constant satisfies every row in that region. Conversely,
the two witnesses exclude every constant outside the interval. This
guarantee is conditional on the learned partition. The verifier checks
each singleton update before rollout writes it and proves preservation
of the initial entries and untouched suffix. Global minimality, success
of the search for every feasible dataset, and equality with a teacher on
unobserved states remain outside these contracts.

## Native measurements

Three launches with a 512 KiB stack each ran 12 pairs per workload,
alternating the first implementation. Timed batches include training,
certification, a five-step rollout and a checksum over all node fields.
All 108 pairs agreed. The driver exits unsuccessfully on a failed
control or a mismatch. Times are pooled medians per batch. Speedups
are medians of the 36 individual reference/optimized ratios.

| Data | Fits per batch | Reference ms | Optimized ms | Paired speedup | Faster pairs |
| --- | ---: | ---: | ---: | ---: | ---: |
| 8 noisy observations | 32,768 | 34 | 13.5 | 1.67× | 22/36 |
| 128 noisy observations | 1,024 | 212 | 3 | 61.83× | 36/36 |
| 32 exact stripes | 1,024 | 141.5 | 31 | 3.57× | 29/36 |

The shared host had high timing variance. For 8 rows the median
paired speedups by launch were 0.70×, 3.69× and 1.67×. The 128-row
optimized median spans only three ticks of the millisecond timer.
Treat these ratios as workload-specific measurements.

## Reproduction

Run from the Makoto checkout with the pinned 0.2 tools on `PATH`.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
src=examples/learn-iterate/induce
p="$out/pkg"
b="$p/bench"
mkdir -p "$b"
cp -R "$src/src" "$src/Kamotsu.toml" "$p/"
cp -R "$src/bench/src" "$src/bench/Kamotsu.toml" "$b/"
for pkg in "$p" "$b"
do
    kamotsu --package "$pkg" fmt --check
    kamotsu --package "$pkg" test --native --sanitize --coverage-report "$pkg/lines.info"
done
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/inducebench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha256"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
shasum -a 256 -c "$out/first.sha256"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/policy.toml"
kamotsu --package "$src/bench" verify --policy "$out/policy.toml" --unreviewed "$bin.ofuda" "$bin"
for trial in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$out/run$trial"
done
```

Each output row gives workload, sample count, fits, pair index, reference
ms, optimized ms and digest. The reference runs first on even indices.

Native replay accepted all 471 library obligations and 573 including
the driver. Checked native, ASan and TSan runs agreed with the interpreter
on 17 and 22 tests and examples respectively. None of the observed
example outcomes differed. Portable coverage was 206/215 library lines
and 114/165 driver lines. A combined negative control made routing strict,
reversed the endpoint comparison, relaxed containment and inverted the
ambiguity check. Six goals remained open. The locked build reproduced
the binary and Ofuda byte for byte. Independent verification replayed
all 573 goals against the published sources without search or a cache.
These are unreviewed specifications with the trusted stage S0 backend.
