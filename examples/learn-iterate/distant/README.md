# Inferring a start and an unknown threshold from isolated samples

The [Makoto learner](src/switching.mkt) fits this nonlinear integer update.

```text
x(0)     = seed
x(t + 1) = x(t) + 1    when x(t) < threshold
         = x(t) + 2    otherwise
```

Only the two step sizes and the comparison rule are fixed. Neither the
initial state nor the threshold needs a prior bound, a list of candidates
or a reading at tick zero. Each sample is an inclusive interval at an
arbitrary tick. The list may be unsorted, contain repeats or have no
consecutive observations. Every interval must hold. An outlier can make
the fit empty.

## Example

Observing 5 at tick 2 and 16 at tick 9 identifies the starting value 3
and threshold 8. The state first reaches 8 at tick 5, so the transition
from tick 5 to tick 6 is the first to add two. Tick 13 gives 24.

```makoto
use switching::Reading;

fn isolated() -> bool {
    let rows = [
        Reading { tick: 9, low: 16, high: 16 },
        Reading { tick: 2, low: 5, high: 5 },
    ];
    let b = switching::learn(&rows, true);
    if b.low != 3 || b.high != 3 {
        return false;
    }
    let w = switching::refine(&rows, b, b.low);
    if w.first != 5 || w.last != 5 {
        return false;
    }
    switching::forecast(b.low, w.first, 13) == 24
}

example isolated() admits true;
```

[More executable examples](src/switching.mkt) cover ambiguity, repeated
ticks, a negative threshold, contradictions, reversed input order and an
observation at `u64::MAX`.

## Reading the result

* Call `learn(&rows, true)` with at least one `Reading`. The inclusive
  interval `Band.low..=Band.high` contains exactly the possible seeds.
  If `low > high`, no trajectory fits. The `cap` field bounds the
  intercept of the faster segment. Keep it with the band.
* Given a candidate seed `x`, call `refine(&rows, band, x)` using the
  band for those unchanged rows, or `delays(&rows, x)` to fit afresh.
  The returned `Window.first` and `Window.last` are the earliest and
  latest possible switch ticks. A last tick of −1 means the switch may
  be arbitrarily late. The pair (1, 0) means this seed is impossible.
* For a positive switch tick `d` the threshold is `x+d`. For `d=0`,
  every threshold at or below `x` is compatible. Thresholds in this
  example are parameters of the update, so different threshold values
  can produce the same observable path.
* `forecast(x, d, t)` returns the state at tick `t` for that choice of
  seed and switch tick. One chosen trajectory need not represent every
  valid fit. For a fixed seed, increasing `d` can only decrease a future
  reading or leave it unchanged. An unbounded latest switch allows the
  lower forecast `x+t` at each finite `t`.

For example, intervals [10, 12] at tick 5 and [22, 24] at tick 12
allow all seeds from 0 through 7. At seed 5 the possible switch ticks
are 5 through 7. At tick 15 the trajectories therefore span 28 to 30.
At seed 4 the switch tick must be 4.

## Why the projection is exact

Write `d = max(0, threshold - x)` for the switch tick and `z = x-d`.
Then `z <= x`. The [induction in `explicit`](src/switching.proof.mkt)
proves the trajectory at every nonnegative tick is

```text
max(x+t, z+2*t).
```

Each upper reading `h` at tick `t` bounds both `x <= h-t` and
`z <= h-2*t`. Take the smallest of each bound over all rows. The first
is `Band.high` and the second is `Band.cap`.

For a lower reading `l`, both branches can reach at most `x+2*t`.
This requires `x >= l-2*t`. If `l-2*t > cap`, the faster branch alone
can never satisfy that reading, so strengthen the requirement to
`x >= l-t`. Take the largest required seed as `Band.low`.

[`complete` and `witness`](src/switching.proof.mkt) prove necessity and
sufficiency over mathematical integers. For every seed in the band,
choosing `z = min(x, cap)` works. To recover all other possibilities
at that seed, only rows with `x+t < l` impose a lower bound on `z`.
Intersect their bounds `z >= l-2*t` with `z <= min(x, cap)` and convert
back to `d = x-z`. The `exact` theorem proves that a threshold satisfies
every reading if and only if its switch tick belongs to the returned
window. The [contracts](src/switching.spec.mkt) define compatibility
using the original feedback recurrence.

Runtime ticks use `u64`, readings use `i64` and the learner widens
intermediates to checked `i128`. Bounds on the representation follow
from these types. For instance a single sample of `i64::MIN` at
`u64::MAX` admits a smallest seed of −46,116,860,184,273,879,038.
A forecast accepts a seed in [−5×10¹⁹, 10¹⁹], which includes every seed
returned from a nonempty fit, and any nonnegative `i128` switch tick.
The unbounded endpoint remains symbolic.

## Native benchmark

The pairwise reference (`fast=false`) tests each lower intercept against
the upper intercepts until finding a conflict or exhausting the data.
This can require quadratic work. The optimized learner uses the global
minimum already computed in its first pass. A second pass recovers
the lower endpoint. Each schedule computes the same band and uses
constant auxiliary space. `refine` needs one more pass for each selected
seed. `forecast` runs in constant time.

[The native driver](bench/src/main.mkt) checks each fit against a known
seed, switch tick and held-out value 17 ticks beyond the final reading.
It cycles through switch ticks 5, 6 and 7, changing the last observation
at every fit. The query case learns a band per group and compares
fitting afresh for each of 32 starts against reusing that band.

Three launches on a shared arm64 host used a 512 KiB process stack.
All 180 pairs had matching checksums. The table gives median wall time
in milliseconds for a whole batch. Each row pools 36 alternating pairs.

| Readings | Tick gap | Work per batch | Reference ms | Fast ms | Fast wins |
| ---: | ---: | --- | ---: | ---: | ---: |
| 4 | 7 | 131,072 fits | 4 | 3 | 22 |
| 32 | 7 | 16,384 fits | 111 | 3 | 34 |
| 128 | 7 | 4,096 fits | 406 | 3 | 36 |
| 128 | 10¹² | 4,096 fits | 350.5 | 3 | 36 |
| 32 | 7 | 1,024 groups of 32 queries | 5 | 2 | 32 |

Heavy contention makes the ratios volatile. For the 128-reading case
with a gap of 7, individual fast batches ran as long as 150 ms.
The dependable reduction comes from comparing every lower intercept
to the cached minimum. The 128-row fixture needs 128 such comparisons
instead of 16,258 pairwise comparisons. Both variants still compute the
upper limits, refine one seed and check the forecast. No schedule
loops over the missing ticks. The smallest workload tied seven times.

## Reproduction

Use the pinned Makoto 0.2 tools from the repository root.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
src=examples/learn-iterate/distant
p="$out/pkg"
b="$p/bench"
mkdir -p "$b"
cp -R "$src/src" "$src/Kamotsu.toml" "$p/"
cp -R "$src/bench/src" "$src/bench/Kamotsu.toml" "$b/"
for pkg in "$p" "$b"
do
    kamotsu --package "$pkg" fmt --check
    kamotsu --package "$pkg" proof-coverage --report "$pkg/goals.json"
    kamotsu --package "$pkg" test --native --sanitize --coverage-report "$pkg/lines.info"
done
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/distantbench"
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

The driver emits mode, row count, fits or groups, pair index, reference
milliseconds, optimized milliseconds and checksum. Mode 0 uses a gap of
7, mode 1 uses 10¹² and mode 2 tests threshold queries. Even pair indices
run the reference first.

Library replay covered all 325 obligations and the driver replay covered
all 417 including the library. Checked native, ASan and TSan results
agreed with the interpreter for 13 and 17 examples respectively. The
portable tests covered 104/104 executable library lines and 39/105
driver lines. Release runs also exercised timing and reporting. The
example above ran in a separate disposable application. A combined
negative control altering bound comparisons, endpoint handling and
prediction left seven goals open. Locked rebuilds matched the executable
and Ofuda byte for byte. Independent verification replayed all 417
obligations against the published sources without search or cache. This
local build used unreviewed specifications and the trusted S0 backend.
