# Learning a hidden orbit from interval readings

[`widegap`](src/widegap.spec.mkt) takes one sequence of signed i64
intervals. It learns a deterministic sampled state machine and its
stationary sensor from that sequence alone. It requires no transition
log, state labels, sensor calibration, candidate update functions or
upper limit on elapsed ticks. Slice lengths set the available storage.
There is no fixed state count or bit mask width.

For **−4, 9, −4** the smallest compatible machine has two sampled
states. It must alternate and predict **9**. Allowing a third state
adds trajectories that predict **−4**. These two readings are the
entire forecast set. A value such as 0 between them is impossible.
The [tests](src/widegap.mkt) check both size caps, both search
schedules and the gap between the two predictions.

## What the clock permits

Consider any finite deterministic machine with a hidden initial
state, a one-tick update F and a single unknown positive integer
delay d between readings. Sampling replaces F by the deterministic
update F^d. List the sampled states in first-visit order. The first
repeat determines a transient prefix followed by a cycle. There are
n distinct sampled states. The cycle has some period p from 1 to n.
The resulting machine starts at 0, increments until n−1 and jumps
back to n−p. Each state has one unknown i64 sensor value. Many
states can emit the same value.

Conversely, every such sampled orbit is itself a possible one-tick
machine with d = 1. Therefore the minimum n over these orbits is
also the minimum possible number of physical states when all positive
gaps are allowed. The real machine can have additional unseen states.
The learned period is in **samples**. It does not identify elapsed
ticks, original labels or off-trajectory updates. The argument
requires a stationary sensor and a fixed sampling interval. It does
not cover independent timing jitter or inputs that control the update.

## Example

The first case has one transient state and a two-cycle. The fourth
reading is missing. Later evidence forces its value to 3. The next
reading may be any integer in [−3, −1]. Choosing −2 reconstructs
the sensor vector [−9, 3, −2]. The second case uses 97 distinct
readings. A cap of 96 fails. A cap of 97 fits, with possible next
readings from 0 through 96.

```makoto
use widegap::Reading;
use widegap::Fit;

fn masked() -> bool {
    let r = [
        Reading { lo: -9, hi: -8 },
        Reading { lo: 1, hi: 4 },
        Reading { lo: -3, hi: -1 },
        Reading { lo: i64::MIN, hi: i64::MAX },
        Reading { lo: -5, hi: -1 },
        Reading { lo: 3, hi: 3 },
    ];
    let mut s = [Reading { lo: 0, hi: 0 }; 6];
    let mut rows = [Fit { states: 0, lo: 0, hi: 0 }; 3];
    let mut model = [0i64; 3];
    let m = widegap::fit(&r, true, &mut s, &mut rows);
    let a = widegap::extreme(&rows, true);
    let b = widegap::extreme(&rows, false);
    let outside = widegap::realize(&r, 2, -4, &mut model);
    let yes = widegap::realize(&r, 2, -2, &mut model);
    m == 3
        && rows[0].states == 0
        && rows[1].states == 3
        && rows[2].states == 0
        && rows[1].lo == -3
        && rows[1].hi == -1
        && a == 2
        && b == 2
        && yes
        && !outside
        && model[0] == -9
        && model[1] == 3
        && model[2] == -2
}

fn distinct() -> bool {
    let mut r = [Reading { lo: 0, hi: 0 }; 97];
    let mut i = 0usize;
    while i < 97
        invariant i <= 97
        decreases 97 - i
    {
        r[i] = Reading { lo: i as i64, hi: i as i64 };
        i = i + 1;
    }
    let mut s = [Reading { lo: 0, hi: 0 }; 97];
    let mut rows = [Fit { states: 0, lo: 0, hi: 0 }; 97];
    let mut model = [0i64; 97];
    let small = widegap::fit(&r, true, &mut s, &mut rows[0..96]);
    let m = widegap::fit(&r, true, &mut s, &mut rows);
    let a = widegap::extreme(&rows, true);
    let b = widegap::extreme(&rows, false);
    let yes = widegap::realize(&r, 97, 0, &mut model);
    small == 0
        && m == 97
        && a == 97
        && b == 1
        && rows[96].lo == 0
        && rows[0].hi == 96
        && yes
        && model[0] == 0
        && model[96] == 96
}
fn main() -> u8 {
    let a = masked();
    let b = distinct();
    if a && b { 0u8 } else { 1u8 }
}
```

## API

- Use equal endpoints for exact readings and the full i64 interval
  for a missing sample that still takes one place in the sequence.
  A reversed interval makes the entire trace infeasible.
- `fit(&r, true, &mut scratch, &mut rows)` uses a scratch slice of
  `Reading` with length L equal to the number of samples. The
  `Fit` output length C sets the state cap. The result is the
  minimum feasible size or zero if there is no model under the cap.
  Use `false` to run the direct reference schedule. For a valid
  trace, C = max(1, L) always suffices to find the global minimum.
- For a period p, inspect `rows[p−1]`. If `states` is zero the
  period is impossible under C. Otherwise every size n from
  `states` through C is feasible, with transient length n−p. The
  inclusive interval `[lo, hi]` contains exactly the next readings
  possible across those sizes for this p. Take the **union** of all
  feasible rows. For forecasts at the smallest size only, rerun
  with C set to the positive minimum.
- `extreme(&rows, true)` and `extreme(&rows, false)` give periods
  attaining the lowest and highest forecasts. A zero means no
  predictions. Otherwise compare the first period's `lo` with the
  second's `hi`. Equality means a forced forecast. When unequal,
  each endpoint supplies a different witness, even if the periods
  agree.
- `realize(&r, p, y, &mut sensor)` reconstructs a complete sensor for
  period p and next reading y at exactly `sensor.len()` states.
  The size C works for any y in a feasible row's interval. A smaller
  size can impose tighter constraints. Consume the output only on
  success. The function rejects impossible periods and predictions.

The cap defines the prediction question. If C exceeds L, the next
sample may come from a previously unvisited state whose sensor can
be any i64. Without size or other modeling assumptions a nonempty
valid trace alone cannot force the future.

## Algorithm and proof scope

For each period p, form the interval B[j] by intersecting reading
j with B[j+p], using the full i64 interval past the end. An empty
intersection invalidates every cycle starting at or before j. A
right-to-left scan stops at the first such j. The minimum transient
length is j+1, or zero if all intersections succeed. All earlier
states are visited once and only need valid input intervals.
Testing just adjacent overlaps would miss contradictions such as
[0, 1], [1, 2], [2, 3] at period one with one state.

The [native proofs](src/widegap.proof.mkt) begin with the canonical
sampled orbit. The reduction from an arbitrary one-tick machine to
this form is the mathematical argument above.

- `sizes` proves the threshold for every period and size under the cap.
  The `least` contract requires a positive reported minimum to occur
  in a row and to bound all feasible rows from below.
- `necessary` shows that every concrete sensor map explaining all
  readings has a feasible predicted value. `realize` proves the
  converse by constructing a map for every admitted integer.
- `lift` and `exhaustive` show that growing a transient at fixed
  period up to C retains every smaller model's forecast. Conversely,
  the cap itself is allowed. Thus `exact_row` gives the whole
  period-specific prediction set. `envelope` bounds all forecasts,
  and `endpoints` proves both extremes are attainable.

The optimized scan reads B[j+p] directly from scratch. The reference
recomputes that suffix by stepping forward from j. Across C periods
the optimized algorithm takes O(L + C + LC) worst-case time and
O(L + C) storage including the output. The reference can additionally
take O(L² log(C+1)) time. Runtime loops use constant call depth.
`realize` scans disjoint sensor chains in O(L + n) time.

## Native benchmark

The [driver](bench/src/main.mkt) uses a state cap of 96 and masked
or partial readings before a suffix of 96 exact sevens. Every period
survives the complete scan. Its minimum size is the period and its
only forecast is 7. Each timed solve checks the minimum, both
extremes and every row, then hashes the rows. Scratch allocation and
trace generation are outside the clock.

The table reports median milliseconds per batch across three macOS
arm64 release runs at a 512 KiB stack limit. Each run alternated
execution order over 12 pairs per size. All 108 paired checksums
matched.

| Samples | Solves | Direct ms | Optimized ms | Faster pairs | Intersections per solve, direct → optimized |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 128 | 256 | 109.5 | 9.5 | 30/36 | 48,740 → 12,288 |
| 512 | 64 | 389.5 | 4 | 35/36 | 699,573 → 49,152 |
| 2,048 | 8 | 617.5 | 2 | 36/36 | 10,892,234 → 196,608 |

The host was busy and the timer resolution was 1 ms. At 2,048
samples direct batches ranged from 181 to 1,108 ms and optimized
batches from 1 to 180 ms. The operation counts are independent of
host load. For each period p and each j from 0 through L−1, direct
replay takes 1 + floor((L−1−j)/p) intersections. The optimized
schedule takes one.

## Verification and reproduction

The library replayed 593/593 native proof goals. The driver including
the library replayed 643/643. All 14 library tests and examples and
all 15 in the benchmark package agreed across the interpreter,
checked native code, ASan and TSan. Coverage was 181/185 executable
library lines and 21/84 driver lines. The timed runs separately
exercised the clock and output code. The example above also ran as a
standalone release consumer with a 512 KiB stack. A disposable copy
with ten simultaneous changes to intersections, rejection, size and
endpoint comparisons, sensor assignment and theorem conclusions left
20 proof goals open.

The locked release rebuilt the same binary and Ofuda. Independent
verification against the published sources regenerated all 643
obligations, replayed without cache or search and reproduced the
binary byte for byte. This is an unreviewed local rehearsal at
stage S0 with a trusted native backend.

Use the pinned Makoto 0.2 tools on PATH and a temporary copy from
the repository root. The extra log check rejects differences between
observed outcomes and those stated in examples.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
src=examples/learn-iterate/wide-clock
p="$out/wide-clock"
b="$p/bench"
mkdir -p "$b"
cp -R "$src/src" "$src/Kamotsu.toml" "$p/"
cp -R "$src/bench/src" "$src/bench/Kamotsu.toml" "$b/"
for pkg in "$p" "$b"
do
    kamotsu --package "$pkg" fmt --check
    kamotsu --package "$pkg" proof-coverage --report "$pkg/goals.json"
    kamotsu --package "$pkg" test --native --sanitize --coverage-report "$pkg/lines.info" > "$pkg/tests.log" 2>&1 || { cat "$pkg/tests.log"; exit 1; }
    cat "$pkg/tests.log"
    if grep -q 'result differs' "$pkg/tests.log"; then exit 1; fi
done
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/wideclockbench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha256"
kamotsu --package "$b" build --release --native-proofs --unreviewed --locked
shasum -a 256 -c "$out/first.sha256"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/policy.toml"
kamotsu --package "$src/bench" verify --policy "$out/policy.toml" --unreviewed "$bin.ofuda" "$bin"
for trial in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$out/run$trial"
done
```
