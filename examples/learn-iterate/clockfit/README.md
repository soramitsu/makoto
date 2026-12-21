# Learning a feedback clock from missing timestamps

[`cadence`](src/cadence.spec.mkt) learns an arbitrary deterministic
transition on a finite set of state labels. Once it knows what a
single tick does, it can recover **all possible positive elapsed
times** between two observed states. No recurrence equation, cycle
length, candidate lag list or elapsed-time ceiling is supplied.

There are two kinds of evidence.

- Training rows identify individual ticks. Include at least one
  outgoing transition per state. Rows can be shuffled and repeated.
- Calibration pairs give a state before and after an unknown number
  of ticks. Independent episodes can be synchronized when they share
  the same elapsed time.

A single missing-clock pair often cannot distinguish one lap from
many. The result preserves that uncertainty through prediction.

## Worked example

The following nine states include a transient path, two cycles of
different lengths and a fixed point.

```text
0 → 4 → 1 → 7 → 3 → 7 → …
2 → 6 → 5 → 2 → …
8 → 8 → …
```

```makoto
use cadence::Row;

fn unknown_gap() -> bool {
    let log = [
        Row { before: 6, after: 5 },
        Row { before: 0, after: 4 },
        Row { before: 4, after: 1 },
        Row { before: 1, after: 7 },
        Row { before: 7, after: 3 },
        Row { before: 2, after: 6 },
        Row { before: 8, after: 8 },
        Row { before: 3, after: 7 },
        Row { before: 5, after: 2 },
    ];
    let mut m = [0usize; 9];
    let mut work = [0usize; 9];
    let ok = cadence::learn(&log, &mut m, &mut work);
    if !ok {
        return false;
    }
    let c = cadence::calibrate(&m, 0, 7, true, &mut work);
    let f = cadence::forecast(&m, c, 2);
    match f {
        Some(p) => c.first == 3 && c.period == 2 && p.a == 2 && p.b == 5,
        None => false,
    }
}
```

| Calibration pair | Positive elapsed times | Forecast from state 2 |
| --- | --- | --- |
| 0 → 1 | Exactly 2 | 5 |
| 0 → 7 | 3, 5, 7, … | Ambiguous. Times 3 and 5 give states 2 and 5. |
| 2 → 2 | 3, 6, 9, … | 2 |
| 2 → 8 | None | No forecast |
| 0 → 7 and 2 → 5 in the same gap | 5, 11, 17, … | 5 |

In the last row, the second episode requires times 2, 5, 8, … .
Only times 5 + 6k satisfy both episodes. The [`shared` example](src/cadence.mkt)
forms paired states. With nine labels in each episode, (0,2) has label
2 and (7,5) has label 68. Calibrating that single joint observation
gives the common clock. Replacing the second observation with 7 → 7
requires an even time and makes the pair incompatible.

## API and guarantees

- `learn(&rows, &mut m, &mut work)` uses dense state IDs in
  `0..m.len()`. Supply one scratch word per state. It checks every row
  and records a supporting row index for each successor. Conflicting
  outputs, missing states and invalid labels fail. Discard both
  buffers after failure. After success, reuse scratch for calibration.
- `calibrate(&m, before, after, fast, &mut work)` returns a `Clock`.
  A zero `first` means no positive time works. A positive `first` and
  zero `period` identify a unique time. Otherwise all times are
  `first + k × period` for any nonnegative integer k. Zero ticks are
  excluded even when the before and after states coincide. When a
  search fails, `prior` and `stop` identify the repeated state that
  proves no later hit is possible.
- `forecast(&m, clock, state)` returns `None` for an impossible
  calibration. Otherwise `a` and `b` are predictions after the first
  two admissible gaps, using the same gap twice for a singleton.
  If they agree, every later admissible gap gives that same answer.
  If they differ, they are two concrete witnesses. Other answers may
  also be possible. A forecast may use a different learned map when
  both systems use the same tick unit.
- `synchronize(&left, &right, &mut m, &mut coordinates)` builds a
  product map with `left.len() × right.len()` entries in each output.
  The label of (u,v) is `u × right.len() + v`. Use the returned map
  only on success. Additional episodes can be combined in the same
  way. Storage grows multiplicatively.

The [proofs](src/cadence.proof.mkt) cover arbitrary finite deterministic
maps. `unique` identifies each learned transition among all maps on the
same labels satisfying the one-tick rows. `complete` gives both directions
of clock membership for every positive mathematical time, including
times larger than a machine word. `simultaneous` proves the product
clock accepts exactly the times satisfying both observations. The
`unanimous` and `ambiguous` lemmas justify the forecast classification.

This assumes exact observations, full one-tick coverage of a closed
finite state space and a stationary update. It cannot infer the
duration of a tick in seconds, reconstruct unobserved successors or
separate hidden states sharing the same label. It reports every
compatible duration in ticks under the learned update.

## Search cost

The [learner](src/cadence.mkt) fits the transition table in O(rows +
states). Calibration finds the first positive hit, then the first
positive return to the destination. A timestamp array detects a repeat
without a hit. Its occupied count increases by one for every new
state, so the scan must stop by the next step after the array fills.
The proof uses this count. The executable only checks the current slot.

With `fast=true`, the scan carries the current state forward, taking
O(n) time and O(n) scratch for n states. The reference restarts each
candidate duration from the original state, taking O(n²) time.
Forecasting advances by `first` and then `period` with constant extra
space. These numbers stay small for clocks computed on small maps
even when admissible times are unbounded.

## Native benchmark

The [driver](bench/src/main.mkt) learns from reverse-ordered training
rows, then times calibration, prediction on an independent three-state
cycle, validation and checksumming. Learning and construction of
the product map precede timing. Each calibration changes the starting
state. Both schedules must return the expected clock and forecast,
including a failed calibration for the incompatible case.

These are median batch times on macOS arm64 from three runs with
12 alternating-order pairs per workload. Each run used a 512 KiB
stack limit. All 144 paired checksums agreed.

| States | Experiment | Calls | Replay ms | Optimized ms | Successor steps per call, replay / optimized |
| ---: | --- | ---: | ---: | ---: | ---: |
| 16 | Ambiguous forecast | 131,072 | 212.5 | 29 | 304 / 64 |
| 64 | Ambiguous forecast | 16,384 | 455.5 | 14.5 | 4,288 / 256 |
| 128 | Incompatible calibration | 16,384 | 994.5 | 3.5 | 8,256 / 128 |
| 255 | Synchronized return, unique forecast | 2,048 | 1,132.5 | 3 | 65,790 / 1,020 |

For an n-state cycle the two searches together take n(n+1) successor
steps when replayed and 2n with reuse. Both schedules then take 2n
steps for the forecast. In the incompatible case a 127-state cycle
cannot reach the isolated fixed point, so calibration detects a
repeat at step 128 and no forecast is issued. The product of the
15- and 17-state cycles returns to its starting state after 255 ticks.
The host was contended and the timer resolution was 1 ms. At 255
states replay varied from 384 to 1,452 ms and the optimized schedule
from 2 to 101 ms. Work counts
are more reproducible than raw timing ratios.

## Verification and reproduction

The library replayed 553/553 proof obligations. The benchmark including
its dependency replayed 631/631. Checked native, ASan and TSan agreed
with the interpreter on 15/15 and 17/17 tests and examples respectively.
Portable tests covered 165/175 library lines and 43/126 driver lines.
The timed runs exercised the clock and printing paths separately.
The worked example ran in a separate consumer. Nine disposable
mutations to row validation, hit times, cycle witnesses, period,
forecasting, product validation and three theorem conclusions left
ten open obligations.

The locked release reproduced the executable and Ofuda. Independent
verification against the published source replayed all 631 objects
without cache or proof search and reproduced the executable bytes.
This is a local unreviewed stage S0 rehearsal with a trusted native
backend.

From the repository root, use the pinned Makoto 0.2 tools and a
temporary copy. The log check also rejects example outcomes that
differ from the stated value.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
src=examples/learn-iterate/clockfit
p="$out/clockfit"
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
bin="$b/target/release/clockfitbench"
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
