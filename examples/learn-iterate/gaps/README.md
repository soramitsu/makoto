# Learning quadratic feedback from isolated samples

[`bridge::learn`](src/bridge.spec.mkt) fits one episode of the integer
recurrence `u(t+2) = u(t+1)² + k − u(t)`. Supply candidate offsets `k`,
two trusted readings at `t` and `t+2`, and optional interval readings
at any ticks. The learner infers the missing middle value and hence
both initial values. It needs neither a list of initial states nor
consecutive measurements.

## Worked example

[`sparse`](src/bridge.mkt) uses four observations, all at even ticks.

| Tick | Observed value | Use |
| ---: | --- | --- |
| 2 | 2 | Trusted |
| 4 | 7 | Trusted |
| 6 | [2108, 2110] | Interval |
| 8 | [0, 1] | Corrupt |

The offset candidates are −7, 0, 4 and 9. Allow one interval miss.
The missing value `y = u(3)` satisfies `y² = 2 + 7 − k`.

| Offset | Possible `u(3)` | Predicted `u(6)` in the same order |
| ---: | --- | --- |
| −7 | 4, −4 | 1430, 2102 |
| 0 | 3, −3 | 2109, 2697 |
| 4 | None | — |
| 9 | 0 | 3366 |

All miss the damaged reading at tick 8. Only `k = 0` and `y = 3`
match tick 6, giving the unique start `(−1, 1)`. The held-out
odd tick 5 is **46**. A zero-miss budget excludes every hypothesis.
The following fragment uses the same inputs inside module `bridge`.

```makoto
let bank = [-7i64, 0, 4, 9];
let h = Gap { tick: 2, first: 2, last: 7 };
let obs = [Reading { tick: 6, lo: 2108, hi: 2110 }, Reading { tick: 8, lo: 0, hi: 1 }];
let mut p = [Pair { root: 0, plus: false, minus: false }; 4];
let ok = learn(&bank, h, &obs, 1, true, &mut p);
if !ok { return false; }
let m = identify(&p);
if m.count != 1 || m.index >= p.len() { return false; }
let root = p[m.index].root;
if root < 0 { return false; }
let y = if m.negative { 0i128 - root } else { root };
match project(bank[m.index], h, y, 5) {
    Some(v) => v == 46,
    None => false,
}
```

## Reading the result

* `learn` takes a nonempty slice of `i64` offsets, a `Gap` with two
  `i64` values, a slice of `Reading`, a miss budget, a schedule flag
  and exactly one writable `Pair` per offset. Omit unobserved ticks.
  Intervals are closed and a repeated reading counts again. The budget
  applies to the additional readings only.
* On success, each `Pair` marks both possible signs. `plus` admits
  `root` and `minus` admits `−root`. Zero occurs once. Ignore `root`
  when both flags are false. Duplicate offsets count as distinct
  hypotheses by input index. Every fit within the budget is retained.
* `identify` counts surviving index/sign combinations. A count of zero
  excludes the bank, one gives a unique fit, and multiple fits mean the
  data are ambiguous. Read `index` and `negative` only for a unique fit.
* `project` takes an offset, the same gap, the signed middle and a
  tick. Query ticks 0 and 1 to reconstruct the start. It checks the
  gap equation. It has no interval log, so first select a sign returned
  by `learn`. `None` indicates a mismatched gap or a failed checked
  computation.
* `false` from `learn` means invalid input or inconclusive arithmetic.
  Discard the output in this case. All runtime arithmetic is checked,
  with `i128` values and `usize` ticks. Even a losing sign can cause an
  inconclusive result if the trajectory grows too far before the
  budget excludes it. Try earlier, discriminating readings first.

## Proof and cost

[`complete`](src/bridge.proof.mkt) proves that, for each supplied
offset and **every integer starting pair**, the two equivalent tests
are membership in the reported family and forward simulation from
tick zero satisfying the trusted gap and miss budget. It uses an
independent forward loss definition. `witness` proves that every
accepted sign corresponds to a real start, and that projection agrees
with its trajectory at every nonnegative tick. `align` gives uniqueness
of that start by projecting both initial coordinates.

The signed root search uses an exact bracket below 2³³ implied by the
observation types. Adaptive bisection starts with a tighter bracket
for small inputs and exits on an exact square. An interval miss never
becomes a hit after appending readings, so both schedules stop scoring
a sign once it exceeds the budget. The optimized schedule also reuses
the last intermediate state when the next query continues in the same
direction from the same origin. A rewind can force fresh simulation.
Both schedules take constant scratch space beyond the output array.
Neither uses a heap allocator.

The trusted readings must be separated by exactly two ticks. The
extra intervals may have arbitrary gaps. This inversion specializes
the [general reversible form](../recover/README.md) to a shifted
square, so arbitrary expression graphs require other methods.

## Native benchmark

[`gapsbench`](bench/src/main.mkt) fits a rotating bank of 16 offsets
to a fixed trajectory of twos, with trusted ticks 2 and 4. It checks
the expected unique sign and index, interpolates tick 5 and mixes all
16 result pairs into a checksum. Each batch measures one execution
per schedule and alternates order. Both schedules run the same number
of complete fits. Three launches with a 512 KiB process stack on a
shared arm64 host give 36 paired batches per row.

| Mode | Extra ticks | Fits per batch | Reference median ms | Optimized median ms | Optimized wins |
| --- | --- | ---: | ---: | ---: | ---: |
| 0 | 6, 8 | 32,768 | 431 | 58.5 | 35 |
| 1 | 6, 8, …, 68 | 4,096 | 148.5 | 3 | 33 |
| 2 | 6, 68, 66, …, 8 | 4,096 | 160 | 100 | 26 |

All 108 paired checksums matched. Host contention was substantial.
Absolute wall times and ratios varied widely, especially in mode 2.
A reproducible difference in mode 1 is the number of recurrence
updates to score the winning sign. The reference does 3 + 5 + … + 65
= 1,088 updates. The optimized schedule does 65. The descending
queries force fresh replay after the first two.

## Qualification and reproduction

The library replayed 369/369 goals and the driver 415/415 including
the library. Checked native, ASan and TSan agreed with the interpreter
on all 12 and 15 examples respectively. Portable tests cover 201/220
library lines and 24/79 driver lines. Timed runs exercise the driver's
clock and reporting paths separately. A disposable copy with nine
changes to the bracket update, subtraction, recurrence, distance,
projection check, budget comparison, sign handling, interval check
and selected sign produced ten open obligations across all nine sites.

The locked rebuild reproduced the binary and Ofuda. Independent
verification regenerated all 415 goals against the published source
without cache or proof search. This local S0 run used the unreviewed
specification flag and trusted native backend.

From the repository root, use the pinned Makoto 0.2 tools and a
temporary package copy.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
src=examples/learn-iterate/gaps
p="$out/gaps"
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
bin="$b/target/release/gapsbench"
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
