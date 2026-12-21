# Hidden trajectories with unknown sensors and clocks

[`shutter`](src/shutter.spec.mkt) learns a deterministic one-tick
transition table from state pairs. The training rows have no sensor
labels. At prediction time a single sequence of interval readings
hides three things simultaneously.

- The initial state x.
- A shared positive integer sampling interval d, with no delay cutoff.
- A stationary sensor map S assigning an arbitrary signed i64 to each
  state. States may have identical readings.

With update F, reading i constrains S(F^(i·d)(x)). Exact readings use
equal endpoints. Use `i64::MIN` through `i64::MAX` to mark a missing
reading that still occupies one sampling position. A reversed
interval makes the sequence infeasible.

The learner reports every feasible start, every feasible delay class
for a requested start, and whether the next reading is forced.
It can reconstruct a full sensor map witnessing any reported reading
within a feasible class. There is no list of candidate sensor values.

## Example

Train a four-state cycle and observe 10, −3, 10, −3, 10. A gap divisible
by four keeps returning to the same state, which cannot emit both
values. Gaps congruent to 1, 2 or 3 modulo four all work, from any
start. The forecast **−3** is forced. This program also recovers one
sensor map for gap 6 from start 0. The sampled states alternate between
0 and 2, so states 1 and 3 can emit any i64.

```makoto
use shutter::Cell;
use shutter::Band;
use shutter::Tick;
use shutter::State;
use shutter::Reading;
use shutter::Choice;

fn cyclic() -> bool {
    let log = [
        Tick { source: 3, target: 0 },
        Tick { source: 1, target: 2 },
        Tick { source: 0, target: 1 },
        Tick { source: 2, target: 3 },
    ];
    let mut m = [State { next: 0, row: 0 }; 4];
    let ok = shutter::train(&log, &mut m);
    if !ok {
        return false;
    }
    let a = Reading { lo: 10, hi: 10 };
    let c = Reading { lo: -3, hi: -3 };
    let r = [a, c, a, c, a];
    let mut p = [0usize; 4];
    let mut v = [Choice { gap: 0, next: 0, alternate: 0, different: 0 }; 4];
    let mut b = [Band { tag: 0, lo: 0, hi: 0 }; 4];
    let mut w = [Cell { ok: false, lo: 0, hi: 0 }; 4];
    let mut s = [0i64; 4];
    shutter::infer(&m, &r, true, &mut p, &mut v, &mut b);
    let z = shutter::summarize(&v);
    let period = shutter::delays(&m, &r, 0, &mut p, &mut b, &mut w);
    let answer = shutter::recover(&m, &r, 0, 6, &mut b);
    let y = match answer {
        Some(k) => k,
        None => {
            return false;
        },
    };
    shutter::assign(&b, 0, -3, &mut s);
    z.starts == 4
        && z.first == 0
        && z.conflict == 4
        && v[0].gap == 1
        && v[0].next == -3
        && v[0].alternate == 0
        && period == 4
        && w[0].ok
        && w[1].ok
        && w[2].ok
        && !w[3].ok
        && w[1].lo == -3
        && w[1].hi == -3
        && y.lo == -3
        && y.hi == -3
        && s[0] == 10
        && s[2] == -3
}
fn main() -> u8 {
    if cyclic() { 0u8 } else { 1u8 }
}
```

The [other executable cases](src/shutter.mkt) exercise both search
schedules. In `transient`, training gives 0 → 3 → 1 → 4 → 2 → 2.
The readings [−9,−8], 2, [−10,−8], [7,8], [12,19], 15 force start 0,
gap 1 and next reading 15. In `unseen`, one reading of 7 on a
two-cycle leaves the next state unconstrained at gap 1. The program
constructs two compatible sensors giving opposite i64 extrema.

## Using the results

1. Supply a state slice of length n with 0 < n < usize::MAX. Check
   `train` before inference. Each state label in 0..n must occur as a
   source. Repeated rows must agree, and all targets must be in range.
2. Allocate scratch and output slices of length n, as above. Run
   `infer` with `true` for the optimized schedule or `false` for
   direct replay. If `v[x].gap` is zero, x is impossible. Otherwise
   `(gap, next)` is one witnessed prediction. A positive `alternate`
   witnesses a second prediction `different`, possibly at the same
   gap with different sensors.
3. If `summarize` returns zero starts there is no prediction.
   Otherwise use `v[z.first].next` when `z.conflict == n`. For
   `j = z.conflict < n`, compare the first prediction with
   `v[j].next`. If the two agree, `v[j].different` is the conflicting
   prediction.
4. For one start x, `delays` fills `w[d−1]` for d from 1 through n.
   An `ok` cell gives the exact closed interval of possible next
   readings. The last P cells repeat indefinitely where P is the
   return value. For d > n, use index
   `n − P + ((d − n − 1) mod P)`.
5. Call `recover` for a chosen start and positive gap. For long gaps
   use the equivalent representative above, adding one to its index.
   On success, each sensor j can independently take all values from
   `b[j].lo` through `b[j].hi` when `b[j].tag == x + 1`, or any i64
   otherwise. Pass these bands, x and any y inside the returned
   forecast interval to `assign` to construct the sensor map. Scratch
   bands left by `infer` or `delays` have no such guarantee.

## What is identifiable

A feasible nonunit gap can never be uniquely inferred in this
single-sequence setting. Suppose a gap d works. Assign to the state
at unit step i the sensor value seen at step i·d. This assignment
is consistent. If steps i and j visit the same state, with i < j,
then all steps from i onward repeat at distance j−i, so steps i·d
and j·d agree as well. Thus gap 1 with a relabeled sensor also works.
Include the forecast position in the same relabeling and the gap-1
interval contains every possible forecast from that start.
This argument concerns identifiability, independent of the search
implementation. The delay table retains the other explanations.

There must be a complete, correct one-tick log for a finite state
space. The update can be an arbitrary deterministic map, including
nonlinear feedback. The inference assumes one fixed sensor per state,
one shared gap and readings inside the supplied bounds. It does not
infer the transition table from unlabeled readings alone or handle
independent timing jitter.

## Proofs and cost

The [proofs](src/shutter.proof.mkt) establish the following results.

- `identified` shows the learned successor at each state is unique.
- `necessary` proves every concrete sensor satisfying the sequence
  gives a feasible prediction. `reconstruct` proves the sensor
  produced by `assign` from the recovered profile satisfies every
  reading and attains the chosen forecast. Intersecting the bands
  therefore loses no possible forecast.
- `same_trajectory` shows that equal d-step and e-step successors of
  x imply equality at all sampled indices. Among the n+1 positive
  successors of x some two coincide. Advancing both to the later
  endpoint n+1 gives a positive period P. `reduce` proves that for
  every mathematical delay t > n, t−P has the same feasibility
  and forecast bounds. `all_gaps` proves the coverage of the
  compact per-start results independently of the table.
- `consensus` covers every feasible start and positive gap when the
  summary reports agreement. `ambiguity` supplies two conflicting
  witnesses when it reports disagreement.

For r readings, direct replay takes O(n³r + n²) worst-case time.
The optimized schedule advances all n successors by one tick per
gap. It jumps through the shared table once per accepted reading.
A state tag lets each candidate update only visited sensor bands,
with a single array reset per gap. This gives O(n²(r+1)) time and
O(n) scratch for `infer`. Both schedules stop on contradictory bands
and skip a start once they have two disagreeing predictions.
`delays` computes all classes for one start in O(n² + nr) time.
`recover` uses O(n + dr) time for the supplied gap d.

## Native benchmark

The [driver](bench/src/main.mkt) trains on a reverse-ordered cycle
outside the clock. Each solve runs inference on n readings, checks
the summary and all n choices, and hashes the result. The smaller
cycles use constant readings of −3. The 64-state cycle alternates
10 and −3. All starts survive and agree. Gap 64 fails on the second
sample. Every gap from 1 through 63 induces an even cycle length.

We measured median milliseconds per batch across three release
runs on macOS arm64 with a 512 KiB stack. Each run alternated
execution order over 12 pairs per size. Every one of the 108 paired
checksums matched. The last two columns count work **per solve**.

| States | Solves | Replay ms | Optimized ms | Tick steps | Power updates + jumps |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 4,096 | 100.5 | 5 | 2,304 | 64 + 512 |
| 32 | 64 | 648 | 6 | 540,672 | 1,024 + 32,768 |
| 64 | 8 | 1,193 | 4 | 8,261,632 | 4,096 + 258,112 |

The 64-state workload accepts 64 starts × 63 gaps × 64 readings
plus the first reading for each start at gap 64. Replay pays the
gap in ticks for each accepted reading. The host was busy and the
timer resolution was 1 ms. At 64 states replay ranged from 761 to 1,466
ms and optimized batches from 3 to 150 ms. The deterministic work
counts help interpret these timings.

## Verification and reproduction

The library replayed all 986 obligations. The benchmark including
the library replayed all 1,049. The interpreter, checked native build,
ASan and TSan agreed for 21 library tests and examples and 22 in the
benchmark package. The library exercised 279/295 executable lines.
The benchmark smoke test exercised 35/98 driver lines, with the
timing and output paths checked separately by running the release.
The example above ran as a separate release consumer.

A disposable negative control with ten simultaneous changes to
intersection, candidate acceptance, power advancement, ambiguity,
period computation, assignment and three theorem conclusions left
eleven proof goals open. The release built again with the lock file
and reproduced the binary and Ofuda. Independent verification against
the published package regenerated all 1,049 obligations and replayed
the evidence without cache or search. Recompilation reproduced the
binary byte for byte. This is an unreviewed local stage S0 rehearsal
under the trusted native backend.

Use the pinned Makoto 0.2 tools on PATH and a temporary copy from
the repository root. The extra log check rejects differences between
observed outcomes and those stated in examples.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
src=examples/learn-iterate/blind-clock
p="$out/blind-clock"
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
bin="$b/target/release/blindclockbench"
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
