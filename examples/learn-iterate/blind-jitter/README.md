# Unknown sensor maps, hidden states and uncertain elapsed times

[`unsensed::learn`](src/unsensed.mkt) learns an autonomous deterministic
process from one ordered trajectory. The caller supplies a state count
`d` and an alphabet of `m` possible sensor values. The process starts in
an unknown state. Both its update and its sensor map are unknown. The
sensor may merge states or never emit some symbols. All readings share
one update, one sensor map and one trajectory.

Each `latent::Reading { lo, hi, value }` allows any integer gap in
`[lo, hi]` from the preceding observation, or from the initial state for
the first reading. Delays vary independently. A zero gap supports
simultaneous readings. Each reported label that differs from the
emission at its destination costs one error from a shared budget.
All explanations within budget count, even if another fit has fewer
errors. An out-of-alphabet reading always costs one.

## Worked example

Suppose two states can emit 11 or −7. We see −7, 11, −7 with every gap
between two and four ticks. Allow no errors. Seeing both labels rules
out both constant sensors. Returning to the first label after leaving
it forces a two-cycle, so 13 ticks after the final reading the sensor
must show 11. Swapping state IDs preserves every observation. Even with
a forced emission, neither state name is forced.

```makoto
use latent::Reading;
use latent::Query;
use latent::Hop;
use latent::Witness;
use latent::Fit;

fn example_cycle() -> bool {
    let alpha = [11i64, -7];
    let u = Reading { lo: 2, hi: 4, value: -7 };
    let log = [u, Reading { lo: 2, hi: 4, value: 11 }, u];
    let q = Query { tick: 13, hidden: false };
    let z = Witness { model: 0, state: 0, prediction: 0 };
    let mut fits = [Fit { status: 0, first: z, second: z }; 4];
    let mut pool = [0i64; 32];
    let mut sensor = [0i64; 2];
    let mut update = [0usize; 2];
    let mut grid = [0usize; 32];
    let mut path = [Hop { source: 0, delay: 0 }; 3];
    let answer = unsensed::learn(&log, &alpha, 0, q, true, &mut sensor,
        &mut update, &mut grid, &mut pool, &mut fits);
    if answer.status != 2 {
        return false;
    }
    let ok = unsensed::trace(&log, &alpha, 0, q, answer.first, true,
        &mut sensor, &mut update, &mut grid, &mut path);
    ok && answer.first.law.prediction == 11 && path[1].delay == 3
}
```

The [cycle test](src/unsensed.mkt) exercises both schedules, the
ambiguous hidden query, the entire set of sensor fits and both rival
trajectories. The noise test fits the same observations under three
budgets and checks that a stale or out-of-range explanation is rejected.

## Reading the result

| `Joint.status` | Meaning |
| --- | --- |
| 0 | Invalid dimensions, insufficient scratch space or invalid gap |
| 1 | No sensor, update and trajectory fit the budget |
| 2 | Every feasible explanation gives `first.law.prediction` |
| 3 | `first` and `second` give different feasible predictions |

Set `Query.hidden` to request the future state index instead of its
emission. `tick` counts transitions after the final reading, or from
the initial state for an empty log. Because all maps and starts are
possible, relabeling any feasible process with more than one state
makes absolute hidden IDs ambiguous.

Each `Explanation` contains a base-`m` sensor code and a
`latent::Witness` with the base-`d` update code, final state and future
prediction. State 0 is the least significant digit in both codes.
Call `trace` with that explanation to reconstruct the two maps and one
minimum-error trajectory for that choice of maps and final state.
Each hop records the source before the gap and its delay. Its destination
is the following source or `law.state` on the final hop. On an empty
trajectory `law.state` is also the initial state.

## Inputs and storage

- Both `m` and `d` are 1 through 8. Alphabet values are arbitrary signed
  64-bit integers. Duplicate values repeat equivalent assignments.
  Gaps must satisfy `lo <= hi < usize::MAX`.
- Supply `emit: &mut [i64]` and `a: &mut [usize]`, each length `d`.
  Supply `grid: &mut [usize]` with at least `8 * (log.len() + 1)` cells.
  Only successful `trace` gives these two maps a meaning. It also takes
  `path: &mut [Hop]` with one cell per reading.
- Learning additionally takes `pool: &mut [i64]` with at least `8 * m^d`
  cells and `fits: &mut [latent::Fit]` with at least `m^d` cells. Initial
  contents are ignored. On status 1 or 2, the first `d` entries of each
  eight-cell row hold the sensor for the corresponding complete fit.
  On ambiguity the scan may stop early. Use the returned explanations.

## Search and proofs

The learner enumerates all `m^d` sensors. For each it invokes
[hidden-jitter](../hidden-jitter/README.md) over all `d^d` deterministic
updates. The dynamic program stores the minimum error count per prefix
and ending state, merging histories that share all possible futures.
It checks all starts, legal delays and terminal states, including those
that would first be reached across several unobserved ticks.

The [contracts](src/unsensed.spec.mkt) link every feasible or conflicting
answer to a checked sensor and law. The [proofs](src/unsensed.proof.mkt)
show every assignment of symbol indices has a code, every decoded
sensor agrees with its stored row, and extending the scan preserves all
prior fit certificates. `unsensed::agreement` takes any sensor assignment,
update table, actual starting state and legal trajectory within budget.
It rules out status 1 and proves that every status-2 answer equals the
trajectory's forecast. The inherited `latent::attained` lemma connects a
successful reconstruction to an actual path and attained error cost.

Worst-case time grows with `m^d * d^d`. The search is intended for small
domains. At `m = d = 8`, even the sensor pool alone takes 1 GiB, before
the fit records. A different state count, alphabet, observation model
or noise bound can change a forced answer.

## Native benchmark

The [driver](bench/src/main.mkt) uses a nonlinear teacher
`f(x) = (x*x + x + 1) mod 3`. It maps 0, 1 and 2 to 1, 0 and 1.
States 0 and 2 emit B. State 1 emits A. The learner sees only the
two-symbol alphabet, the number of states and the readings.

Starting in 2 and waiting three ticks five times produces A, B, A, B,
A. The clean case takes the first three reports and provides only gap
ranges of [2, 4], [2, 4] and [3, 5]. The two noisy cases use all five,
then record two simultaneous repeats, corrupting one of the repeats to B.
The shared error budget of one forces the final triple to come from A.
The last case widens each positive interval to [2, 31] or [3, 32].

A three-state deterministic trajectory has reached its cycle after two
ticks. Six is divisible by all possible periods. All eight sensors and
all 27 update tables therefore either fail the budget or agree on A six
ticks beyond the last reading. The latent state ID remains ambiguous.
Each timed trial runs both queries, reconstructs the forced witness and
both rivals, decodes their sensor digits independently, replays every
gap and checks the error count and final predictions. The process exits
nonzero on a failed check.

The reference restarts each transition scan at every possible delay.
Fast mode advances incrementally, exits on a hit and prunes predecessors
whose cost cannot improve the result. For a predecessor and destination
with delays [2, 31], the worst case drops from 495 to 31 transition
steps. Over all 216 sensor/update pairs and nine predecessor/destination
pairs, the wide case needs at most 4,928,040 steps in the reference
forward pass for the forced query and 305,208 with incremental scans.
These bounds exclude tracing, prediction and the separate hidden query.

Six arm64 release processes with a 512 KiB stack limit ran six pairs
per case, alternating the order of the two schedules and the symbol
values. Each output row gives the case, pair, reference and fast trial
counts, reference and fast milliseconds and the two checked emissions.
Times below are median microseconds per trial after dividing by batch
size. Speedup is the median of the ratios within pairs.

| Input | Reference µs | Fast µs | Paired speedup | Faster pairs |
| --- | ---: | ---: | ---: | ---: |
| 3 clean readings | 312.5 | 257.8 | 1.32× | 22/36 |
| 7 noisy readings | 902.3 | 765.6 | 1.13× | 21/36 |
| 7 noisy readings, wide gaps | 15,250.0 | 1,144.5 | 10.79× | 35/36 |

All 108 pairs passed. Heavy host contention produced substantial timing
variation. The smaller differences in the narrow cases are especially
sensitive to load. The wide case gave the most consistent improvement.

## Reproduce

With the pinned Makoto 0.2 tools on the path, run from the repository root.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan" KAMOTSU_JOBS=3
src=examples/learn-iterate
for name in jitter hidden-jitter blind-jitter
do
    mkdir -p "$out/$name"
    cp -R "$src/$name/src" "$src/$name/Kamotsu.toml" "$out/$name/"
done
p="$out/blind-jitter"
b="$p/bench"
mkdir -p "$b"
cp -R "$src/blind-jitter/bench/src" "$src/blind-jitter/bench/Kamotsu.toml" "$b/"
for pkg in "$p" "$b"
do
    kamotsu --package "$pkg" fmt --check
    kamotsu --package "$pkg" test --native --sanitize \
        --coverage-report "$pkg/lines.info" > "$pkg/tests.log" 2>&1
    cat "$pkg/tests.log"
    if grep -q 'result differs' "$pkg/tests.log" ||
        grep 'Interpreter .*contract admits' "$pkg/tests.log" | grep -v 'observed the same outcome'
    then
        exit 1
    fi
done
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/blindbench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha"
kamotsu --package "$b" build --locked --release --native-proofs --unreviewed
shasum -a 256 -c "$out/first.sha"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/timer.toml"
kamotsu --package "$src/blind-jitter/bench" verify --policy "$out/timer.toml" --unreviewed "$bin.ofuda" "$bin"
for i in 1 2 3 4 5 6
do
    (ulimit -s 512 && "$bin") > "$out/run$i"
done
```

## Qualification

Including dependencies, all 1,465 library and 1,538 driver obligations
replayed with zero cache hits. The 38 library and 40 driver examples
agreed across the interpreter, checked native builds, ASan and TSan.
All admitted outcomes matched their observed results. Interpreter
coverage was 151/178 executable library lines and 12/130 driver lines.
The driver examples cover its small smoke case. The three timed
workloads execute separately in the release binary.

The locked build reproduced the binary and Ofuda byte for byte.
Independent verification against the live sources accepted all 1,538
objects without search or cache and reproduced the binary. This is an
unreviewed local stage S0 qualification with the trusted native back end,
proof checker, runtime and assumptions recorded in the Ofuda.
