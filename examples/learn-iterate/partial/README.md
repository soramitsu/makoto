# Learning nonlinear feedback from partial trajectories

The native Makoto package `masked` selects simultaneous state updates from
a finite bank of programs built with the [parent expression DAG](../README.md).
The module `sparse` can compare hypotheses when measurements skip whole
ticks, omit channels throughout an episode, or come from different initial
states. It can also answer a missing-value query when the surviving programs
agree on that cell even though they disagree elsewhere.

## Example

Take the four combinations of `x' = x+y` or `x*y` and `y' = x-y` or `x+y`.
From the initial state `(2,3)`, observing `x = 6` after one tick identifies
the product. Both choices of the second update still fit. Both predict
`x = −10` after one tick from a second seed `(−2,5)`. For the first seed,
they predict different values for `y` at tick one, so `estimate` withholds it.

Add the observation `x = 330` at tick three. The only surviving program
uses `x' = x*y` and `y' = x+y`. Even though no y values were observed
after initialization and tick two was skipped, feedback made this
distinction possible. The missing y at tick two is 11.

The following fragment returns the missing value in a function returning
`Option<i128>`. The [executable examples](src/sparse.mkt) include both
the ambiguous and unique cases, an independently checked prediction on
a fresh seed, corrupt measurements and arithmetic failures.

```makoto
let code = [
    dag::Op { tag: 0, a: 0, b: 0, c: 0, literal: 0 },
    dag::Op { tag: 0, a: 1, b: 0, c: 0, literal: 0 },
    dag::Op { tag: 4, a: 0, b: 1, c: 0, literal: 0 },
    dag::Op { tag: 2, a: 0, b: 1, c: 0, literal: 0 },
    dag::Op { tag: 3, a: 0, b: 1, c: 0, literal: 0 },
];
let pool = [3usize, 4, 2, 4, 2, 3, 3, 3];
let starts = [0usize, 2, 4, 6];
let seeds = [2i128, 3, -2, 5];
let log = [
    sparse::Observation { seed: 0, tick: 3, channel: 0, value: 330 },
    sparse::Observation { seed: 0, tick: 1, channel: 0, value: 6 },
];
let mut roots = [0usize; 2];
let mut init = [0i128; 2];
let mut state = [0i128; 2];
let mut work = [0i128; 5];
let fit = sparse::learn(&code, &pool, &starts, &seeds, &log, true,
                        &mut roots, &mut init, &mut state, &mut work);
if fit.status != 2 || fit.first != 2 { return None; }
let q = sparse::Observation { seed: 0, tick: 2, channel: 1, value: 0 };
let answer = sparse::estimate(&code, &pool, &starts, &seeds, &log, q,
                              &mut roots, &mut init, &mut state, &mut work);
if answer.known { Some(answer.value) } else { None }
```

## Data and outcomes

- Width W is the length of the caller's `roots`, `init` and `state`
  buffers. The `work` buffer needs at least one `i128` per expression node.
  The learner uses those buffers throughout and performs no heap allocation.
- Candidate k is the W node indices starting at `pool[starts[k]]`.
  Candidate count and width are runtime choices. All use the same nodes.
- Each observation names a seed **offset** in the flat `seeds` array, a
  tick, a zero-based channel, and an exact signed value. Tick zero denotes
  the seed itself. In the example the second seed starts at offset 2.
  A cell absent from the log places no constraint. Zero is a real label.
  Repeated identical observations are allowed. Contradictory values
  eliminate all candidates if evaluation completes.
- `learn` examines every candidate, stopping on its first contradiction.
  `first` and `other` are indices into `starts`. Only a unique result
  leaves learned roots in the caller's buffer. Other outputs are scratch.
- `estimate` ignores the query's `value`. A known answer supplies a
  compatible candidate index in `witness`. It overwrites all scratch
  buffers, including `roots`. Copy learned roots before reusing them.
  Unknown covers disagreement, an empty survivor set, malformed inputs
  or arithmetic failure. Use `learn` separately for fit diagnostics.

For each candidate, `learn(..., true, ...)` and `estimate` keep one
episode's current state in the caller's buffers. Consecutive observations
with the same seed offset reuse the entire state at the same tick or
call `dag::resume` to advance only the elapsed ticks. A rewind, change
of seed offset or new candidate restarts from the seed. The query itself
always runs from its own seed. Use `learn(..., false, ...)` for a reference
that replays from the seed for every observation.

| Status | Meaning of the decision |
| ---: | --- |
| 0 | Invalid input or inconclusive execution. Discard outputs. |
| 1 | No candidate explains every observed cell. |
| 2 | Exactly one candidate explains every observation. Its index is `first`. |
| 3 | At least two fit. `first` and `other` are distinct witnesses. |

An empty candidate bank is invalid. An empty log leaves every valid
candidate compatible, so a one-entry bank wins by construction. Duplicate
or algebraically equivalent entries count as separate possibilities.
Only an independent teacher check such as `dag::certified` can establish
the parent's all-input guarantee for supported rewrites. Even a unique
fit is relative to the supplied bank.

### Missing initial values

Direct evaluation needs a complete seed. Where initial values have a
finite set of alternatives, a preparation tick can install each candidate
initial value. The example `unknown_initial_channel` adds a ready flag.
At tick zero the flag is clear. The first update copies x, installs the
hypothesized y and sets the flag. Later updates use the proposed feedback
law. Original observations and queries move forward one tick.

With x initially 2, the example tries both 3 and 4 for the missing initial
y, and both addition and subtraction for the second update. Observing only
x at its initial value leaves y unresolved. Observing x at original tick
two as 30 identifies the initial y as 3 and the update as addition.
The caller supplies the alternatives. The learner does not search an
unbounded domain of latent initial values.

## What the proof covers

The [specification](src/sparse.spec.mkt) defines a fit directly by the
parent's mathematical `dag::state_at` at every requested tick. The
[proof helpers](src/sparse.proof.mkt) relate copied windows to the exact
subsequences of seeds and candidate roots. The replay loop maintains
agreement on the log prefix. Before resuming, it proves that the saved
seed matches the episode window and that every channel equals `state_at`
at the saved tick. A mismatch establishes a counterexample.
The selection loop keeps the first two witnesses and excludes every
other earlier entry while there is at most one match. The separate
consensus loop proves existence of a witness and equal projected values
for **every** fitting candidate whenever it returns a known answer.

The iterative evaluator uses `usize` counts and checked signed `i128`
states. It evaluates the entire DAG eagerly. An unused node can overflow.
A failed evaluation cannot reject a candidate as inconsistent. It yields
an inconclusive call. Observation order may therefore affect work and
whether an overflow is encountered before a decisive mismatch. The
contracts prove the reported conclusions, without guaranteeing a decisive
result for every mathematical trajectory. The `rolling_windows` examples
exercise gaps, repeated ticks, rewinds and seed changes in both modes.
`rolling_failures` distinguishes a decisive mismatch from overflow on a
later squaring step.

## Native benchmark

The [driver](bench/src/main.mkt) constructs three eight-channel models
and two episodes. With `r = x-y`, the next gap is
`(if r > 0 then −2 else 3) − r`, and `x' = x + r*r`. Five channels
accumulate x'. The eighth can retain its own value, accumulate x', or
copy x'. Before timing, the driver checks ambiguous fits, a withheld
answer, unique learned roots and all channels against an independent
oracle at a held-out tick.

The same-tick cases observe several channels at tick 8 in the first
episode and tick 18 in the second. The single-channel control cannot
reuse state. The forward cases observe one channel per tick, at ticks
2, 4, …, 14 in the first episode and 3, 6, …, 21 in the second. With
no repeated tick within an episode, continuation reduces the work for
these 14 cells from 140 to 35 transitions per candidate.

Learning adds one discriminating measurement at tick 6. It compares
replay from the seed with sharing on the identical log. Estimation leaves
all three models compatible and asks for x at tick 11 of the second
episode. Both paths use the same estimator, with interleaved episodes
for the baseline and grouped episodes for reuse. The driver prepares
both orders before timing, so sorting costs are excluded.

Six arm64 launches under a 512 KiB stack each ran 16 alternating-order
pairs per case with rotating candidate order. All 480 checksums matched
between paths. Times are median wall milliseconds per batch. Speedup is
the median of the 96 individual baseline-to-shared ratios. A win means
the shared path finished sooner.

| Operation | Channels per episode | Calls | Baseline ms | Shared ms | Speedup | Wins | Ties |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Learn, no reuse | 1 | 3,072 | 38 | 39 | 1.00× | 47 | 4 |
| Learn, same tick | 5 | 2,048 | 165 | 17 | 6.12× | 96 | 0 |
| Estimate, same tick | 7 | 2,048 | 188.5 | 20.5 | 6.29× | 96 | 0 |
| Learn, forward | 7 | 2,048 | 163.5 | 29.5 | 3.26× | 85 | 1 |
| Estimate, forward | 7 | 2,048 | 169.5 | 44.5 | 2.93× | 87 | 0 |

Timings varied substantially on this busy shared host. Scheduling delays
can inflate a ratio beyond the reduction in transitions. The control
shows no consistent gain for isolated cells.

## Reproduce

From the repository root, use Makoto 0.2 tools on your path. The temporary
copy keeps generated locks, proof bundles and binaries outside the examples.

```sh
set -e
export KAMOTSU_EVIDENCE_CACHE=off
src=examples/learn-iterate
out="$(mktemp -d)"
p="$out/partial"
b="$p/bench"
mkdir -p "$b"
cp -R "$src/Kamotsu.toml" "$src/src" "$out/"
cp -R "$src/partial/Kamotsu.toml" "$src/partial/src" "$p/"
cp -R "$src/partial/bench/Kamotsu.toml" "$src/partial/bench/src" "$b/"
kamotsu --package "$p" fmt --check
kamotsu --package "$b" fmt --check
kamotsu --package "$p" check
kamotsu --package "$p" proof-coverage --report "$out/coverage.json"
kamotsu --package "$p" test --native --sanitize --coverage-report "$out/tests.info"
kamotsu --package "$b" test --native --sanitize --coverage-report "$out/bench.info"
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/maskedbench"
cp "$bin" "$out/first"
cp "$bin.ofuda" "$out/first.ofuda"
kamotsu --package "$b" build --release --native-proofs --locked --unreviewed
cmp "$out/first" "$bin"
cmp "$out/first.ofuda" "$bin.ofuda"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/Kotowari.toml"
kamotsu --package "$b" verify --unreviewed --policy "$out/Kotowari.toml" "$bin.ofuda" "$bin"
for trial in 1 2 3 4 5 6; do
    (ulimit -s 512 && "$bin") > "$out/results.$trial"
done
cat "$out"/results.*
```

The library and dependency replayed 1,245 of 1,245 proof obligations.
All 33 examples and tests agreed across the interpreter, checked native,
ASan and TSan runs. The sparse module covered 302 of 323 executable lines
(93.50%). A disposable copy with six injected faults failed with K0201
at all six sites. It reversed the observation comparison, reused a row
across seeds, resumed from the wrong tick, claimed uniqueness for a tied
fit, reversed the disagreement test and substituted the caller's query
placeholder for the prediction.

The driver adds two clock-free examples. Both identify the hidden
channel after the first observed tick leaves a tie, starting on
opposite sides of the sign test. All 35 examples and tests agreed
in the four runs, covering 41 of 205 driver lines. The timed workload
runs separately in the release binary.

The two builds reproduced the executable and Ofuda byte for byte.
Independent S0 verification regenerated the source obligations and
replayed 1,345 evidence objects without search or cache. This was a local
`--unreviewed` run with the trusted native backend. Kamotsu reported
Ofuda identity
`b7493abe073ae8f28a0670577bb3043f0eac8dae5d46dec577000202f75e4968`
and artifact identity
`321207908eff98e5fc18a8b033cfc10f855e6377e0fceaecdd834c3d528fd3df`.
