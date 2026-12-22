# Hidden states and uncertain gaps on a single trajectory

[`latent::learn`](src/latent.mkt) searches all deterministic update tables
on a known finite domain. It receives **no start state, update rules or
exact timestamps**. The caller supplies the observation map `emit`. Several
latent states can produce the same sensor value. The learner can determine
a future sensor value even when two feasible explanations disagree about
the future hidden state.

Unlike [independent episodes](../jitter/README.md), these readings form
one ordered trajectory. Each `Reading { lo, hi, value }` means that `lo`
through `hi` transitions occurred since the previous reading, inclusively.
The first gap starts from an unknown origin. A zero gap permits simultaneous
measurements. A sensor mismatch costs one error against the shared budget.
All starts, elapsed times, intermediate states and final states must use
**one and the same** update.

## Worked example

```makoto
use latent::Reading;
use latent::Query;
use latent::Hop;

fn recover() -> bool {
    let emit = [11i64, 11, -8, 11];
    let log = [
        Reading { lo: 2, hi: 4, value: -8 },
        Reading { lo: 2, hi: 4, value: 11 },
        Reading { lo: 3, hi: 5, value: -8 },
    ];
    let mut table = [0usize; 4];
    let mut grid = [0usize; 32];
    let mut path = [Hop { source: 0, delay: 0 }; 3];
    let q = Query { tick: 13, hidden: false };
    let f = latent::learn(&log, &emit, 0, q, true, &mut table, &mut grid);
    if f.status != 2 || f.first.prediction != 11 {
        return false;
    }
    let ok = latent::trace(&log, &emit, 0, q, f.first, true,
        &mut table, &mut grid, &mut path);
    let state = Query { tick: 13, hidden: true };
    let g = latent::learn(&log, &emit, 0, state, true, &mut table, &mut grid);
    ok && g.status == 3 && g.first.prediction != g.second.prediction
}
```

Only hidden state 2 emits −8. The middle measurement shows that the process
can leave 2, excluding a self-loop. It returns to 2 by the final reading.
A deterministic return period is therefore 2, 3 or 4. None divides 13, so
the later emission must be 11. The identity of the hidden state at that
horizon remains unresolved. The [native example](bench/src/main.mkt)
checks that both alternative trajectories really reproduce their reported
predictions.

## Input and output

- `emit` is a slice of signed 64-bit sensor values indexed by state. Its
  length `d` is 1 through 8. A reading may have a value outside the image
  of `emit`, in which case it necessarily costs one error. Require
  `lo <= hi < usize::MAX`. An empty log leaves every initial state possible.
- The forecast horizon `tick` is relative to the last reading, or to the
  start for an empty log. `hidden: true` requests the state index as an
  `i64`. Otherwise the prediction is the emitted value.
- Supply a `usize` table of length `d` and a `usize` grid with at least
  `8 * (log.len() + 1)` cells. Their initial contents are ignored.
  The fixed stride reserves one row for each prefix including the empty
  prefix. Only the first `d` cells of each row represent states.
- Each witness contains the radix-encoded `model`, the state at the
  last observation in `state`, and the requested `prediction`.
  Use the same inputs and either valid witness in `trace`, with one
  `Hop` per reading. On success, the table contains the selected update,
  `path[i].source` is the state before the gap and `path[i].delay` is its
  elapsed time. The destination is the next source, or the witness state
  on the final hop. For an empty log the witness state is the start.
  A later search overwrites scratch space. Copy the table first if needed.

| Status | Interpretation |
| --- | --- |
| 0 | Invalid domain size, gap or scratch dimensions |
| 1 | No table and hidden trajectory fit the budget |
| 2 | Every in-budget explanation predicts `first.prediction` |
| 3 | `first` and `second` give different attainable predictions |

A forced emission need not identify the true transition table. The
returned trace is one minimum-error explanation for the selected table
and terminal state. The solver assumes a fixed known sensor map, one
autonomous deterministic process, independent bounds on each relative
delay and noise only in sensor values.

## Dynamic program and proof

For a fixed update, score every initial state zero. Row `i + 1` holds
the best cost to reach each destination after reading `i`. For each
possible predecessor, test whether some allowed delay reaches the
destination. Minimize the predecessor cost plus the sensor mismatch.
The value `log.len() + 1` marks unreachable cells, even at larger
budgets. Since the update is deterministic, paths ending in the same
state have identical futures. Keeping just their least error count
preserves all feasible predictions. Backtracking recomputes one optimal
predecessor and delay at each step.

The [contracts](src/latent.spec.mkt) and [proofs](src/latent.proof.mkt)
connect these rows to actual trajectories. `slack` proves that extra
recursion fuel in the mathematical definition leaves the result
unchanged. `bound` proves the minimum is a lower bound for every legal
trajectory. `attained` proves that a reconstructed trajectory is legal
and has exactly that cost. `agreement` uses [jitter's exhaustive
encoding](../jitter/src/gap.proof.mkt) to cover arbitrary total update
tables, arbitrary starts, every allowed sequence of gaps and all
in-budget sensor errors. Any such trajectory rules out status 1 and
agrees with a status-2 answer. The status-3 contract supplies two valid
witnesses with distinct predictions.

Both schedules use the same dynamic program. The reference restarts
from the predecessor for every candidate delay. Fast mode advances the
state incrementally, stops on a hit and skips a predecessor when its
cost alone cannot improve the current best. A tested state pair therefore
needs at most `hi` transitions instead of the sum of the allowed delays.
Memory is linear in log length. Worst-case learning still considers
`d^d` models, up to 16,777,216, and `d²` state pairs per reading per
model. Long delays and forecast horizons remain expensive.

## Native benchmark

The [driver](bench/src/main.mkt) uses the nonlinear update
`f(x) = (x*x + 1) mod 5` restricted to inputs 0 through 3. Three states
emit A and state 2 emits B. From state 3, delays `3, 2, 4, 2, 4, 0, 0`
give `B, A, B, A, B, B, B`. Case 1 takes the first three reports with
uncertain positive delays. Cases 2 and 3 change the penultimate report
to A and permit one error. The simultaneous final triple forces B
and consumes the entire noise budget. Case 3 also widens the positive
gap windows to [2, 31] or [3, 32].

Each trial checks the forced sensor reading and ambiguity of the
latent state at horizon 13. It separately replays the forecast witness
and both ambiguity witnesses, checking every gap, state transition,
error count and future answer. Labels and batch order alternate.
Each printed row contains case, pair, reference and fast trial counts,
reference and fast milliseconds and the two checked emissions. The
executable exits nonzero if a check fails.

On an arm64 Mac, three release processes produced six alternating
pairs per case with a 512 KiB process stack limit. Times are median
microseconds per trial after dividing by the respective batch sizes.
The ratio is the median of the paired ratios. Timing varied with host
load, especially in the short cases.

| Case | Reference µs | Fast µs | Paired speedup | Faster pairs |
| --- | ---: | ---: | ---: | ---: |
| 3 clean readings | 766 | 292 | 2.61× | 14/18 |
| 7 noisy readings | 1,371 | 844 | 1.63× | 14/18 |
| 7 noisy readings, wide gaps | 11,625 | 1,871 | 5.23× | 18/18 |

For a single predecessor and destination with window [2, 31], restarting
takes 495 update steps while incremental traversal takes at most 31.
Across all 256 tables and 16 state pairs the upper bounds for the wide
case fall from 10,383,360 to 643,072 update steps in the forward pass of
the emission query. These bounds exclude decoding, early exits,
forecasting, trace reconstruction and the separate latent-state query.

## Reproduce

Use the pinned Makoto 0.2 tools from the repository root. Build artifacts
stay outside the checkout.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan" KAMOTSU_JOBS=3
src=examples/learn-iterate
for name in jitter hidden-jitter
do
    mkdir -p "$out/$name"
    cp -R "$src/$name/src" "$src/$name/Kamotsu.toml" "$out/$name/"
done
p="$out/hidden-jitter"
b="$p/bench"
mkdir -p "$b"
cp -R "$src/hidden-jitter/bench/src" "$src/hidden-jitter/bench/Kamotsu.toml" "$b/"
for pkg in "$p" "$b"
do
    kamotsu --package "$pkg" fmt --check
    kamotsu --package "$pkg" proof-coverage --report "$pkg/goals.json"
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
bin="$b/target/release/hiddenbench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha"
kamotsu --package "$b" build --locked --release --native-proofs --unreviewed
shasum -a 256 -c "$out/first.sha"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/timer.toml"
kamotsu --package "$src/hidden-jitter/bench" verify --policy "$out/timer.toml" --unreviewed "$bin.ofuda" "$bin"
for i in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$out/run$i"
done
```

## Qualification

The library replayed 1,041/1,041 proof obligations including dependencies.
The driver replayed 1,103/1,103. The respective sets of 28 and 30 examples
agreed in the interpreter, checked native, ASan and TSan runs. Every
admitted outcome matched the observed result. Interpreter line coverage
was 194/195 for the library and 18/128 for the driver. The driver examples
exercise a small smoke case. The three full workloads execute separately
in the release binary.

A disposable copy with eight errors injected together in gap matching,
pruning, mismatch scoring, grid indexing, budget checks, ambiguity,
backtracking and trace validation left nine proof goals open. The locked
rebuild reproduced the binary and Ofuda byte for byte. Independent
verification against the published sources accepted all 1,103 evidence
objects without cache or search and reproduced the binary. This is a local
unreviewed stage S0 check with a trusted native back end and runtime.
