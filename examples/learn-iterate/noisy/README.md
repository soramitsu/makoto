# Learning nonlinear updates from noisy, incomplete trajectories

The native Makoto package `noisy` exposes `robust::learn` and
`robust::predict`. They compare candidate feedback laws built from the
[parent expression DAG](../README.md). Each measurement specifies an
inclusive interval at one time, channel and episode. Missing channels and
entire unobserved time spans need no placeholders.

Use `learn` to find the program with the fewest interval violations.
Use `predict` when a plausible alternative could change a decision.
It returns the smallest closed interval containing the query predictions
of **every candidate within budget**, including candidates that score
worse than the winner. It supplies a candidate witnessing each endpoint.

## A hidden channel and a damaged sensor

Suppose x and y evolve simultaneously. The bank contains four combinations
of addition or multiplication for x, and addition or subtraction for y.
Start two episodes at (2, 3) and (−2, 5). Collect the following log.

| Episode | Tick | Channel | Reported interval |
| --- | ---: | --- | --- |
| A | 1 | x | [6, 8] |
| B | 1 | x | [−11, −10] |
| A | 3 | x | [329, 330] |
| B | 2 | y | [88, 90] |

The final reading is corrupt. Each candidate incurs one miss for each
reading outside its interval. The results include predictions for the
unobserved x in episode A at tick two.

| Candidate | x update | y update | Misses | Prediction |
| ---: | --- | --- | ---: | ---: |
| 0 | x + y | x − y | 4 | 4 |
| 1 | x × y | x − y | 2 | −6 |
| 2 | x × y | x + y | 1 | 30 |
| 3 | x + y | x + y | 4 | 10 |

A budget of zero rejects the whole bank. With one outlier allowed,
candidate 2 wins, fills x at tick two with 30, and predicts −7 at the
damaged sensor. With two allowed, candidate 2 still wins but both
candidates 1 and 2 are plausible. Their prediction interval is [−6, 30].
Only the endpoints are attainable here. Omitting the tick-three reading
would leave a tie for first.

This fragment returns a boolean in a package with dependencies on
`iteration` and `noisy`. The [executable examples](src/robust.mkt)
also check the winner against a separate teacher on an unseen seed.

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
    robust::Reading { seed: 0, tick: 1, channel: 0, lo: 6, hi: 8 },
    robust::Reading { seed: 2, tick: 1, channel: 0, lo: -11, hi: -10 },
    robust::Reading { seed: 0, tick: 3, channel: 0, lo: 329, hi: 330 },
    robust::Reading { seed: 2, tick: 2, channel: 1, lo: 88, hi: 90 },
];
let mut roots = [0usize; 2];
let mut init = [0i128; 2];
let mut state = [0i128; 2];
let mut work = [0i128; 5];
let fit = robust::learn(&code, &pool, &starts, &seeds, &log, 2, true,
                        &mut roots, &mut init, &mut state, &mut work);
if fit.status != 2 || fit.first != 2 || fit.misses != 1 { return false; }
let q = robust::Reading { seed: 0, tick: 2, channel: 0, lo: 0, hi: 0 };
let r = robust::predict(&code, &pool, &starts, &seeds, &log, 2, q, true,
                        &mut roots, &mut init, &mut state, &mut work);
r.known && r.low == -6 && r.high == 30 && r.left == 1 && r.right == 2
```

## Inputs and results

The caller supplies an expression graph and a bank of complete candidate
transitions. Each candidate updates all W state channels simultaneously.
The `roots`, `init` and `state` scratch slices have length W. Candidate k
uses the W consecutive entries of `pool` beginning at offset `starts[k]`.
Each entry is a node index in `code`. The `work` buffer needs at least
`code.len()` slots. There are no internal heap allocations.

`Reading.seed` is a zero-based offset into the flat array of complete
initial states. Tick zero is that initial state. `channel` is a zero-based
index into the state vector. A reading costs zero when the predicted
integer lies in its interval, including either boundary, and one otherwise.
The comparison needs no subtraction. Both signed `i128` extrema are legal.
Use equal endpoints for exact readings. Every entry counts independently,
including duplicates and conflicting readings. An empty log makes all
well-formed candidates equally good.

The budget caps total violations over the entire log. One extreme miss has
the same weight as a near miss. The loss does not model correlations,
probabilities, confidence levels or continuous noise.

| `Fit.status` | Meaning |
| ---: | --- |
| 0 | Invalid or inconclusive. Discard outputs. |
| 1 | Every candidate exceeds the budget. |
| 2 | A unique minimum within budget. `first` indexes `starts`, `misses` is the minimum and `roots` holds the winning transition. |
| 3 | At least two candidates attain the same acceptable minimum. `first` and `other` witness the tie, and `misses` is the minimum. |

Duplicate or equivalent entries count separately. An empty bank is
invalid. Only status 2 provides usable learned roots. Copy these before
reusing scratch.

`predict` reads the query's seed offset, tick and channel. It ignores
the query's `lo` and `hi`. When `known` is true, `left` and `right`
index candidates attaining `low` and `high` respectively. A point
prediction is justified within this bank if `low == high`. The bounds
may agree even when the best model is ambiguous. To include exactly the
best-scoring candidates after a successful fit, use `fit.misses` as the
query budget. An unknown range can indicate an empty survivor set,
invalid data or a computation that could not complete. Use `learn` to
diagnose the fit separately.

## Guarantees and limitations

The [contracts](src/robust.spec.mkt) define the mathematical loss in terms
of the parent's recursive `dag::state_at` for each individual reading.
The [proof helpers](src/robust.proof.mkt) establish that the copied windows
are the specified seed and program, and the computed row supplies exactly
the queried value. They also prove that loss cannot decrease as the log
grows. The selection loop maintains a lower bound for every prior
candidate, tracks ties, and resets the witnesses on strict improvement.
The range loop only widens its interval. Its endpoint witnesses show that
no smaller closed interval could contain every survivor's prediction.

These are finite-bank conclusions. A unique winner can still be wrong
on unseen states if the true teacher is absent or the retained data are
misleading. The parent `dag::certified` provides a separate all-input check
for supported teacher relations. Complete initial states are required for
direct simulation. For a finite set of missing seed values the
[preparation tick example](../partial/README.md#missing-initial-values)
also works with interval measurements.

State values, interval endpoints and intermediate arithmetic use signed
`i128`. Counts and indices use `usize`. Evaluation is eager across the
whole DAG, including unused candidates. Arithmetic failure during an
attempted evaluation is inconclusive, never another outlier. The fast
path can avoid such a failure when an earlier prefix already excludes a
candidate. The two schedules therefore need not encounter the same
failures. Invalid intervals and coordinates in the log are rejected
before scoring starts. Each query may use a different initial state or
tick from those observed.

## Native performance

`fast = false` recomputes from the episode seed for each reading.
`fast = true` keeps the seed, tick and computed state of the last row.
For later ticks in that episode, `dag::resume` advances through only the
missing steps. Equal ticks reuse the current state. An earlier tick or a
different seed offset restarts from the requested seed. A loop invariant
proves that the saved seed is the specified episode and the saved state
equals the mathematical trajectory at that tick. The interpreter and
native examples cover gaps, repeated cells, rewinds, seed changes and
overflow while resuming.

For example, a single episode observed at ticks 1, 4, 4, 8 needs eight
updates instead of 17. The next observation at tick 3 restarts and takes
three further updates. Supplying each episode in increasing tick order
maximizes reuse. Neither path requires sorted data or an extra cache
allocated by the caller.

Fast scoring stops early only when the running count **exceeds** the cutoff.
In `learn` the cutoff tightens to the current best count. In `predict` it
stays at the user budget, retaining plausible alternatives. The projection
of a query uses a fresh run from its own seed.

The [driver](bench/src/main.mkt) compares three eight-channel programs
and two seeds. With gap `r = x-y`, all programs update x to `x + r*r`.
They subtract the old gap from an offset to form the new gap. The teacher
uses −2 for positive gaps and 3 otherwise. Its two competitors always use
−2 or always use 3. Six channels accumulate the next x. A damaged sensor
reports [−100, −97] for a true x of 13. Other readings have varying
one-sided intervals. Preflight checks a held-out tick against an independent
teacher, validates roots and the number of misses, and verifies both the
point prediction 30 and the wider interval [10, 35].

Each workload uses 16 alternating-order pairs. Candidate order rotates
within each timed batch. The driver checks branch results and folds learned
roots or prediction bounds and both witness indices into a checksum.
All three runs matched 96 paired checksums each. The report uses the
locked release after sanitizer tests finished. The timings below are
local arm64 median elapsed milliseconds per batch.

| Workload | Calls | Baseline ms | Fast ms | Fast wins | Ties |
| --- | ---: | ---: | ---: | ---: | ---: |
| Short control | 4,096 | 10.5 | 9 | 8 | 3 |
| Prune | 4,096 | 468 | 20.5 | 16 | 0 |
| Group | 2,048 | 320 | 14.5 | 16 | 0 |
| Range | 1,536 | 150.5 | 9.5 | 16 | 0 |
| Forward | 1,536 | 187.5 | 13.5 | 16 | 0 |
| Rewind | 1,536 | 149 | 120 | 11 | 0 |

The short control has a damaged reading followed by one later measurement
on the same episode. It saves a single update. For pruning, the damaged
reading is followed by 14 x observations on different ticks across two
episodes, so rejecting a bad program early saves additional work. Grouping
uses two seven-channel rows after the damaged reading. It combines early
rejection with reuse. Range uses the same grouped log with an outlier
budget of 15, which keeps all candidates.

Forward and rewind use the same 15 readings and a budget of 15, without
multi-channel rows or early exits. After the damaged reading at tick one,
forward scores ticks 3 through 9 of the first episode, then ticks 12
through 18 of the second. Each candidate needs 27 simulated updates instead
of 148 for scoring. Rewind reverses the order within each of those two
seven-tick runs, forcing repeated restarts. The final query costs two
additional updates on both paths. The driver generates both orders
before timing. Measurements are specific to this host.

The host was busy. The reported run consumed about 9.1 seconds of CPU
over 25.8 seconds of wall time. The fast path won all 16 pairs on prune,
group, range and forward in each of three runs. On rewind, the preceding
two runs gave seven and nine wins. Restarting at earlier ticks saves
little work. The control and rewind measurements show no dependable
speed advantage.

## Reproduction

Run from the repository root with Makoto 0.2 tools on the path.
A disposable copy keeps artifacts and generated locks outside the examples.

```sh
set -e
export KAMOTSU_EVIDENCE_CACHE=off
src=examples/learn-iterate
out="$(mktemp -d)"
p="$out/noisy"
b="$p/bench"
mkdir -p "$b"
cp -R "$src/Kamotsu.toml" "$src/src" "$out/"
cp -R "$src/noisy/Kamotsu.toml" "$src/noisy/src" "$p/"
cp -R "$src/noisy/bench/Kamotsu.toml" "$src/noisy/bench/src" "$b/"
kamotsu --package "$p" fmt --check
kamotsu --package "$b" fmt --check
kamotsu --package "$p" check
kamotsu --package "$p" proof-coverage --report "$out/coverage.json"
kamotsu --package "$p" test --native --sanitize --coverage-report "$out/tests.info"
kamotsu --package "$b" test --native --sanitize --coverage-report "$out/bench.info"
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/noisebench"
cp "$bin" "$out/first"
cp "$bin.ofuda" "$out/first.ofuda"
kamotsu --package "$b" build --release --native-proofs --locked --unreviewed
cmp "$out/first" "$bin"
cmp "$out/first.ofuda" "$bin.ofuda"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/Kotowari.toml"
kamotsu --package "$b" verify --unreviewed --policy "$out/Kotowari.toml" "$bin.ofuda" "$bin"
"$bin" > "$out/results.txt"
cat "$out/results.txt"
```

The library and dependency replayed 1,294 of 1,294 obligations. All 32
tests and examples passed in the interpreter and agreed under checked
native execution, ASan and TSan. The two portable driver examples also
passed in all four modes, for 34 in that package including dependencies.
Line coverage was 287 of 308 for the robust module and 70 of 218 in the
driver. The portable examples exercise fitting and prediction while the
release run separately exercises the timing loop.

Nine disposable mutations failed proof replay with K0201. They excluded
the lower interval endpoint, cut off scoring at equality, reused a row
across seeds, allowed reversed intervals, reported a tie as unique, used
the query placeholder as a forecast, narrowed the predicted bounds
incorrectly, reused an earlier tick without advancing, and supplied a
false starting tick to `dag::resume`.

Both builds reproduced the executable and Ofuda byte for byte.
Independent verification replayed all 1,386 release goals without cache or
search. This was a local S0 run with the trusted native backend and an
unreviewed specification. Kamotsu reported Ofuda identity
`e756e8d902e6ddede817b56ac08fe20bd41c794cbd4d4eb7867778547fd86465`
and artifact identity
`55918a398882dbdee5c04ec170f929f9da8d07db8688490eb9a5f43992d6f934`.
