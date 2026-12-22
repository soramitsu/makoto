# Unbounded carries with finite nonlinear control

The native Makoto module `drift` learns a deterministic controller
and a signed increment vector for each control state. At each step,
the old controller state selects the **entire** update.

```text
control[n+1] = next(control[n])
value[n+1,c] = value[n,c] + delta[control[n],c]
```

The next-state rule and each increment can be arbitrary functions of
the old control, including nonlinear and discontinuous lookups. The
number of carry channels is a runtime input. Carry values need never
repeat, so enumerating full states would generally be impossible.
Here the controller is finite and independent of the unbounded
coordinates. Carry-dependent control or increments require a different
model unless their relevant information is also encoded in the finite
control.

## A trajectory that is neither polynomial nor periodic

The [executable example](src/drift.mkt) `boolean_trace` uses two
Boolean controls with the simultaneous update
`(x,y) → (y, 1 − xy)`. The signed increments are `(x+1, 1−3y)`.
Starting at (0,0) with carries (10,0) gives

| Step | Old controls | Carries before step | Increment |
| ---: | --- | --- | --- |
| 0 | (0,0) | (10,0) | (+1,+1) |
| 1 | (0,1) | (11,1) | (+1,−2) |
| 2 | (1,1) | (12,−1) | (+2,−2) |
| 3 | (1,0) | (14,−3) | (+2,+1) |
| 4 | (0,1) | (16,−2) | (+1,−2) |

From step one, the control repeats every three steps. The carries
gain (5,−3) per period. Their first differences repeat without
becoming constant, ruling out polynomial trajectories. The trained
model predicts **(1,666,666,676, −999,999,998)** at step one billion.

## Fit, check and reuse

The [API](src/drift.spec.mkt) takes caller-owned slices without heap
or I/O effects. Let S be the number of control states, W the positive
carry width and E the number of observed transitions. Pack a control
pair as `x * cols + y` using the
[parent library](../learn-feedback/README.md), where `0 <= y < cols`.
Use one column for a scalar control.

1. Provide E `orbits::Edge` records in `log`. Each names a before
   and after key. Supply E × W `drift::Sample` values in `seen`.
   The entry at `i*W+c` holds the signed before and after carries
   observed on transition i for channel c. Samples may come from
   different traces. Omit resets between traces.
2. `learn` uses the parent learner to fit an S-word successor map
   and keep one witness index per old key. It computes differences
   in widened arithmetic, fits S × W signed increments and checks
   every sample. All controls need evidence. Duplicate edges with
   different absolute carries are allowed when the successors and
   signed differences agree.
3. Supply an independent S-row `orbits::Pair` table and S × W
   increment table. `prepare` checks both tables **everywhere**,
   including disconnected controls, compiles one path from the chosen
   start, and builds and checks its cumulative increments. Use a
   path and scratch of at least S words each. The witness array
   can be reused as scratch. Allocate (S+1) × W `i128` cells for
   the cache. It needs only (L+1) × W cells for a path of length L.
4. Reuse the same checked path and cache for arbitrary counts and
   arbitrary new initial carry vectors. Call `orbits::forecast` for
   the control key, `drift::forecast` for one carry, or `drift::vector`
   for every carry. A vector query computes the orbit position and
   cycle count once. `drift::run` directly iterates one learned carry.
   `verifies` checks an imported cache without rebuilding it.
   `certified` rechecks and rebuilds before querying.

The following query uses the buffers initialized in `boolean_trace`.

```makoto
let fit = learn(&log, &obs, 2, &mut model, &mut delta, &mut scratch);
if !fit { return false; }
let o = prepare(&t, 2, &d, 2, &model, &delta, 0, &mut path, &mut scratch, &mut b);
if o.size == 0 { return false; }
let mut out = [0i128; 2];
let seeds = [10i64, 0];
let ok = vector(&b, o, 1000000000, &seeds, &mut out);
```

A zero-size orbit, false or `None` signals failure. Discard mutable
outputs on failure. Raw forecasts check bounds and arithmetic but
cannot authenticate the cache or detect edits. Recheck after changing
the controller, increments, width, starting key, descriptor, path or
cache. Learning costs O((E+S)W), preparation O(SW), a cached control
or single carry O(1), and a complete vector O(W).

## Why skipping works

The [proof](src/drift.proof.mkt) uses mathematical integers.
`everywhere` establishes agreement between teacher and learned
trajectories from any valid control and every initial signed carry
for all nonnegative step counts. Each result applies at any channel.
The model's inputs to a simultaneous update are always the old state.

For the selected start, let A be the first index of the repeated
control, L the length before returning, P = L − A and B the checked
prefix cache, including row L. The gain vector is B[L] − B[A].
For n below L use B[n]. Otherwise the forecast adds this displacement
to the initial carries.

```text
q = (n − A) div P
r = (n − A) mod P
displacement = B[A+r] + q × (B[L] − B[A])
```

The `shift` lemma proves that equal control states keep their
carry difference unchanged under any common continuation. Induction
on q then establishes the jump formula. `exact` connects the
cached lookup to the original teacher for all mathematical counts.
Correctness assumes the independent tables describe the intended
time-independent teacher. A finite trace by itself cannot establish
that assumption.

Executable samples, increments and seeds use signed 64-bit values.
Counts range through `usize::MAX` on the 64-bit target. The cache,
direct accumulator and forecast result use signed 128-bit values.
That width can represent one seed plus up to 2⁶⁴−1 signed 64-bit
increments, including the lower extreme −2¹²⁷. The direct loop
proves this range before addition. The forecast checks supplied
prefix data for overflow. Its `times` helper multiplies ordinary
64-bit gains directly and checks wider gains against the period
and skipped count before multiplying. `narrow` explicitly rejects
results outside signed 64-bit range. The proof concerns exact
integer updates, without wrapping, saturation or intermediate
64-bit traps.

## Reproduce with Makoto 0.2

Run from the repository root with the Makoto tools on PATH. Build a
temporary copy to keep locks and local release evidence outside the
examples.

```sh
set -e
out="$(mktemp -d)"
for p in learn-feedback learn-drift learn-drift/bench
do
    mkdir -p "$out/$p"
    cp -R "examples/$p/Kamotsu.toml" "examples/$p/src" "$out/$p/"
done
lib="$out/learn-drift"
b="$lib/bench"
export KAMOTSU_EVIDENCE_CACHE=off
kamotsu --package "$lib" fmt --check
kamotsu --package "$b" fmt --check
kamotsu --package "$lib" check
kamotsu --package "$lib" proof-coverage --report "$out/coverage.json"
kamotsu --package "$lib" test --native --sanitize --coverage-report "$out/tests.info"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$b/Kotowari.toml"
bin="$b/target/release/driftbench"
kamotsu --package "$b" build --release --native-proofs --unreviewed
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha256"
kamotsu --package "$b" verify --policy "$b/Kotowari.toml" --unreviewed "$bin.ofuda" "$bin"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
shasum -a 256 -c "$out/first.sha256"
for trial in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$out/timings.$trial"
done
wc -l "$out"/timings.*
```

Local `makoto-linear/4` replay accepted all 1,321 library obligations.
The interpreter, native build, AddressSanitizer and ThreadSanitizer
agreed on 126 examples, including 65 specific to this package.
Coverage reached 241 of 250 executable lines. The remaining lines
are defensive failures in prefix construction and validation and
the failure returns in the executable examples. Two separate
mutations failed proof with `K0201`. One multiplied the final prefix
without subtracting the entry prefix. The other removed the comparison
against the independent teacher increments.

Independent verification replayed all 1,516 benchmark obligations
without search or cache. A locked rebuild reproduced both files byte
for byte. This local unreviewed release used the trusted stage S0
backend on macOS ARM64. Its `shasum -a 256` file digests were

```text
55e088f70c70ecdfa25e083cd7a43e76f78789e4fb011da4209a9bdd3b862cba  driftbench
ee1ad9a7d0d4d7ca740c43cebcfdf1d464a10109a4637f7a422ed57cc100e1f4  driftbench.ofuda
```

## Native measurements

The [driver](bench/src/main.mkt) uses an 8 × 8 controller and
3, 8 or 32 signed channels. A threshold switches a quadratic phase
and the increment rule. The teacher computes updates from old
coordinates. Samples come from a separate enumeration by rank.
The driver compares every coordinate against direct iteration and
the rank formula through step 192. At the largest machine count
it checks that moving back one period subtracts the independently
computed cycle gain.

Each row summarizes 48 pairs from three runs under a 512 KiB shell
stack limit. The driver alternates execution order and computes
weighted checksums of the same eight queries at varying offsets.
Different batch sizes keep the clock measurable. Both times are
median **batch** milliseconds. The ratio is the median paired
`(baseline_ms / baseline_calls) / (fast_ms / fast_calls)`.
Values above one favor the optimized method.

* Direct follows the learned table one transition at a time.
* Recheck validates all rows and regenerates the path before
  each query. Both direct and recheck are compared with one
  previously prepared scalar forecast.
* Separate makes W cached scalar calls per vector. Its counterpart
  computes one vector using shared indexing and division.

| Baseline | W | Period | Steps | Calls baseline / fast | Baseline ms | Fast ms | Ratio | Fast wins |
| --- | ---: | ---: | --- | --- | ---: | ---: | ---: | ---: |
| Direct | 3 | 64 | 0–7 | 1,048,576 / 1,048,576 | 8 | 7 | 1.00× | 23/48 |
| Direct | 3 | 64 | 60–67 | 131,072 / 1,048,576 | 25 | 17.5 | 11.5× | 48/48 |
| Direct | 3 | 64 | 65,536–65,543 | 128 / 1,048,576 | 28.5 | 20.5 | 11,276× | 48/48 |
| Direct | 8 | 31 | 65,536–65,543 | 128 / 1,048,576 | 34.5 | 42.5 | 7,871× | 48/48 |
| Direct | 32 | 1 | 65,536–65,543 | 128 / 1,048,576 | 11.5 | 19 | 4,592× | 48/48 |
| Recheck | 3 | 64 | Last eight | 2,048 / 1,048,576 | 3.5 | 16 | 116× | 48/48 |
| Recheck | 8 | 31 | Last eight | 2,048 / 1,048,576 | 11.5 | 16 | 342× | 48/48 |
| Recheck | 32 | 1 | Last eight | 2,048 / 1,048,576 | 127 | 16 | 2,997× | 48/48 |
| Separate | 3 | 64 | 10⁹ to 10⁹+7 | 262,144 / 262,144 | 13.5 | 10.5 | 1.17× | 27/48 |
| Separate | 8 | 31 | 10⁹ to 10⁹+7 | 131,072 / 131,072 | 20 | 16.5 | 1.04× | 24/48 |
| Separate | 32 | 1 | 10⁹ to 10⁹+7 | 32,768 / 32,768 | 21 | 15 | 1.00× | 23/48 |

All 528 paired checksums agreed. The host showed substantial scheduling
noise. Treat the short-query and vector timings as inconclusive.
Single-channel caching won all long-window pairs by avoiding tens of
thousands of dependent transitions per call. Cached times exclude
learning and preparation. The workloads change period and width
together, so they cannot separate the effects of these two variables.
