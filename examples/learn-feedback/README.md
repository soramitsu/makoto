# Exact forecasts for finite coupled systems

Learn a deterministic update rule for two finite carries from traces,
check it against a separate teacher, and answer future queries in
**constant time** for a chosen starting pair. Each row describes both
outputs for one old pair. The rule can contain thresholds, products,
lookups or any other deterministic function on the supplied domain.

This package exports `orbits`. For integer polynomial feedback with
unbounded trajectories, see [the `law` module](../learn-nonlinear/README.md).
Both modules can be used in one client.

For a repeating signed trajectory with known polynomial laws, [check the cycle directly](periodic/README.md) without enumerating the domain.

For arbitrary-width signed state vectors, see [the sparse vector learner](many/README.md).

## An example with simultaneous updates

Take two Boolean carries with `x_next = y` and
`y_next = 1 − x*y`. From `(0, 1)` the next state is `(1, 1)`.
Reading the newly updated x when computing y would give `(1, 0)`.

Number a state `(x, y)` by `x * cols + y`, where `cols` is the number
of possible values of y. Here the observed sequence is
`0 → 1 → 3 → 2 → 1`. The model learns the four destinations
`[1, 3, 1, 2]`. The compiled path starts at zero and repeats from index
one with period three.

```makoto
use orbits::Pair;
use orbits::Edge;

fn predict(n: usize) -> usize {
    let t = [
        Pair { x: 0, y: 1 }, Pair { x: 1, y: 1 },
        Pair { x: 0, y: 1 }, Pair { x: 1, y: 0 },
    ];
    let states = [0usize, 1, 3, 2, 1];
    let mut log = [Edge { before: 0, after: 0 }; 4];
    let mut model = [0usize; 4];
    let mut scratch = [0usize; 4];
    let mut path = [0usize; 4];
    let linked = orbits::transitions(&states, &mut log);
    if !linked { return usize::MAX; }
    let fit = orbits::learn(&log, 2, &mut model, &mut scratch);
    if !fit { return usize::MAX; }
    let orbit = orbits::compile(&model, 2, 0, &mut path, &mut scratch);
    if !orbits::verifies(&t, 2, &model, 0, &path, orbit) { return usize::MAX; }
    let id = orbits::forecast(&path, orbit, n);
    proof {
        orbits::exact(t@, 2, model@, 0, path@, orbit, n as int);
        assert id == orbits::teacher(t@, 2, 0, n as int);
    }
    id
}
```

This example returns key 1 at one billion steps. `orbits::decode(1, 2, 4)`
returns `Pair { x: 0, y: 1 }`. For a batch, move the setup through
`verifies` outside the query loop and reuse the unchanged model, path,
teacher, starting key, shape and orbit descriptor. The explicit proof
block shows how a checked caller can use the theorem with its own count.

## Inputs and failure behavior

Let S be the number of joint states and E the number of observed edges.
S must be positive and divisible by the positive column count. All
indices are zero-based. The [library](src/orbits.mkt) uses caller-supplied
buffers and has no heap or I/O effects.

| Operation | Required inputs and behavior |
| --- | --- |
| `slot`, `decode` | Convert pairs to and from joint keys. Invalid inputs return `usize::MAX` or a pair of those sentinels. Packing widens the operands before multiplication. |
| `transitions` | Convert one contiguous trace with E+1 keys into exactly E edges, for E positive. For separate traces, combine only their actual edges. Exclude resets between traces. |
| `learn` | Supply an S-word model and S-word witness buffer. Every old key needs a sample. Repeated observations must agree. A conflict, missing key, invalid domain or out-of-range key returns false and preserves the previous model. Scratch may change. |
| `compile` | Provide a start key and two buffers of at least S words each. The witness buffer can be reused as `seen`. A zero-size orbit means failure. Only the first `size` path entries belong to the orbit. |
| `verifies` | Check every model row against a separate S-row `Pair` table, including unreachable rows. Check the starting key, adjacent hops and closing edge. |
| `run` | Execute the teacher directly, rejecting an invalid domain, start or visited row. |
| `forecast` | Use an already checked path. It checks the descriptor bounds but has no teacher input and cannot detect a changed path. |
| `certified` | Recheck the teacher, model and orbit before each forecast. A rejected certificate returns `usize::MAX`. |

Learning takes O(E + S) time. Compilation and verification each take
O(S) time for a generated orbit. The model, path and reusable scratch
take three S-word arrays. Repeated forecasts use one lookup and at
most one remainder operation. Counts within the stored path and
period-one tails need no division.

## What the proof establishes

The [contracts](src/orbits.spec.mkt) retain a witness index for every
learned row. The [proof](src/orbits.proof.mkt) shows that each row came
from a real observation and that every observation replays. The fitter
checks all evidence before writing the first model cell.

`orbits::everywhere` proves equality between the learned map and the
independent teacher at every valid starting pair and every mathematical
nonnegative step count after full row agreement. `orbits::exact` additionally
connects the selected start's compiled path to the teacher. The path
prefix is proved by induction on adjacent transitions. If the closing
edge reaches position A and the path has size L, the teacher states
at A and L agree. Determinism preserves that equality after any number
of further steps. Induction on the number of periods skipped gives
the exact index for a count n at or beyond L.

```text
A + (n − A) mod (L − A)
```

This reasoning covers arbitrary counts. The executable API accepts
counts through `usize::MAX`. The proof relies on the supplied teacher
table representing the intended time-independent rule. The finite
traces alone cannot establish that correspondence or determine
an unobserved row. The domain grows with the product of the two
coordinate ranges. Inputs with hidden state or time dependence need a
larger state representation or a different model.

## Reproduce from the repository root

Use Makoto 0.2 tools on the path. The temporary copy keeps local
policy, lock files and generated evidence outside the example.

```sh
set -e
out="$(mktemp -d)"
pkg=examples/learn-feedback
lib="$out/lib"
b="$lib/bench"
mkdir -p "$b"
cp -R "$pkg/Kamotsu.toml" "$pkg/src" "$lib/"
cp -R "$pkg/bench/Kamotsu.toml" "$pkg/bench/src" "$b/"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
kamotsu --package "$lib" fmt --check
kamotsu --package "$b" fmt --check
kamotsu --package "$lib" check
kamotsu --package "$lib" proof-coverage --report "$out/coverage.json"
kamotsu --package "$lib" test --native --sanitize --coverage-report "$out/tests.info"

printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$b/Kotowari.toml"
bin="$b/target/release/feedbackbench"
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

Local replay accepted **591 of 591** library obligations. All 61
examples agreed in the interpreter and in native, AddressSanitizer
and ThreadSanitizer builds. The coverage report counted 137 of 137
executable lines in `src/orbits.mkt`. Independent verification replayed
**689 of 689** benchmark obligations without search or cache. The
locked build reproduced the executable and Ofuda byte for byte. This
was an unreviewed local release using the trusted stage S0 backend.

The measured macOS ARM64 executable and certificate had these
`shasum -a 256` file digests.

```text
d580b0b413ec46e2e37e692dee043e3ab7db0568d86202e6b8005f3de216373f  feedbackbench
3117efe4ef7a5b1d83b31e6210e1acabab439338ffee38309a7f7b10ff02f95c  feedbackbench.ofuda
```

Five changes, each made separately in a temporary copy, failed
`kamotsu check` with `K0201`. They accepted conflicting destinations,
dropped the closing-edge check, used n instead of n − A in the
remainder, read teacher row zero on every step, or skipped the
comparison with the teacher.

## Native measurements

The [benchmark](bench/src/main.mkt) uses a 16 × 16 domain. At x = 8
the rule switches from a quadratic phase shift to a descending one.
The teacher tests for a carry using both old coordinates. The traces
come from a separate formula for the state at each rank. A choice of
return rank produces periods of 256, 127 and 1.

For each teacher the driver checks the first 512 steps against that
formula and checks the last eight machine counts without iterating to
them. Each comparison alternates which implementation runs first.
Both sides repeat the same eight-query window, starting at a different
offset each pair. Faster methods receive larger batches to keep timers
measurable. The driver compares the weighted sums of joint keys after
normalizing for the different batch sizes.

All 432 pairs agreed across three runs under a 512 KiB shell stack
limit on macOS ARM64. Each row summarizes 48 pairs. The forecast side
executed 8,388,608 queries per batch. The two time columns are median
**batch** durations in milliseconds. The ratio is the median of
`(baseline_ms / baseline_calls) / (forecast_ms / forecast_calls)`
over paired batches. Values above one favor forecast reuse.

| Baseline | Period | Counts | Baseline calls | Baseline ms | Forecast ms | Per-query ratio |
| --- | ---: | --- | ---: | ---: | ---: | ---: |
| Teacher | 256 | 0–7 | 2,097,152 | 16 | 14 | 3.60× |
| Teacher | 256 | 252–259 | 65,536 | 174 | 24 | 807× |
| Teacher | 256 | 65,536–65,543 | 512 | 352.5 | 37.5 | 167,073× |
| Teacher | 127 | 65,536–65,543 | 512 | 401 | 19 | 282,541× |
| Teacher | 1 | 65,536–65,543 | 512 | 87 | 16.5 | 60,200× |
| Recheck certificate | 256 | Last eight | 32,768 | 37.5 | 54 | 243× |
| Recheck certificate | 127 | Last eight | 32,768 | 18 | 18.5 | 295× |
| Recheck certificate | 1 | Last eight | 32,768 | 30 | 14 | 384× |
| Refit, compile and recheck | 256 | 16–23 | 8,192 | 46.5 | 17 | 2,208× |

The large long-horizon ratios compare tens of thousands of dependent
teacher steps with one lookup on an already compiled path. They exclude
preparation from the forecast side. For one short query, fitting and
checking a table may cost more than simply executing the teacher.
The shared host had substantial scheduling noise. The cached forecast
won 40 of 48 short-horizon pairs and all pairs in each other row.
Measure representative inputs and query volume on the target machine.
