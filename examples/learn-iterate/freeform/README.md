# Exact feedback prediction without choosing an update family

[`mapstate`](src/mapstate.mkt) accepts arbitrary deterministic transitions
between variable-length byte strings. It can learn cycles, self-loops,
disconnected components and many inputs with the same successor. An
observation gives the full state before and after one step. The caller
supplies no update program, recurrence template, candidate functions,
initial-state list, distance metric or maximum state length.

The learner returns a state at horizon `h` exactly when **every deterministic
function consistent with the observations** gives that answer. It abstains
if two consistent functions can disagree. This distinction matters even
when many samples look similar. An unobserved input can map to a fresh
state regardless of its distance from the training set.

## Example

The empty string leads to `[0]`. The subsequent states alternate between
`[255, 42]` and `[0]`. The same single byte appears at two offsets in the
arena. Encoding gives both occurrences one ID.

```makoto
use mapstate::Span;
use mapstate::Observation;
use mapstate::Edge;

fn main() -> u8 {
    let bytes = [0u8, 255, 42, 0];
    let a = Span { at: 0, len: 0 };
    let b = Span { at: 0, len: 1 };
    let c = Span { at: 1, len: 2 };
    let samples = [
        Observation { before: a, after: b },
        Observation { before: Span { at: 3, len: 1 }, after: c },
        Observation { before: c, after: b },
    ];
    let mut pool = [a; 6];
    let mut rows = [Edge { source: 0, target: 0 }; 3];
    let n = mapstate::encode(&bytes, &samples, &mut pool, &mut rows);
    if n != 3 {
        return 1;
    }
    let mut ix = [0usize; 3];
    let fit = mapstate::learn(&bytes, &pool[0..n], &rows, &mut ix);
    if fit.status != 2 {
        return 2;
    }
    let start = mapstate::locate(&bytes, &pool[0..n], a);
    if start >= n {
        return 3;
    }
    let state = mapstate::predict(&rows, &ix, start, u64::MAX, true);
    if state >= n || !mapstate::same(&bytes, pool[state], b) {
        return 4;
    }
    0
}
```

The example uses an odd horizon of `2⁶⁴−1` and reaches `[0]`. Removing
the final observation leaves the same two-step prediction but forces
abstention from step three onward.

## Data and API

- `Span { at, len }` references an exact sequence of bytes in the shared
  arena. Empty spans, embedded zeros and overlapping spans are valid.
  `same` compares contents, checking bounds before arithmetic. `locate`
  finds the first equal catalog entry or returns the catalog length.
- `encode` takes `Observation { before, after }` pairs, one `Edge` slot per
  observation and enough catalog slots for the distinct states. Two
  slots per pair suffice. It returns the used catalog length `n` or
  zero on empty input, malformed spans or inadequate storage. A positive
  result guarantees byte-for-byte reconstruction of every pair.
  `intern` can also register query states with no observed successor.
- `learn` takes the used catalog prefix, edges and exactly `n` index
  slots. For an empty observation log, supply a catalog containing the
  query states and an empty edge slice. Each index slot stores a
  witnessing edge number or `rows.len()` if there is none. Duplicate
  consistent observations are allowed.
- `audit` independently checks that every populated slot cites a valid
  edge for that source and every edge agrees with the index. Call
  `predict` only with a checked index, the corresponding unmodified rows
  and a starting ID below `n`. Recheck changed data. `audit` covers edge
  IDs, while `learn` also checks the byte catalog.
- `predict(&rows, &ix, start, h, fast)` returns the state ID or **`n`**
  for abstention. Horizon zero preserves the starting state. The
  reference path scans the rows each step. The fast path reuses the
  index and skips verified cycles. The two paths have the same contract.

| `Fit.status` | Meaning |
| --- | --- |
| 0 | Invalid catalog, malformed edge, wrong workspace length or unsuccessful internal audit. Ignore the index. |
| 1 | `rows[fit.a]` and `rows[fit.b]` disagree on the successor of one source. No deterministic function fits both. |
| 2 | The catalog is valid and unique by byte content. The index is certified against all observations. |

## What the proof establishes

The [specification](src/mapstate.spec.mkt) defines a one-step function
and its mathematical iteration. The [proofs](src/mapstate.proof.mkt)
compare it with arbitrary trajectories that respect the observed edges.

1. `universal` proves every non-abstaining result agrees with every such
   trajectory at that horizon. The proof uses the witnessing observation
   for each step. It even allows different choices on different visits
   to an unobserved input.
2. `observed` proves that sending all missing inputs to one fixed fresh
   state preserves every observed transition. `completion` proves this
   extension reaches that fresh state at every horizon where the learner
   abstains. `ambiguous` instantiates two different fresh IDs. These
   define total deterministic functions with different answers.
3. `shifted` proves equal states have equal futures. The optimized loop
   keeps a checkpoint, detects a repeated state and advances by
   successively doubled multiples of its period. The loop guards bound
   every addition by the requested `u64` horizon. Neither prediction
   mode allocates or recurses at runtime.

The two fresh IDs are mathematical names for strings outside the finite
catalog. The state domain is open. If an application restricts future
states to a closed finite vocabulary, forbids certain edges, hides state,
permits noisy pairs or supplies only separated measurements, these
assumptions change. This learner needs exact single-step samples.

For `N` distinct states and `R` observations, interning and uniqueness
validation use linear searches with exact byte comparisons. This can
cost `O(RN + N²)` comparisons plus the bytes examined. Once the catalog
is available the index build and audit cost `O(N + R)`. Scanning costs
up to `R` comparisons per observed step. Indexed transitions take
constant time per visited step and can skip entire periods after a
repeat. The index stores one machine word per catalog entry.

## Native measurements

The [driver](bench/src/main.mkt) alternates execution order over 12
pairs per workload, repeated in three separate launches on a 512 KiB
stack. Each batch includes catalog validation, index construction and
a fresh audit inside `learn`, followed by repeated predictions. The
catalog uses different-length prefixes of the same zero-filled arena.
Raw sample encoding is exercised by the startup checks outside timing.
Chains alternate a reachable final state and abstention. Rings cover 64
complete circuits per query. Every prediction is checked against the
expected state, and every paired checksum matched.

| Workload | Queries per batch | Reference ms | Fast ms | Median paired speedup | Faster pairs |
| --- | ---: | ---: | ---: | ---: | ---: |
| 16 states, 15 steps | 131,072 | 10.5 | 5 | 2.00× | 30/36 |
| 128 states, 127 steps | 8,192 | 202 | 3.5 | 33.92× | 35/36 |
| 8-state ring, 512 steps | 32,768 | 251.5 | 2 | 104.25× | 36/36 |

Times are pooled batch medians. Ratios are the medians of the 36
individual reference/fast ratios. The shared host was busy. For the
128-state case, median paired ratios by launch ranged from 15.85× to
62.33×. A 2 ms median spans only two timer ticks. Treat these figures
as workload-specific measurements.

## Reproduction

Use the pinned Makoto 0.2 tools from the repository root.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
src=examples/learn-iterate/freeform
p="$out/pkg"
b="$p/bench"
mkdir -p "$b"
cp -R "$src/src" "$src/Kamotsu.toml" "$p/"
cp -R "$src/bench/src" "$src/bench/Kamotsu.toml" "$b/"
for pkg in "$p" "$b"
do
    kamotsu --package "$pkg" fmt --check
    kamotsu --package "$pkg" test --native --sanitize --coverage-report "$pkg/lines.info"
done
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/freeformbench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha256"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
shasum -a 256 -c "$out/first.sha256"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/policy.toml"
kamotsu --package "$src/bench" verify --policy "$out/policy.toml" --unreviewed "$bin.ofuda" "$bin"
for trial in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$out/run$trial"
done
```

Output columns give workload, catalog size, query count, pair index,
reference milliseconds, fast milliseconds and checksum. The reference
runs first on even pair indices.

The library replayed all 450 goals and the driver replayed all 515
including the library. Interpreter, checked native, ASan and TSan runs
agreed on 25 and 29 tests and examples, respectively. Every observed
example outcome matched. Portable coverage was 227/237 executable
library lines and 73/136 driver lines. The standalone example also
ran as a separate native application.

The driver exits unsuccessfully for mismatches, including cross-checks
against the expected trajectory at horizons 0 through 127. It checks a
transient, odd cycle, fixed point and missing transition at `u64::MAX`.
An experiment corrupting byte equality, witness validation, indexed
lookup and period advancement left six goals open. The locked build
reproduced both artifacts byte for byte. Independent verification
accepted all 515 evidence objects against the published sources without
search or cache. The specifications are unreviewed and the native
backend is trusted at stage S0.
