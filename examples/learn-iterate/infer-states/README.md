# Infer an autonomous feedback machine from sparse bits

Give [`orbit::learn`](src/orbit.mkt) an unordered log of timestamped bits and a
maximum number of corrupted readings. The learner discovers how many reachable
states it needs, where the cycle starts and which bits each state can emit.
No graph, seed list, period, time horizon or candidate update rules are supplied.

```makoto
use orbit::Reading;

fn recover() -> bool {
    let log = [
        Reading { tick: 10, high: true },
        Reading { tick: 5, high: false },
        Reading { tick: 2, high: true },
        Reading { tick: 13, high: false },
    ];
    let mut z = [0usize; 2];
    let mut o = [0usize; 2];
    let f = orbit::learn(&log, 0, true, &mut z, &mut o);
    f.status == 2 && f.states == 2 && f.entry == 0
        && orbit::predict(f, 0, 0, &z, &o) == 1
        && orbit::predict(f, 0, 33, &z, &o) == 0
}
```

Neither tick 0 nor tick 33 was observed. The learned orbit alternates, with a
high initial bit. The `hidden` example runs this case in both modes. In
`transient`, two high readings at zero and nine spaced observations with one
corrupt bit reveal a one-state prefix followed by a three-state cycle. The
learner predicts low at 39 and high at 41.

## Assumptions and interface

Consider one deterministic autonomous machine from one unknown initial state.
Number states in order of first visit. At the first repeated state, all future
transitions repeat. Every finite reachable orbit therefore advances through
`0..n` and returns from `n-1` to some `entry` in that range. State zero is a
canonical name for the start. The emission at zero is inferred just like any
other. State names in the original system, unreachable transitions, off-orbit
behavior, external inputs and unbounded latent dynamics are outside this model.

For `m` readings the search tries sizes 1 through `floor(m/2)`, smallest first.
This limits memorization to at least two observations per state on average.
For each possible cycle entry, group readings by reached state. A low vote
count `a` and high count `b` contribute `min(a,b)` mistakes. Sum these costs
and keep every shape within budget at the first feasible size. Two feasible
entries suffice to witness ambiguity. A structure with fewer misses does not
break this tie. Repeated readings, including duplicates at one tick, count as
separate votes.

Use `orbit::learn(&log, budget, fast, &mut z, &mut o)` with two disjoint
`usize` slices of at least `floor(m/2)` cells each. The implementation assumes
64-bit `usize`, `2 <= m <= 4294967295` and `2 * budget < m`. Ticks can span the
full unsigned machine range.

| Fit status | Meaning |
| --- | --- |
| 0 | Invalid length, budget or scratch space |
| 1 | No feasible orbit within the state cap |
| 2 | Unique feasible entry at the minimum size |
| 3 | Two such entries, returned in `entry` and `other` |

For status 2 the first `f.states` elements of `z` and `o` contain exact low
and high counts. Reuse the **same** fit, budget and unmodified vote slices in
`orbit::predict(f, budget, tick, &z, &o)`. Those inputs form the learned model.
For other statuses the scratch contents are unspecified. Prediction returns
2 (abstain) unless the shape is unique, the winning bit has at least two
votes and its margin exceeds `budget - f.misses`. Otherwise it returns 0 or
1. Flipping that bit alone would then exceed budget. Missing phases, ties,
single votes and plausible flips all trigger abstention. These guarantees
do not cover fabricated fits or counts from a different training run.

## Scope of the proof

The [specification](src/orbit.spec.mkt) defines mistakes directly over the
ordered list of readings. The [proofs](src/orbit.proof.mkt) establish the
following properties.

- `start` and `next` relate a logarithmic jump to the one-step feedback rule
  for every nonnegative tick. A jump needs at most one recursive call per
  bit of the tick, regardless of the distance between observations.
- `transpose` equates per-reading and per-state losses. `optimal` bounds the
  loss of every binary labeling from below, including the extra cost of the
  chosen bit at any queried phase. `attained` proves equality for every
  assignment choosing a minimum-cost bit in each state.
- Both implementations satisfy the same exact vote counts and minimum-size
  search contract. `robust` shows that for **every** in-budget binary orbit
  of equal or smaller size, any committed answer agrees with its output at
  the requested tick. This includes unseen ticks.

A larger machine can mimic the training data and diverge later. Nothing in
these results establishes that the real process has the inferred size or
that an alternative larger teacher must agree.

## Cost and native measurements

The reference (`fast=false`) rescans the log for each state. The histogram
(`fast=true`) scans once per bit and jumps only on matching readings. For one
shape of size `s` and maximum tick `T`, this reduces state lookups from
`m*s` to `m` and takes `O(m log(T+2) + s)` time with linear caller storage.
The unique winner's histogram is regenerated once. Search through size `n`
can still require `n(n+1)/2` shapes. The table counts state lookups during
training, excluding held-out predictions.

| Case | Reference lookups | Histogram lookups | Reference µs | Histogram µs | Paired speedup | Faster pairs |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Transient + period 3 | 374 | 121 | 15.35 | 4.68 | 2.94× | 17/18 |
| Period 2 | 308 | 176 | 17.58 | 14.10 | 1.31× | 12/18 |
| Period 5 | 2,640 | 704 | 233.89 | 55.79 | 3.93× | 18/18 |
| Period 11 | 22,748 | 2,948 | 2,007.81 | 305.66 | 6.84× | 17/18 |

These are medians across three arm64 process runs with six paired batches
each and a 512 KiB stack limit. Per-trial times include data construction,
training, held-out checks and signatures. Speedup is the median of the
paired per-trial ratios. Shared-host timings varied considerably, especially
on the short batches. Lookup counts follow from the loop bounds. For a
unique winner of size `n` they are `m*(sum(s²)+n)` and `m*(sum(s)+1)`
respectively, summing from 1 through `n`.

The [native driver](bench/src/main.mkt) uses case 1 for the noisy transient.
Cases 2, 5 and 11 generate 44 irregular observations at
`n*(100+i*i)+i`, with one bit flipped. The teacher emits high once per
cycle, or its complement. Each fit checks the inferred size, entry, loss
and held-out predictions. The benchmark alternates order and polarity and
checks matching wrapping vote signatures. Its exit status also checks
`usize::MAX` tick handling. Rows give case, pair index, reference and fast
fit counts, reference and fast milliseconds, and two signatures.

## Reproduction

With the pinned Makoto 0.2 tools on PATH, run from the repository root.
The explicit interpreter check catches deviations even for `admits`
examples. Build artifacts and locks stay outside the source tree.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan" KAMOTSU_JOBS=3
src=examples/learn-iterate/infer-states
p="$out/states"
b="$p/bench"
mkdir -p "$b"
cp -R "$src/src" "$src/Kamotsu.toml" "$p/"
cp -R "$src/bench/src" "$src/bench/Kamotsu.toml" "$b/"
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
bin="$b/target/release/statesbench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha"
kamotsu --package "$b" build --locked --release --native-proofs --unreviewed
shasum -a 256 -c "$out/first.sha"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/timer.toml"
kamotsu --package "$src/bench" verify --policy "$out/timer.toml" --unreviewed "$bin.ofuda" "$bin"
for i in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$out/run$i"
done
```

The library replayed 381/381 obligations and the driver 442/442. All 16
library cases and 18 driver cases agreed across the interpreter, checked
native, ASan and TSan runs. Interpreter line coverage was 194/194 in the
library and 43/115 in the driver. The optimized executable separately runs
the generated period cases and timing loops. In a disposable copy, eight
incorrect edits to jumping, both counting paths, scoring, acceptance, tie
handling, budget validation and forecast margin left 11 obligations open.

The locked rebuild reproduced both the executable and Ofuda byte for
byte. Independent verification against the published sources regenerated
and replayed all 442 goals without search or cache and reproduced the
binary. This was an unreviewed local S0 build with the trusted native
backend.
