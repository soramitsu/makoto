# Hidden initial states and an unknown sampling interval

[`latentgap`](src/latentgap.spec.mkt) learns both the successor and
the emitted symbol of each state from one-tick training examples.
During inference the states are hidden. Multiple states may emit the
same symbol. Each reading supplies a closed interval of possible
symbols. The first reading is taken at an unknown starting state and
the rest are separated by one shared, unknown positive integer gap.

The learner identifies **every possible initial state**. It returns a
compatible gap for each, then checks whether the next symbol is the
same for every compatible start and gap. The elapsed time has no
user-supplied upper bound. A representative gap need not be the
actual elapsed time.

## Example

The training rows describe a five-state cycle with emitted symbols
`0, 1, 0, 2, 3` in order. States 0 and 2 initially look identical.
The first observation is 0, the next reading is missing, the third
is between 3 and 4, and the fourth is 1.

```makoto
use latentgap::Tick;
use latentgap::State;
use latentgap::Reading;
use latentgap::Choice;

// Follow one compatible sampled trajectory using the learned table.
fn jump(m: &[State], start: usize, gap: usize) -> usize {
    let mut i = 0usize;
    let mut x = start;
    while i < gap
        invariant i <= gap
        decreases gap - i
    {
        if x >= m.len() {
            return m.len();
        }
        x = m[x].next;
        i = i + 1;
    }
    x
}

fn recover() -> bool {
    let log = [
        Tick { source: 3, target: 4, symbol: 2 },
        Tick { source: 1, target: 2, symbol: 1 },
        Tick { source: 2, target: 3, symbol: 0 },
        Tick { source: 4, target: 0, symbol: 3 },
        Tick { source: 0, target: 1, symbol: 0 },
    ];
    let mut m = [State { next: 0, symbol: 0, row: 0 }; 5];
    let ok = latentgap::train(&log, &mut m);
    if !ok {
        return false;
    }
    let r = [
        Reading { lo: 0, hi: 0 },
        Reading { lo: -2147483648, hi: 2147483647 },
        Reading { lo: 3, hi: 4 },
        Reading { lo: 1, hi: 1 },
    ];
    let mut p = [0usize; 5];
    let mut v = [Choice { gap: 0, next: 0, alternate: 0, different: 0 }; 5];
    latentgap::infer(&m, &r, true, &mut p, &mut v);
    let s = latentgap::summarize(&v);
    let a = jump(&m, s.first, v[0].gap);
    let b = jump(&m, a, v[0].gap);
    let c = jump(&m, b, v[0].gap);
    s.starts == 1 && s.first == 0 && s.conflict == v.len()
        && v[0].gap == 2 && v[0].next == 2 && a == 2 && b == 4 && c == 1
}
```

Only state 0 can start this sequence. A gap of two ticks visits
states 0, 2, 4, 1, then 3. The missing symbol is 0 and the next
forecast is **2**. Every gap of the form 2 + 5k with k ≥ 0 gives
the same sampled states.

The [additional cases](src/latentgap.mkt) separate uncertainty about
the initial state from uncertainty about the forecast.

| Readings | Feasible starts | Next symbol |
| --- | --- | --- |
| 0, 1 | 0 or 2 | Both give 0, using gaps 1 and 4 respectively. |
| 0, 1, 0 | 0 or 2 | State 0 gives 2. State 2 gives 3. |
| 3 | 4 | Gap 1 gives 0. Gap 2 gives 1. |
| 8 through 9 | None | No forecast. |

## Using the API

1. Call `train(&log, &mut m)` with n slots for dense IDs 0 through n−1.
   A tick records its **source** symbol. Rows can be shuffled and
   repeated. Every state needs an outgoing row and all its rows must
   agree. Invalid labels, missing rows and conflicts fail. Discard
   the buffer on failure.
2. Supply n scratch words and n choices to
   `infer(&m, &readings, fast, &mut powers, &mut choices)`.
   Use a full i32 interval to mark a missing sample while preserving
   its position. An inverted interval admits nothing. With no readings
   all states are possible and the prediction concerns sample zero.
3. Read `choices[x]` for each state x. A zero `gap` rules it out.
   Otherwise `gap` gives a witness and `next` its next symbol. A
   positive `alternate` gives a second gap yielding `different`.
4. Call `summarize(&choices)`. A zero `starts` means no explanation.
   Otherwise `first` names one viable start. If `conflict == n`, return
   `choices[first].next`. For a conflict index j below n, compare
   `choices[j].next` with the first prediction. If those agree,
   `choices[j].different` is the counterexample. The witnesses need
   not enumerate every admissible gap or symbol.

## Why the finite search covers every positive gap

Write F for the learned one-tick update. If Fᵈ(x) = Fᵉ(x) for one
start x, determinism gives Fⁱᵈ(x) = Fⁱᵉ(x) for every sample index i.
The [proofs](src/latentgap.proof.mkt) derive this from composition,
including transient states before a cycle.

For any gap t greater than n, the first t positive steps visit more
positions than there are state labels. Two positions i and j with
i < j must agree. Advancing both by t−j shows that gap t is
equivalent to the smaller positive gap i+t−j. Consequently a first
missed explanation or prediction beyond n would require t distinct
states, a contradiction. The executable searches 1 through n.

- `identified` proves uniqueness of trained successors and symbols.
- `same_trajectory` and `all_gaps` prove the reduction for all
  mathematical positive delays.
- `consensus` proves that every explanation survives the start filter
  and predicts the reported symbol when there is no conflict.
- `ambiguity` proves that a reported conflict has two genuine
  witnesses whose predictions differ.

The result assumes a closed finite deterministic system, accurate
one-tick training data, one stationary emission per state and one
regular sampling interval. Independent jitter, hidden training
labels and readings outside their stated intervals require additional
modeling.

## Optimization

For n states and r readings, replaying each delay from every state
takes O(n³r + n²) time in the worst case. The optimized schedule
keeps a vector of the d-step successors for all states and applies one
more update per entry to obtain the next power. This takes O(n²(r+1))
time and O(n) scratch. Both schedules stop checking a candidate after
a violated interval and skip starts that already have two disagreeing
predictions. The latter optimization preserves ambiguity witnesses.

## Native benchmark

The [driver](bench/src/main.mkt) learns a cycle from reverse-ordered
tick rows. Every timed solve infers all starts and gaps for nine
readings, summarizes the results, checks the witnesses and hashes the
full vector of choices. Training is outside the clock.

All states in the smaller cycles emit zero, and every sample admits
0 or 1. All starts and gaps survive with a unique predicted symbol.
In the 64-state cycle only state 0 emits 1. The ninth reading must
be 1. The eight initial states divisible by 8 can explain this. For
initial state 0, gaps 8 and 64 fit but predict different symbols.

These are median milliseconds per batch on macOS arm64 from three
release runs, each with 12 alternating-order pairs and a 512 KiB
stack limit. All 108 paired checksums matched.

| States | Solves | Replay ms | Optimized ms | Replayed tick steps | Power updates + jump lookups |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 16,384 | 368 | 31 | 2,592 | 64 + 576 |
| 32 | 512 | 962 | 8.5 | 152,064 | 1,024 + 9,216 |
| 64 | 128 | 1,744.5 | 5 | 1,067,040 | 4,096 + 32,832 |

Work counts are per solve. For the 64-state case the first eight
positions accept every candidate and the last accepts one start per
gap. This takes 1,067,040 tick steps in replay or 4,096 updates
plus 32,832 jump lookups with reuse. The host was contended and
the clock resolution was 1 ms. At 64 states replay ranged from 1,047
to 2,655 ms and the optimized batch from 4 to 307 ms. The counts are independent
of machine speed.

## Verification and reproduction

The library replayed 598/598 native obligations and the benchmark
including its library replayed 656/656. Checked native, ASan and TSan
matched the interpreter on all 13 and 14 tests and examples,
respectively. Coverage was 190/198 library lines and 38/108 driver
lines. Timed runs exercised the clock and output paths separately.
The README example ran as a separate consumer. A disposable copy with
ten changes to training checks, interval acceptance, transitions,
conflict detection and four proof conclusions left twelve goals open.

The locked release reproduced the executable and Ofuda. Independent
verification against the published sources regenerated all 656 goals,
replayed the evidence without search or cache and reproduced the
executable bytes. This was an unreviewed local stage S0 rehearsal with
a trusted native backend.

Use the pinned Makoto 0.2 tools on PATH and a temporary copy from
the repository root. The extra log check rejects differences between
observed outcomes and those stated in examples.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
src=examples/learn-iterate/hidden-clock
p="$out/hidden-clock"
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
bin="$b/target/release/hiddenclockbench"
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
