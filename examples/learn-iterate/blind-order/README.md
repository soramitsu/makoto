# Learning a hidden machine with an unknown sensor and clock

Given an ordered log and an upper bound on substitutions, `blind::learn`
first minimizes the number of hidden states, then minimizes mismatches at
that size. It constructs a deterministic update, a fixed sensor map,
an initial state and a positive delay for each gap. Neither the hidden
states, update, sensor, number of states nor any timestamps are inputs.

The assumptions matter. A reading is a single `u64` symbol with equality
as the only evidence. The underlying sensor is a fixed, total function
of hidden state. A substitution changes one reported symbol. Sampling
may advance by any positive number of ticks, independently at each gap. The
model has no inputs or resets. This setting allows an exact solution
even with many-to-one sensors. Drift, per-channel error costs, known
sampling rates and stochastic emission laws need other models.

## Example

The `blindorder` package exports module `blind`. The benchmark manifest
shows how to depend on it. This complete client fits two budgets to
one prepared log.

```makoto
fn main() -> u8 {
    let log = [9u64, 4, 9, 3, 4, 9, 7];
    let mut profile = [0usize; 7];
    let mut emit = [0u64; 4];
    let mut state = [0usize; 7];
    let ok = blind::prepare(&log, &mut profile);
    if !ok {
        return 1;
    }
    let f = blind::learn(&log, 3, &profile, &mut emit, &mut state, true);
    if f.states != 2 || f.misses != 2 || emit[0] != 9 || emit[1] != 4 {
        return 2;
    }
    if !blind::audit(&log, 3, &profile, &emit, &state, f, true) {
        return 3;
    }
    let g = blind::learn(&log, 1, &profile, &mut emit, &mut state, true);
    if g.states != 3 || g.misses != 1 || emit[2] != 3 {
        return 4;
    }
    0
}
```

With budget three, one state can explain only the three occurrences of
9. Two states emitting 9 and 4 explain five observations. Starting at
state zero, the assigned states are `[0, 1, 0, 0, 1, 0, 0]`. The learned
ring alternates zero and one. Delays `[1, 1, 2, 1, 1, 2]` reconstruct
that path, so the readings 3 and 7 are the only substitutions. Tighten
the budget to one and either 3 or 7 could be the third emission. The
implementation breaks ties by choosing the smaller symbol.

## API

* `prepare(log, &mut profile)` requires equal lengths for success.
  Entry `i` counts occurrences of `log[i]` through `i` inclusive.
  Reuse it across budgets on the same log. With `fast = true`,
  `learn` and `audit` require this exact profile by contract.
  With `false` both recompute counts directly and accept an empty profile.
* `learn(log, budget, profile, &mut emit, &mut state, fast)` returns
  `Fit { states, misses, cutoff }`. Provide one state slot per reading
  and enough emission slots for the returned states. The log length
  always suffices. Ignore outputs when `states == 0`, including empty
  logs, insufficient storage and failed certification. A successful
  fit uses the first `states` emission slots. Unmatched readings go to
  state zero. A nonempty log needs at least one state even when the
  budget covers every reading.
* `audit(log, budget, profile, emit, state, fit, fast)` checks a proposed
  certificate. Use the direct path to check an external answer without
  relying on a saved profile. Success certifies the two objectives
  below. Rejection means the supplied certificate failed.
* Start at `state[0]`. For `d = fit.states`, `advance(d, s)` is the next
  state and `emit[s]` is the current prediction. Between successive
  assigned states `s` and `y`, `gap(d, s, y)` returns a positive number
  of ticks in `1..=d`. A repeated state takes a full revolution. These
  delays witness feasibility. Additional revolutions are possible.

## Why this is optimal

The last occurrence of each symbol has the largest prefix count for
that symbol, its total frequency. Select the largest remaining total
until the unmatched count fits the budget. For the final selected
frequency `c`, let `E` count all occurrences beyond the first `c` of
each symbol. Every selected symbol contributes at least `c` matches
and every symbol occurring more than `c` times is selected. With `d`
selected symbols, the fit therefore matches `E + d*c` readings.

Now give a rival arbitrary state assignments at all observed positions.
Any sampled deterministic machine induces such an assignment, including
machines with unseen states, repeated emissions and different update
rules. At most `c` early matches can come from any one state's fixed
emission. Even crediting all excess positions, a rival with `m` states
can match at most `E + m*c` readings. Consequently no rival with at
most `d` states achieves more matches. For `d > 1`, losing `c` matches
exceeds the budget, so no smaller rival is feasible. A cycle realizes
every assignment because no gap has an upper bound. This explains why
counts settle the optimum while order determines the timing witness.

The checked `ceiling`, `best` and `minimum` lemmas quantify over rival
emission and assignment tables. `learn` checks its certificate before
returning a positive state count. `gap` proves the walk reaches its
target. These contracts certify every success. They do not prove that
the selection routine always succeeds given adequate storage, or that
the tie-break is unique.

## What the data leave ambiguous

A small machine need not recover the teacher. Even the two one-state
models emitting zero and `u64::MAX` tie for the log
`[0, u64::MAX, 0, u64::MAX]` with budget two.

For a stronger ambiguity witness without a size bound, choose sample
index `p`, positive horizon `h` and any proposed symbol `v`. Give every
sample its own state, insert `h` states after `p` emitting `v`, then
end in a self-loop. The state at absolute tick `t` is
`min(t, log.len() + h)`. Query the sensor with
`alternative(log, budget, p, h, v, t)`. The sample times
`instant(p, h, i)` equal `i` through `p` and `i + h` afterwards.
All readings are preserved, yet tick `p + h` emits `v`. Even with
zero budget, two choices of `v` prove that a particular future tick
cannot be inferred over all compatible machines. With positive budget
and `h = 0` the construction can change sample `p` itself while
preserving every other sample. With zero budget the observed sample
is fixed.

`deterministic`, `ordered`, `preserved` and `arbitrary` prove the chain,
order, preserved observations and free choice over mathematical
integers. The executable witness takes a `u64` horizon and `u128`
timestamps and computes a reading without allocating the chain.

## Native measurements

For a log of length `N` and a result with `d` states, direct fitting
takes `O(d N²)` time in the worst case. Preparing the occurrence
profile once takes `O(N²)` time and `N` extra words. Subsequent fits
take `O(d N)` each, including the final audit. These paths use only
caller storage and a constant amount of stack in the library.

The release driver cycles evenly through symbols spaced by 4,294,967,297.
Each timed batch alternates budgets `N/2` and `N/4` on one log. The
optimized time includes one preparation per batch. Both paths construct
the emissions and assignments, certify each fit, check expected size,
error count, boundary labels and the first delay, and combine a checksum.
A zero-duration measurement, invalid fit or checksum disagreement fails
the run.

On an Apple M2 Ultra running macOS 27.3, three launches with 12 pairs
per row per launch gave these results. Times are median batch times.
Speedups are medians of the 36 individual direct/prepared ratios.

| Readings | Symbols | Fits per batch | Direct ms | Prepared ms | Paired speedup | Prepared wins |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 16 | 8 | 32,768 | 32.5 | 7.5 | 2.58× | 30/36 |
| 64 | 16 | 4,096 | 116 | 37.5 | 2.67× | 28/36 |
| 128 | 64 | 512 | 194 | 32 | 5.39× | 31/36 |

All 108 pairs matched. The shared host had substantial timing variability.
For 128 readings the three per-launch median ratios ranged from 2.73×
to 13.81×. These numbers measure repeated fitting with many ties.
Preparation may offer little benefit for a single low-budget query on
a nearly constant log.

Before timing, every launch runs a separate oracle for all 243 length-five
ternary logs, budgets zero through five and both implementations, giving
2,916 fits. The oracle computes the maximum and minimum counts among
three symbols directly, checks both objectives and replays all four gaps
by single steps. Additional controls include tied optima, an invalid
replacement sensor, short output storage, a maximum-length inserted
block and zero-horizon ambiguity. The driver exits nonzero on failure.

## Reproduction

Use the pinned Makoto 0.2 tools from the repository root.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
src=examples/learn-iterate/blind-order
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
bin="$b/target/release/blindorderbench"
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

The driver prints reading count, distinct symbols, fits per batch,
pair index, direct milliseconds, prepared milliseconds and checksum.
The direct path runs first on even indices. All three launches completed
with 36 output rows each and a 512 KiB stack.

The library replayed 410/410 proof obligations and passed 21/21 tests
and examples. The driver including its dependency replayed 526/526 and
passed 24/24. The interpreter, checked native, ASan and TSan agreed,
with no observed example differences. Interpreter coverage reached
184/198 library lines and 99/180 driver lines. Timed loops and exhaustive
enumeration run in the release executable. The standalone example above
also built with native proofs and returned zero.

In a disposable copy, corrupting the occurrence count, excess threshold,
tightness check, repeated-state delay and zero-horizon substitution
together left seven proof obligations open across those five functions.
The original locked rebuild matched the binary and Ofuda byte for byte.
Independent verification against these sources replayed all 526 evidence
objects with no cache or search. These are unreviewed specifications
with the stage S0 trusted native backend.
