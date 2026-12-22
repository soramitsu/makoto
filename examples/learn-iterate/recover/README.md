# Recovering hidden initial states from later observations

This native Makoto package learns a shared nonlinear recurrence and
recovers starting values without a seed list or a chosen search range.
It handles two observation models.

* `rewind::learn` fits multiple episodes. Each episode has two trusted
  consecutive samples at any tick. Additional measurements may be missing,
  uncertain or corrupted.
* `rewind::consensus` fits one episode from pairs of consecutive readings
  at arbitrary ticks. **No individual pair needs to be trusted.** The
  allowed number of bad pairs must be strictly below half the total.

Both methods require a finite bank of candidate update expressions. They
exploit the reversible structure of a second-order recurrence.

```text
u(t + 2) = F(u(t + 1)) − u(t)
```

Here `F` is a runtime expression DAG. It can include products, comparisons
and branches, and can itself be many-to-one. Given two adjacent samples
`a,b` the preceding sample is always `F(a) − b`. Reverse this step to tick
zero to recover both initial values. Even for a square, there is no
square-root or sign ambiguity. Feedback laws outside this form and purely
isolated samples with no consecutive pair require other methods.

With isolated observations, see [quadratic feedback](../gaps/README.md)
for a two-tick separation, [threshold feedback](../distant/README.md)
for intervals at arbitrary ticks and [finite-state feedback](../spaced/README.md)
for irregular, noisy observations.

## Example with two corrupt pairs

The candidate functions are `z²+1` and `z²`. Of five observations, only
three belong to the same trajectory. The first two are wrong. The learner
selects the second program and recovers `(-1,1)`. Tick zero was never
observed. The next value after the last observed pair is 2,109 at tick 6.

The following Makoto function body returns true. Use a dependency on
`recover` as in [bench/Kamotsu.toml](bench/Kamotsu.toml).

```makoto
let code = [
    rewind::Op { tag: 0, a: 0, b: 0, c: 0, literal: 0 },
    rewind::Op { tag: 4, a: 0, b: 0, c: 0, literal: 0 },
    rewind::Op { tag: 1, a: 0, b: 0, c: 0, literal: 1 },
    rewind::Op { tag: 2, a: 1, b: 2, c: 0, literal: 0 },
];
let bank = [3usize, 1];
let obs = [
    rewind::Anchor { tick: 1, a: -2, b: 1 },
    rewind::Anchor { tick: 2, a: 1, b: 3 },
    rewind::Anchor { tick: 1, a: 1, b: 2 },
    rewind::Anchor { tick: 2, a: 2, b: 3 },
    rewind::Anchor { tick: 4, a: 7, b: 46 },
];
let mut scratch = [rewind::State { a: 0, b: 0 }; 5];
let mut work = [0i128; 4];
let fit = rewind::consensus(&code, &bank, &obs, 2, true, &mut scratch, &mut work);
if fit.status != 2 || fit.first != 1 || fit.seed.a != -1 || fit.seed.b != 1 {
    return false;
}
let answer = rewind::project(&code, bank[1], fit.seed, 6, &mut work);
match answer { Some(v) => v == 2109, None => false, }
```

The [executable examples](src/rewind.mkt) also recover the two initial
states `(-1,1)` and `(3,-2)` together. Their trusted pairs begin at ticks 2
and 1 respectively. The additional log contains interval readings, a
rewind to tick 1, repeated ticks and a damaged value. With budget one,
`forecast` recovers tick zero in the second episode and projects tick 6 in
the first. Other examples exercise a recovered value of `2^126`, arithmetic
failure, invalid DAGs and ties.

## Reading the result

| Status | Multiple episodes with trusted pairs | One episode with uncertain pairs |
| ---: | --- | --- |
| 0 | Invalid or inconclusive | Invalid or inconclusive |
| 1 | All programs exceed the budget | All programs exceed the budget |
| 2 | Unique best program within budget | Exactly one program within budget |
| 3 | Two programs tie for the minimum | Two programs are within budget |

Each `Anchor { tick, a, b }` records `u(tick)` and `u(tick+1)`. Each
`State { a, b }` returned as an initial state records `u(0)` and `u(1)`.
The output indices `first` and `other` refer to entries in `bank`. Read
`first` on status 2 or 3 and `other` only on status 3. Duplicate entries
remain distinct program hypotheses.

* `learn` takes a bank of root indices, one anchor per episode and a log
  of `Reading { episode, tick, lo, hi }`. Omit missing readings. Each
  value outside the closed interval costs one miss. Repeats count
  independently. An empty log gives every candidate zero misses.
  On status 2 or 3, the learner writes the initial states of all episodes
  for the first winner into `seeds` and returns the minimum `misses`.
  `forecast` refits and answers a given episode and tick only on a unique
  optimum. Other candidates inside the budget may disagree. Keep held-out
  values out of both the log and the trusted pairs.
* `consensus` counts one miss for a pair when either component is wrong.
  Overlapping or repeated observations count as individual pairs. The
  method abstains on two feasible programs even when one has fewer misses.
  Success returns the state in `seed`. A tie supplies a second witness
  in `second`. Use `project` after checking status 2. `invert` and
  `project` also work independently with a known root.
* Supply exactly one scratch `State` per anchor and at least one `i128`
  scratch cell per expression node. Both learners take a `fast` flag.
  The two execution schedules share the same [contracts](src/rewind.spec.mkt).
  Scratch contents are unspecified on failure.

Node tags follow [the parent package](../README.md). Tag 0 reads the
scalar variable with `a = 0`, tag 1 supplies a signed literal, and tags
2 through 7 implement add, subtract, multiply, less than, equality and
conditional selection. All three operands of these latter tags refer to
earlier nodes. The evaluator computes every node through the selected
root, including both branches of a selection. It uses checked `i128`
arithmetic and `usize` tick indices. An overflow, even on a losing
candidate or corrupt pair, can make fitting inconclusive. Consensus
can stop once two witnesses establish ambiguity. A query never computes
an unnecessary following tick.

## Guarantees and cost

The [proofs](src/rewind.proof.mkt) use mathematical integers.
`reverse` proves the inverse identity by induction for every nonnegative
tick. `unique` proves that every initial pair reproducing an anchor must
equal its recovered state. For consensus, `agreement` equates matching
that state with matching both forward observations. `sole` proves
uniqueness for a fixed program below the half-corruption threshold.
`excluded` rules out every mathematical initial pair when a program has
no supported candidate. The proof covers values outside the machine
range. Executable success still requires checked intermediates. The
guarantees concern the supplied program family and corruption assumptions.
They cannot establish that a real process belongs to that family.

For an anchor at tick `t`, inversion takes `t` recurrence steps. Baseline
scoring restarts from the recovered seed on every measurement. Fast
scoring reuses the latest usable state among the seed, trusted pair and
previous row for the same episode. Grouped increasing observations
therefore require only one forward sweep per episode. Rewinds can force
replay. Both schedules reconstruct the winning states once more to keep
memory linear in the number of observations and expression nodes.

For consensus, both schedules invert each pair once per program. Baseline
selection checks the support of each implied state until one meets the
budget, taking up to quadratic comparisons in the number of pairs.
Boyer–Moore cancellation plus a second support check uses linear
comparisons. The vote alone is insufficient when there is no majority
or when the budget is tighter than a simple majority.

## Native benchmark

The [driver](bench/src/main.mkt) checks the expected program, initial
states and held-out sample before each pair. It rotates the candidate
order within each timing batch and alternates which implementation runs
first over 16 pairs. The two results must yield identical checksums.
These include the selected program and recovered state values. Data
generation and the held-out checks are outside the timed loops.

* Short, forward and rewind use two episodes starting at `(-1,1)` and
  `(-2,2)` with the nonlinear absolute value and zero as candidate
  functions. The driver checks against a separately tabulated period-nine
  orbit. Short uses two readings. The other cases use two runs of twelve
  observations plus one damaged reading, with increasing or decreasing
  tick order within each run. Forward reuse helps most on increasing logs.
* Vote 5 and Vote 257 use the square and square-plus-one candidates
  from the example. The first 2 or 128 pairs are corrupt respectively.
  The slower path counts support repeatedly, including for candidates
  that cannot reach the budget.

Three runs of the same byte-identical arm64 executable produced 48
pairs per workload. All 240 paired checksums matched. The table reports
pooled median elapsed milliseconds per batch, including all outliers.

| Workload | Calls | Baseline ms | Fast ms | Fast wins | Ties |
| --- | ---: | ---: | ---: | ---: | ---: |
| Short | 32,768 | 13 | 12.5 | 34 | 0 |
| Forward | 4,096 | 253.5 | 13.5 | 48 | 0 |
| Rewind | 1,536 | 84 | 61.5 | 31 | 0 |
| Vote 5 | 16,384 | 5 | 4 | 29 | 10 |
| Vote 257 | 384 | 174 | 4 | 43 | 0 |

These are local observations under substantial contention. The last run
used about 2.7 seconds of CPU over 13.3 seconds elapsed. Individual runs
even reversed the median ordering on Short and Rewind. Vote 5 often tied
at the millisecond timer resolution. Forward and Vote 257 showed the
clearest improvements. The ratios of medians are especially sensitive to
scheduling on this host.

As a timing-independent check, consider Forward with the earlier tick
schedule. Per fit, both programs together require 904 recurrence steps
to score the readings from scratch, or 102 with continuation. Both also
pay 12 steps for inversion and reconstructing the winner. For Vote 257
the baseline performs 386 full support counts across both programs,
compared with two cancellation passes and two full counts on the fast
path. Inversion work is identical between the two schedules.

## Reproduction

Run from the repository root with Makoto 0.2 tools on the path.
Only the new package is needed. A temporary copy keeps generated files
outside the example.

```sh
set -e
export KAMOTSU_EVIDENCE_CACHE=off
src=examples/learn-iterate/recover
out="$(mktemp -d)"
p="$out/recover"
b="$p/bench"
mkdir -p "$b"
cp -R "$src/Kamotsu.toml" "$src/src" "$p/"
cp -R "$src/bench/Kamotsu.toml" "$src/bench/src" "$b/"
kamotsu --package "$p" fmt --check
kamotsu --package "$b" fmt --check
kamotsu --package "$p" check
kamotsu --package "$p" proof-coverage --report "$out/coverage.json"
kamotsu --package "$p" test --native --sanitize --coverage-report "$out/tests.info"
kamotsu --package "$b" test --native --sanitize --coverage-report "$out/bench.info"
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/recoverbench"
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

The library replayed all 839 S0 obligations. All 20 tests and examples
passed in the interpreter, checked native builds, ASan and TSan. The driver
adds five portable examples for 25 in total. Executable line coverage
was 379 of 425 in the library and 82 of 174 in the driver. The portable
examples use short trajectories because checked interpretation expands
the recursive trajectory specification. The native release separately
runs and validates the full benchmark. The example in this README was
also checked and run in a temporary package.

Ten disposable mutations failed replay with K0201. They swapped the
recovered pair, reversed the subtraction operands, excluded the lower
interval endpoint, reused the wrong episode, excluded the budget
boundary, forecast from a program tie, added instead of subtracting,
increased the vote count on a mismatch, reversed the final support
test and allowed half the input pairs to be corrupt.

The locked rebuild reproduced the executable and Ofuda byte for byte.
Independent verification accepted all 970 release goals at S0 with a
trusted native backend and an unreviewed specification. Kamotsu reported
Ofuda identity
`7a03531ceae819b143d51eb483714e22d762ba9b976e14449b4a92aed15dd335`
and artifact identity
`90794c51dd232c8141977acadcb9799abe59319bd24dc4d3e0dc921778b4365c`.
