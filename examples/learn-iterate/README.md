# Learning nonlinear state updates from an expression pool

The native Makoto package `iteration` uses the module `dag`. It chooses
one expression per output channel from a supplied set of candidates.
The expression graph, number of state channels, nesting depth and number
of iterations are runtime inputs. Updates can multiply two evolving
channels, include comparisons and select nested expressions. Feedback
can grow without bound over mathematical integers and need not have a
polynomial or periodic trajectory.

The [library](src/dag.mkt) includes a stack-safe evaluator that computes
each node once per transition. The [source specification](src/dag.spec.mkt)
defines each output by recursively following expression edges and
old-state references. The [proof](src/dag.proof.mkt) connects both the
iterative and recursive implementations to that mathematical definition.

## Learning directly from observations

For an unknown number of hidden states, [compare three learners on a
65-state binary stream](compare-wide/README.md). Use [wide-order](wide-order/README.md)
for exact readings at a shared unknown period or [wide-clock](wide-clock/README.md)
for masked and interval readings. With independent gap windows,
[wide-search](wide-search/README.md) learns the orbit, sensor and
elapsed times together. [Wide-jitter](wide-jitter/README.md) takes
calibrated transitions and supports noisy readings and unknown
transient sensors. All four use caller-sized slices.

Use [certified joint search](wide-search/complete/README.md) to
prove that the learned model is minimum or that every size through
a cap is impossible. It checks a rejection record and uses a
[disjoint-interval lower bound](wide-search/packing/README.md)
and [exact delay representatives](wide-search/window/README.md)
to omit redundant branches.

If both elapsed times and the mapping from states to sensor values
are unknown, [run the joint example](compare-blind/README.md). The
[order-only learner](blind-order/README.md) fits a minimal machine
with a noise budget. The [independent-gap learner](blind-jitter/README.md)
searches both the update and the sensor. The [shared-clock learner](blind-clock/README.md)
infers possible sampling intervals and sensor values from separately
observed transitions and a sequence of partial readings.

When several hidden states can produce one reading and the clock
is missing, [compare three learners on one process](compare-hidden/README.md).
Use [hidden-order](hidden-order/README.md) with no known sensor,
[hidden-jitter](hidden-jitter/README.md) with a known sensor and
independently uncertain durations, or [hidden-clock](hidden-clock/README.md)
with a learned update and a shared unknown sampling interval. The
example asks separately about the next state and its visible reading.

When elapsed times are missing, start with the
[three timing experiments](compare-time/README.md). Use
[untimed](untimed/README.md) when only the order is known,
[jitter](jitter/README.md) for independently uncertain intervals with
a global error budget, or [clockfit](clockfit/README.md) to infer a
common duration from complete one-step training data and calibration
pairs. Each implementation includes reference and optimized paths.

[Try all three learners on one process](compare-feedback/README.md).
Two forecasts use different evidence for the same five-step answer.
A third estimates a missing transition and reports its uncertainty.

With no assumptions about the shape of a deterministic update,
use [freeform](freeform/README.md) for exact transitions between
variable-length states or [consensus](consensus/README.md) for
noisy reports at known delays. Both can abstain. For a numerical
estimate outside the observations, [slope bounds](envelope-fit/README.md)
make the extra regularity assumption explicit.

With no candidate pool, use [integer polynomial discovery](discover/README.md)
for exact scalar transitions, [interval decision trees](induce/README.md)
for paired states with uncertain next values, or [finite orbit inference](infer-states/README.md)
for sparse binary readings. Each package includes a worked example,
proofs, tests and a native benchmark. See the [guide](../../docs/learn.md#learning-feedback-without-a-list-of-models)
for how the assumptions affect forecasts.

## Example

Suppose the supplied expressions include `x*y`, `x+y` and the same
operations in reversed operand order. The following example fits
`x' = x*y` and `y' = x+y` from the first two transitions. It validates
the third transition, then checks a different starting state against
teacher expressions selected independently. The caller returns `bool`.

```makoto
let code = [
    dag::Op { tag: 0, a: 0, b: 0, c: 0, literal: 0 },
    dag::Op { tag: 0, a: 1, b: 0, c: 0, literal: 0 },
    dag::Op { tag: 4, a: 0, b: 1, c: 0, literal: 0 },
    dag::Op { tag: 2, a: 0, b: 1, c: 0, literal: 0 },
    dag::Op { tag: 4, a: 1, b: 0, c: 0, literal: 0 },
    dag::Op { tag: 2, a: 1, b: 0, c: 0, literal: 0 },
];
let a = [3i128, -2];
let b = [-6i128, 1];
let c = [-6i128, -5];
let d = [30i128, -11];
let mut roots = [0usize; 2];
let mut left = [0i128; 6];
let mut right = [0i128; 6];
let fit = dag::learn(&code, &a, &b, &c, &d, &mut roots, &mut left, &mut right);
if !fit || roots[0] != 2 || roots[1] != 3 { return false; }
let teacher = [4usize, 5];
let initial = [-1i128, 5];
let mut result_pair = [0i128; 2];
let checked = dag::certified(&code, &teacher, &roots, &initial, 1,
                             &mut result_pair, &mut left);
checked && result_pair[0] == -5 && result_pair[1] == 4
```

The program is an array of nodes in dependency order. References and
channel numbers are zero-based. Each output root is the index of a node.
All input nodes read the same old state before any output is committed.

| Tag | Value at the node |
| ---: | --- |
| 0 | The old value of channel `a`. |
| 1 | The signed `literal` field. |
| 2 | Value at `a` plus value at `b`. |
| 3 | Value at `a` minus value at `b`. |
| 4 | Product of values at `a` and `b`. |
| 5 | One if the value at `a` is less than the value at `b`, zero otherwise. |
| 6 | One if the values at `a` and `b` are equal, zero otherwise. |
| 7 | Value at `b` when the value at `a` is nonzero, otherwise value at `c`. |

For tags 2 through 7, all three operand indices must name earlier nodes.
Set `c` to zero for binary operations. Selection is eager. An explicit
clock can be represented by a channel initialized to zero with an
increment-by-one update.

## Selection, certificates and costs

- `learn` takes four consecutive state vectors and two work slices with
  one slot per node. For each channel it selects the first node matching
  the two training transitions. It then replays all three transitions,
  including the held-out fourth state. Ties use pool order. A holdout
  mismatch rejects the proposal without training on that holdout.
- `proves` checks an independent vector of teacher roots in the same
  expression pool. It accepts identical roots or addition, multiplication
  and equality nodes with swapped operands. More complicated equivalent
  rewrites may be rejected. A fit alone guarantees the four observations.
  For example, identity and squaring agree forever on an initial zero.
  They disagree after one step from two. A certificate rejects this pair.
- `run` evaluates the selected program in a forward pass, then gathers all
  outputs. Given P nodes and C channels, its storage is a C-element state
  and a P-element scratch slice supplied by the caller. Training scans
  up to P nodes per channel and uses two P-element work slices. Work per tick is
  O(P+C) for fixed-width arithmetic. All nodes are evaluated, including
  unused candidates. The implementation consumes no recursive call stack.
- `resume` advances from a proved state at tick `from` to a tick
  `to >= from`. It shares the iterative loop with `run` and computes
  just `to - from` transitions. The contract requires every supplied
  state channel to equal `state_at(code, roots, init, from, j)`.
  The preceding successful `run` or `resume` establishes that fact.
  Keep the program and seed unchanged. The evaluator checks the
  program structure and workspace on each call. It does not replay
  the history to authenticate arbitrary saved values. After a failure
  discard the state and scratch contents.
- `reference` recursively evaluates each output independently and stages
  the next state in a C-element scratch slice. Repeated subexpressions
  can multiply the work. Use it only with shallow input programs.
- `certified` checks the teacher and runs the shared evaluator. On success
  its postcondition names the original teacher's output at every channel.
  For repeated use, one successful `proves` suffices if code and both
  root vectors remain unchanged.

For a concrete continuation, use the same `code` and `roots` as in
the example above, starting a new episode.

```makoto
let seed = [2i128, 3];
let mut state = [0i128; 2];
let mut work = [0i128; 6];
let first = dag::run(&code, &roots, &seed, 1, &mut state, &mut work);
if !first { return false; }
let later = dag::resume(&code, &roots, &seed, 1, 3, &mut state, &mut work);
later && state[0] == 330 && state[1] == 41
```

The row at tick one is (6, 5). Advancing twice recovers the missing
row (30, 11) on the way to (330, 41). The [sparse learner](partial/README.md)
uses this property for missing ticks and channels. The [noisy learner](noisy/README.md)
also accepts interval measurements and an outlier budget. Both restart
on a rewind or episode change. When even the initial state is unknown,
[`infer::learn`](latent/README.md) chooses the shared update and a
starting vector for each episode from finite alternatives.

Two related learners can infer the initial values directly.
[`rewind::learn`](recover/README.md) reverses a nonlinear second-order
recurrence from a later adjacent pair per episode. `rewind::consensus`
can use a collection of noisy pairs from one episode without trusting
any one of them. [`couple::learn`](unordered/README.md) fits both
offsets and all compatible starts of the product-and-sum update from
two exact later rows. Swapped initial coordinates are indistinguishable
unless an initial observation breaks the tie.

### If no two samples are consecutive

| Observations and feedback law | Learner | What remains uncertain |
| --- | --- | --- |
| Two exact readings two ticks apart and optional noisy intervals for quadratic feedback | [`bridge::learn`](gaps/README.md) | Both signs of the missing sample can fit. The offset must be among the supplied values. |
| Unordered intervals for an integer process that adds one below an unknown threshold and two afterward | [`switching::learn`](distant/README.md) | It returns the range of possible starts and the corresponding threshold constraints. Every interval must hold. |
| Scattered, possibly corrupted emissions from candidate finite feedback graphs | [`skip::learn`](spaced/README.md) | It scores all starts of all supplied graphs. `skip::forecast` requires agreement across the fits in budget. |

The first method recovers earlier states by reversing the recurrence.
The second solves interval constraints directly. The third composes
transitions to jump over long unobserved intervals.

These are exact programs selected from a user-provided grammar. The
learner does not synthesize missing nodes or infer arbitrary new constants.
A program can have any finite width and depth subject to available memory
and machine indexing. Runtime states, literals and intermediates use signed
`i128`. Iteration counts use `usize`. A failed call can leave partial
writes, so discard its mutable outputs. Malformed graphs, invalid roots,
insufficient buffers, failed checks and arithmetic overflow cause rejection.
The recursive reference can succeed when the shared path overflows on an
unused candidate. The certificate concerns the mathematical result and
does not equate failure schedules.

Products of two signed 64-bit operands use one widened multiplication.
For wider values, the evaluator uses checked addition and doubling,
with a signed multiplier that can reach the most negative integer
without computing its positive magnitude at runtime.

## Why the certificate covers unseen states

Each ordinary edge points to an earlier node. An input edge crosses to
the prior transition and can then point anywhere in the graph. The
mathematical expansion at node i and time n therefore needs at most
`P*n+i+1` node visits on any path. The `stable` lemma proves all sufficient
expansion budgets give the same answer. This bound is computed in the
specification only. It imposes no fixed limit on graph size or query count.

The `unpack` lemma expresses each source node using its immediate children
or an old channel. The shared evaluator maintains that all previously
computed slots have those source values. The `transport` lemma follows
operand edges by decreasing node index, and old-channel edges by decreasing
time. On each old-channel edge, `swapped` accounts for any certified change
in output roots. Finally, `induction` proves teacher and learned values
agree for every initial `i128` vector of the declared width, every channel and
every nonnegative mathematical count.


## Reproduction

Run from the repository root with Makoto 0.2 tools on your path.
The temporary directory keeps build artifacts and generated locks out
of the source tree.

```sh
set -e
export KAMOTSU_EVIDENCE_CACHE=off
out="$(mktemp -d)"
b="$out/bench"
mkdir -p "$b"
cp -R examples/learn-iterate/Kamotsu.toml examples/learn-iterate/src "$out/"
cp -R examples/learn-iterate/bench/Kamotsu.toml examples/learn-iterate/bench/src "$b/"
kamotsu --package "$out" fmt --check
kamotsu --package "$b" fmt --check
kamotsu --package "$out" check
kamotsu --package "$out" proof-coverage --report "$out/coverage.json"
kamotsu --package "$out" test --native --sanitize --coverage-report "$out/tests.info"
kamotsu --package "$b" test --native --sanitize --coverage-report "$b/tests.info"
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/dagbench"
cp "$bin" "$out/first"
cp "$bin.ofuda" "$out/first.ofuda"
kamotsu --package "$b" build --release --native-proofs --locked --unreviewed
cmp "$out/first" "$bin"
cmp "$out/first.ofuda" "$bin.ofuda"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/Kotowari.toml"
kamotsu --package "$b" verify --unreviewed --policy "$out/Kotowari.toml" "$bin.ofuda" "$bin"
for trial in 1 2 3 4; do
    (ulimit -s 512 && "$bin") > "$out/timings.$trial"
done
cat "$out"/timings.*
```

The library replayed all 806 obligations. All 19 library and 20
driver tests and examples agreed across interpreter, checked native,
ASan and TSan builds. These counts overlap. Portable coverage was
310 of 352 executable library lines and 36 of 264 driver lines.
The release run exercises the timed driver separately. Continuing
through a gap, repeating a tick, insufficient workspace, a backward
request and signed overflow are covered by examples. For negative
proof controls, starting the shared loop at zero regardless of the
input tick and removing the backward-tick guard each caused an open
obligation (`K0201`) in disposable copies.

## Native benchmark

The [driver](bench/src/main.mkt) constructs both a three-channel and a
sixteen-channel loop. Here r, r' and x' are shared expressions. Each z
channel has its own stored value.

```text
r     = x − y
r'    = (if r > 0 then −2 else 3) − r
x'    = x + r*r
y'    = x' − r'
z[j]' = z[j] + x'                         j ≥ 2
```

Both x and y influence the other through a changing sign test and a
square. The magnitude of r grows by five every two iterations. Each
z channel uses the same upcoming x. The teacher uses commuted operand
order on the final additions for x and z. The learner must recover
a different root for x, reject a corrupt holdout and pass the independent
certificate.

The training data start with `x = 4`, `y = 1`, `z[j] = 100*j`.
Before timing, both evaluation schedules must match an independent oracle
starting at `(3, −5)` and `(−2, −1)`, with all z channels initially 17,
at every count from zero to 15. An additional preflight checks a chain of
2,048 nodes for three steps on the iterative path only. The chain maps
7 to 6,145 without making 2,046 nested additions on the call stack.

The native driver alternates order over 16 pairs per workload.
Each pair uses the same pseudorandom initial query ticks from 8 to 15
and folds every output channel into a checksum. The recursive baseline
interprets the teacher's individual expression trees. The verify
baseline rechecks the certificate before every shared evaluation.
The shared column uses the previously checked roots. Both timings
include program validation and state initialization. They exclude
training.

The restart workload requests eight rows per episode, beginning at
tick n and advancing two ticks at a time. The baseline recomputes
each row from the seed. The shared evaluator starts at n and calls
`resume` seven times. This changes the number of transitions per
episode from `8*n + 56` to `n + 14`. Both paths fold all eight rows
into their checksums.

The table summarizes four arm64 release runs under a 512 KiB process
stack limit. Times are median wall milliseconds per batch across 64
pairs per row. The last row counts episodes. Wins and ties use the
two times within each pair.

| Baseline | Channels | Calls or episodes | Baseline ms | Shared ms | Wins | Ties |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Recursive | 3 | 16,384 | 240 | 17.5 | 58 | 0 |
| Recursive | 16 | 4,096 | 328 | 9 | 62 | 0 |
| Verify | 16 | 4,096 | 30.5 | 18.5 | 32 | 5 |
| Restart | 16 | 1,024 | 183 | 5 | 63 | 0 |

All 256 pairs matched checksums, including across launches. The host
was heavily loaded. The ratio between median times is sensitive to
scheduling. For example, certificate reuse had a median paired ratio
of just 1.01×. The transition counts are independent of host load.

Both builds replayed all 1,007 obligations. The locked executable and
Ofuda matched the first build byte for byte. Independent verification
replayed all 1,007 evidence objects without search or cache. This was
a local S0 run with the trusted native backend and an unreviewed
specification. The executable has file SHA-256
`9b98419b3f0f59cd83ac57473993e9db8dbb032210811e17cafa4c86fd0edbf8`.
Kamotsu reports Ofuda identity
`f8ecc078ef9b8333c9c3c847a7240601d2454e09305d7ab29319322b0059f0b6`.
