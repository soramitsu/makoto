# Nonlinear feedback from isolated observations

This Makoto library jointly infers a finite feedback law and its initial
state. It accepts isolated measurements at arbitrary unsigned ticks in
any order. No consecutive pair, trusted reading, starting value or list
of seed candidates is required. The finite transition graphs supplied
by the caller define the possible laws and state domain. This is model
selection over those graphs. It cannot infer an arbitrary new graph
outside the supplied family.

## Worked example

The executable [`cubic` example](src/skip.mkt) supplies the two laws
`x → (x³ + 1) mod 5` and `x → (x³ + 2) mod 5`. Emissions are the current
residue. The records arrive in the following order.

| Tick | Inclusive observation |
| ---: | --- |
| 9 | 1 |
| 2 | 2 |
| 16 | −40 through −35 |
| 6 | 2 through 3 |
| 12 | 0 |

With one outlier allowed, only the first law at initial state zero fits.
Its cycle is `0, 1, 2, 4`, and its emission at the held-out tick 14 is
2. Tick 16 contributes one miss for every candidate.

The following calls use `c` and `log` exactly as in that example. Specify
`spaced` as a dependency and refer to its module as `skip`.

```makoto
let mut a = [0usize; 10];
let mut b = [0usize; 10];
let mut scores = [0usize; 10];
let f = skip::learn(&c, &log, 1, true, &mut a, &mut b, &mut scores);
if f.status != 2 || f.first != 0 || f.misses != 1 { return false; }
let g = skip::forecast(&c, &log, 1, 14, true, &mut a, &mut b, &mut scores);
g.status == 2 && g.value == 2
```

## Inputs and results

- Use one `skip::Node { law, next, emit }` per state. `law` is a
  user-defined identifier. `next` is an absolute row index in the
  combined array, and its row must have the same law. `emit` is an
  `i32` output. Every row can be an initial state. Several rows may
  emit the same value or merge into the same successor.
- Each `skip::Reading { tick, lo, hi }` is an inclusive interval.
  Omit missing readings. Repeated measurements count separately.
  The penalty is one per observation outside the interval.
- Set `budget` to the maximum allowed count of misses. Provide three
  separate `usize` buffers each as long as the graph. Any initial
  contents are fine. Only `scores` outlives the calculation as a
  meaningful result. On success it gives the exact loss for each
  starting row, so `scores[j] <= budget` enumerates the full set of
  compatible starts and `c[j].law` identifies the corresponding law.
- Set `fast = false` for tiny ticks or to use the simple reference
  walk. Set `fast = true` for sparse or late observations. The binary
  schedule uses direct walks at ticks up to four and doubles the map
  for larger ticks. Either choice has the same specified result.
  The crossover depends on the state count and the target hardware.

| Status | `learn` | `forecast` |
| ---: | --- | --- |
| 0 | Invalid inputs | Invalid inputs |
| 1 | Minimum loss exceeds budget | No compatible fit |
| 2 | Unique minimizer in budget | All fits in budget predict the same value |
| 3 | Two distinct minimizers in budget | Two fits in budget disagree |

For status 0 discard the outputs. Causes include an empty graph, invalid
target, transition across laws, inverted interval or incorrect buffer
length. An empty observation list is valid and gives every start zero
loss. For a valid fit, `first` indexes a minimizer and `misses` gives
its loss. Read `other` only in status 3. For a forecast, use `value` as
a prediction only in status 2. The returned witnesses in status 3 show
why prediction was withheld. A unique best fit can coexist with another
in-budget fit predicting a different value. Conversely multiple starts
can merge into one future. The [`merged` and `repeated` examples](src/skip.mkt)
exercise both cases.

## Proof and cost

[The specification](src/skip.spec.mkt) defines `run` by a single
transition at a time. [The composition lemma](src/skip.proof.mkt)
proves that following `u` steps and then `t` steps gives the state at
`u+t`. The proof also shows that valid transitions stay within the
same law. To compute all destinations for tick `t` the binary schedule
computes a map for `floor(t/2)`, composes it with itself, and adds one
transition when `t` is odd. The two scratch buffers exchange roles at
each level. The recursion depth is bounded by the bit width of `usize`.
The release driver exercises `usize::MAX` directly under a 512 KiB
process stack limit. Checked interpretation expands the mathematical
one-step recurrence, so portable examples use small ticks.

For N rows and observation ticks tᵢ, the reference does O(N × Σ(1+tᵢ))
work. Binary powering takes O(N × Σ(1+log₂(1+tᵢ))) work. Both also spend
O(N) on validation, initialization and selection. They use O(N) scratch
storage and no heap allocation. Every reading is evaluated from time
zero, so the input need not be sorted. The [checked contracts](src/skip.spec.mkt)
cover validity in both directions, each loss, minimum selection, ties,
exclusion, and agreement or conflicting witnesses over all fits in budget.

## Native measurements

[The benchmark](bench/src/main.mkt) compares full fits on ten states.
The short case uses ticks 2 and 4 with repeats. The other two add the
specified offset to 9, 2, 16, 6 and 12. Both offsets preserve the
periods of the two laws. The interval width varies between calls. The
driver checks the winner, loss and both complete score vectors using
a base-six encoding of ten scores bounded by five. It alternates
execution order. All 144 paired checks agreed over six launches.

| Offset | Direct fits per batch | Binary fits per batch | Direct µs per fit | Binary µs per fit | Binary wins / 48 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 32,768 | 32,768 | 0.183 | 0.198 | 14 |
| 120 | 1,024 | 16,384 | 92.29 | 2.106 | 48 |
| 4,080 | 32 | 8,192 | 2,875 | 2.075 | 48 |

These are medians of per-fit elapsed time on a heavily shared arm64
host. Wall times varied considerably. The small case had a paired
median speedup of 1.0×. The more reproducible figure is the number
of reads to advance the map, counting one per ordinary transition
and two per squaring for each state. The three workloads went from
14 to 14, 645 to 78 and 20,445 to 147 reads per state respectively.
These counts exclude scoring, validation and output writes.

## Reproduce from the repository root

Use the pinned Makoto 0.2 tools on PATH.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
src=examples/learn-iterate/spaced
p="$out/spaced"
b="$p/bench"
mkdir -p "$b"
cp -R "$src/src" "$src/Kamotsu.toml" "$p/"
cp -R "$src/bench/src" "$src/bench/Kamotsu.toml" "$b/"
for pkg in "$p" "$b"
do
    kamotsu --package "$pkg" fmt --check
    kamotsu --package "$pkg" proof-coverage --report "$pkg/goals.json"
    kamotsu --package "$pkg" test --native --sanitize --coverage-report "$pkg/lines.info"
done
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/spacedbench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha"
kamotsu --package "$b" build --locked --release --native-proofs --unreviewed
shasum -a 256 -c "$out/first.sha"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/timer.toml"
kamotsu --package "$src/bench" verify --policy "$out/timer.toml" --unreviewed "$bin.ofuda" "$bin"
for i in 1 2 3 4 5 6
do
    (ulimit -s 512 && "$bin") > "$out/run$i"
done
```

Each row contains offset, pair index, direct and binary fit counts,
direct and binary milliseconds and the two score encodings. The
library replayed 414/414 obligations and the driver 472/472. The 12
library cases and 13 driver cases agreed between the interpreter,
checked native, ASan and TSan runs. Portable line coverage was 161/168
and 41/107. The release run separately checks the largest tick and
runs the timing and reporting loops.

A disposable copy with nine incorrect edits left nine open goals at
the changed checks. The mutations altered the law boundary, step,
squaring, halving, interval endpoint, interval validation, budget
comparison, tie status and forecast support. The locked release
reproduced the executable and Ofuda byte for byte. Independent
verification against the published sources replayed all 472 goals
without proof search or cache. This was a local unreviewed S0 build
with the trusted native backend.
