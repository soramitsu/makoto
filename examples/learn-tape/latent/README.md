# Recovering a writable tape's initial state from sparse emissions

A run can leave a partial, noisy log of output bytes while the starting
control, head position and tape contents are lost. This native Makoto
library searches a caller-supplied bank of possible starts. Each start
also selects a complete transition table, so the bank can mix known
programs and programs learned by [the parent library](../README.md).

## A worked example

In [`recover`](src/latent.mkt), `tape::learn` first reconstructs four
actions from observations of individual transitions. Each action writes
a symbol, moves the head, updates the control and emits a byte.

| Control | Read | Write | Move | Next | Emit |
| ---: | ---: | ---: | --- | ---: | ---: |
| 0 | 0 | 1 | Right | 1 | 40 |
| 0 | 1 | 0 | Stay | 0 | 41 |
| 1 | 0 | 0 | Left | 0 | 42 |
| 1 | 1 | 0 | Left | 0 | 43 |

For another run we have the readings `(6,41), (2,43), (1,40), (4,40),
(2,43), (3,99)`. The first field is the action number. Tick 5 is
missing, tick 2 was measured twice and one reading is wrong.

The six alternatives include a different action table, three possible
positions, two initial tapes and two starting controls. Index 3 wins
with one error. It selects the learned table, control 0 and position 1
in `[0, 0, 1, 1]`. The first six emissions are `[40, 43, 41, 40, 42, 41]`.
At tick 3 the head reads a bit written at tick 1. The example uses
`tape::certified` with a separate reference table and the selected start
to check the corrected tick 3, missing tick 5 and future tick 8.

## Calling the learner

```makoto
let mut work = [0u8; 4];
let mut out = [0u8; 8];
let fit = latent::learn(&pool, 2, &seeds, &bank, &log, 3, 2,
                        &mut work, &mut out);
```

- `pool` contains dense `tape::Rule` tables sharing the alphabet size
  (2 in this fragment). Each `latent::Seed` names a window starting at
  rule index `table` with length `rows`. Control numbers are local to
  that window. Every selected table is checked for shape and legal
  actions. The alphabet has 1–256 symbols. `usize::MAX` means halted.
- `seeds` holds possible initial tape bytes. A candidate's `offset`
  selects a window of `work.len()` bytes. Its `pos` is zero-based
  within that window. Its `control` selects the first control. Windows
  may overlap and multiple candidates may use the same window.
- Each `latent::Reading { tick, value }` supplies one measured byte at
  a one-based tick. Unordered, repeated and conflicting readings count
  independently. Omitted ticks impose no constraint. An emission that
  cannot exist after a halt costs one error for each such reading.
- The next two arguments are the maximum acceptable errors and the
  number of consecutive readings per replay. Use zero errors for exact
  matching or `usize::MAX` to allow any score. Batch size must be positive.
- The caller supplies scratch buffers. `out` needs room through the
  largest tick. Both buffers may be overwritten even on failure. To run
  a recovered candidate, restore its original tape window and select its
  rule window from the pool. The scratch contents belong to the last
  attempted replay and may describe a losing candidate.

| `fit.status` | Meaning |
| ---: | --- |
| 0 | Invalid input or inconclusive execution. Discard the result. |
| 1 | Every candidate exceeds the error budget. |
| 2 | Exactly one minimum within budget. `first` indexes it in the bank. |
| 3 | Several candidates share the minimum. `first` and `other` witness a tie. |

For 2 and 3, `errors` is the exact minimum. Duplicate bank entries are
distinct alternatives. An empty bank is invalid. Without any observations
all valid candidates score zero. A single winner is only unique within
the supplied alternatives. A true initial tape outside this bank can
still yield a convincing wrong fit.

## Guarantees and limits

The [contract](src/latent.spec.mkt) defines each output using the
parent's mathematical action history on an integer-addressed tape
with a zero exterior. For every conclusive call it proves the decision
against the loss of **every** bank entry. The [lemmas](src/latent.proof.mkt)
connect runtime program and tape slices to the mathematical inputs.
They show that a completed prefix contains every reported action, and
that a halted history never grows. The last stored byte after halt
cannot be mistaken for a new emission.

`latent::separated` proves a noise tolerance bound. If a true candidate
has at most f errors and a rival predicts different symbols on more
than 2f logged observations, that rival must have more than f errors.
If this holds for every rival, any conclusive call with budget at least f
recovers the true entry. The bound is sufficient. It makes no assumption
about independent noise. Repeating the same bad measurement gives it
more weight. A tie or small separation can prevent reliable recovery.

A physical run has a finite workspace. If scoring needs an action
beyond a workspace boundary the whole search returns status 0.
The learner can still eliminate a rival from the committed prefix
when that prefix already exceeds the cutoff. The `early` example
tests both outcomes for the same blocked run. Invalid tables, symbols,
indices and tick zero also produce status 0.

## Choosing a batch size

Within each group the learner restores the original tape once, runs
through the largest requested tick and shares the outputs. After each
reading it checks whether errors strictly exceed the current best score
or the initial budget. This cutoff preserves ties. The proof uses the
fact that prefix loss never decreases.

Use batch size 1 as a baseline that replays from the initial state for
each reading. One large batch helps when many alternatives stay plausible.
Small groups can eliminate losing candidates before a long suffix.
Order informative, inexpensive readings first when possible. For one
candidate, work includes validation of the table and tape, a scan of the
readings in visited groups, a tape copy per group and at most the sum
of the visited groups' maximum ticks in transitions. No heap allocation
is needed by the learner.

## Native benchmark

The [driver](bench/src/main.mkt) searches 16 possible head positions
on a 17-byte tape. A modified version of the machine above flips the
right bit on each visit. From two zero bits its outputs follow the
six-action cycle `40, 42, 41, 40, 43, 41`. An independent schedule
samples every seventh tick from 1 through 218, replacing the sixteenth
measurement with an impossible value. All runs allow one error.

On a blank tape every position fits equally well. On a tape with two
adjacent zeroes at indices 10 and 11 surrounded by ones, only position
10 meets the budget. The control uses a single reading from a blank
tape. Each timed call rotates the bank and checks every decision field
against the expected answer. The harness compares checksums adjusted
for different call counts. All strategies use the same error cutoff.

Each row aggregates 48 alternating-order pairs over three macOS arm64
runs with a 512 KiB shell stack. All 192 checksum comparisons matched.
Times are median wall microseconds per fit. Each speedup is the median
of the paired ratios of the respective per-call times. These measurements
include table validation and copying the tape. Timings vary on this
shared machine.

| Case | Baseline batch | Grouped batch | Baseline µs | Grouped µs | Speedup | Grouped wins |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Single reading | 1 | 32 | 0.31 | 0.31 | 1.00× | 14 |
| Tied positions | 1 | 32 | 539.06 | 36.62 | 15.01× | 48 |
| Unique position | 1 | 4 | 39.79 | 13.43 | 2.56× | 46 |
| Unique position | 32 | 4 | 37.35 | 15.26 | 2.59× | 42 |

The single-reading control tied 26 times. Grouping offers no reduction
in work there. When all 32 readings matter, a candidate requires 3,504
transitions with separate replays and 218 with one shared replay. With
a unique position, smaller batches benefit from early elimination.

## Reproduction

From the repository root, put Makoto 0.2 tools on the path. Generate
locks, binaries and evidence in a temporary copy.

```sh
set -e
export KAMOTSU_EVIDENCE_CACHE=off
out="$(mktemp -d)"
base=examples/learn-tape
p="$out/latent"
b="$p/bench"
mkdir -p "$b"
cp -R "$base/Kamotsu.toml" "$base/src" "$out/"
cp -R "$base/latent/Kamotsu.toml" "$base/latent/src" "$p/"
cp -R "$base/latent/bench/Kamotsu.toml" "$base/latent/bench/src" "$b/"
cp "$base/latent/bench/Kotowari.toml" "$b/"
kamotsu --package "$p" fmt --check
kamotsu --package "$b" fmt --check
kamotsu --package "$p" check
kamotsu --package "$p" proof-coverage --report "$out/coverage.json"
kamotsu --package "$p" test --native --sanitize --coverage-report "$out/local.info"
kamotsu --package "$b" test --native --sanitize --coverage-report "$out/bench.info"
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/latentbench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha256"
kamotsu --package "$b" verify --policy "$b/Kotowari.toml" --unreviewed "$bin.ofuda" "$bin"
kamotsu --package "$b" build --release --native-proofs --locked --unreviewed
shasum -a 256 -c "$out/first.sha256"
for trial in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$out/timings.$trial"
done
wc -l "$out"/timings.*
```

The local library check replayed all 961 proof obligations. The 48
library examples include 26 from the parent and 22 new cases. The
benchmark adds seven clock-free cases. All 48 and 55 examples respectively
agreed across the interpreter, checked native, AddressSanitizer and
ThreadSanitizer runs. Library tests exercised 193 of 196 executable
lines. The uncovered returns are defensive checks in the worked example.
The clock-free driver cases exercise 54 of 123 lines. They check the
generated 218-tick schedule, then map each reading to the equivalent
phase in the six-step cycle to keep interpreter replay practical. The
native measurements execute the original ticks.

A disposable copy with six injected faults failed proof replay with
`K0201` at all six sites. The mutations erased the initial tape, ignored
a mismatch, pruned equal scores, reused the last byte after halt,
reported a tie as unique or weakened the strict separation bound.

Independent verification regenerated and replayed all 1,073 release
obligations without search or cache. The locked build reproduced the
binary and Ofuda byte for byte. This is local, unreviewed stage S0
evidence with the trusted native backend. SHA-256 file digests follow.

```text
41401f5e53a163af8a79710899ef3dd9c3780391bc4d55845ba216b74ff57f13  latentbench
9bc464459e52c77694fdf3766c41375df6408689af8f24706c39e954b0f9b821  latentbench.ofuda
```
