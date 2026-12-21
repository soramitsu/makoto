# Learning a writable tape from incomplete observations

The [parent model](../README.md) learns a complete transition table.
This package accepts a subset of the local rules. It can run on a new
tape for as long as the evidence supports each action. At the first
unknown pair it pauses **before** writing, moving or emitting. The saved
control and the byte under the head identify the missing observation.

## Two possible teachers

In [`fork()`](src/patch.mkt) both teachers know the following actions.
The log contains these two distinct observations and one duplicate.

| Control | Read | Next | Write | Move | Emit |
| ---: | ---: | ---: | ---: | --- | ---: |
| 0 | 0 | 1 | 1 | right | 7 |
| 1 | 0 | 1 | 1 | left | 8 |

Starting at position 0 on `[0, 0]`, the first two actions produce
`[1, 1]` and emit `[7, 8]`. Control 1 now reads 1 at position 0. One
teacher would write 0, emit 9 and halt. The other would write 1,
emit 10 and continue. Both checks report the same two-step prefix
and code 5. The example adds the first teacher's response, validates
the new index, rejects the incompatible teacher and resumes on the
saved tape. It skips the first two actions.

## Running a partial model

Use the `Sample`, `Rule` and `Report` types from `tape`. The alphabet
size `k` ranges from 1 to 256. A sample records the control, byte
read, next control, byte written, move and emitted byte. Direction
0 stays, 1 goes left and 2 goes right. A transition to `usize::MAX`
commits its effects and halts. Every smaller control ID is available
without reserving storage for all lower IDs.

```makoto
let a = tape::Rule { next: 1, write: 1, direction: 2, emit: 7 };
let b = tape::Rule { next: 1, write: 1, direction: 1, emit: 8 };
let x = tape::Sample { state: 0, read: 0, rule: a };
let y = tape::Sample { state: 1, read: 0, rule: b };
let log = [y, x, y];
let mut d = [0usize; 4];
let ok = patch::learn(&log, 2, &mut d);
if !ok {
    return false;
}
let mut work = [0u8; 2];
let mut out = [99u8; 4];
let r = patch::run(&log, &d, 2, 0, 0, &mut work, 12, &mut out);
r.code == 5 && r.cursor.steps == 2 && out[0] == 7 && out[1] == 8
```

- **Fit** with `patch::learn(&log, k, &mut d)`. Keep the log, index
  and alphabet together and unchanged. All actions must be legal and
  repeated keys must agree on every field. Even an empty log is valid.
  Discard the index on failure.
- **Look up** a local action with `patch::locate(&log, &d, q, v)`.
  The result is a matching sample index or `log.len()` for a miss.
- **Run** with the control, position, workspace, step limit and output
  buffer as above. The cursor records the committed step count, control,
  head position and last emission (zero before the first). The buffer
  receives the first `min(steps, out.len())` emissions. Its remaining
  bytes stay unchanged. Use a fresh cursor count and the remaining
  output slice when resuming.
- **Audit** with `patch::certified(&teacher, &log, &d, k, start, origin,
  &mut work, limit, &mut out)` to recheck the log, index and a complete
  teacher in row order `control * k + symbol`. A teacher disagreement
  on any observation fails before execution. An unobserved rule is
  never filled from the teacher during this check.
- **Extend** by fitting the new log and calling
  `patch::retains(&log, &more, &new_index)`. This checks every old key
  and action against the new index. It permits reordering and removal
  of duplicate evidence. Keep the same alphabet and the saved
  workspace. After an unknown action, use `r.cursor.control` and
  `work[r.cursor.pos]` to obtain a labeled example, then resume from
  the saved control and position.

| Code | Meaning |
| ---: | --- |
| 0 | Reached the requested step count |
| 1 | Halted, including an initially halted control |
| 2, 3 | The next move would leave the workspace to the left or right |
| 4 | Invalid alphabet, initial position or encountered symbol or action |
| 5 | No indexed action for the current control and symbol |
| 6 | Audit rejected the index, log or teacher before execution |

These codes belong to `patch`. The parent `tape::certified` uses code
5 for certificate rejection. If the workspace is exhausted, extend it
with zeroes and increase the saved position by the number of cells
prepended before retrying the action.

## Guarantees and limits

The [contracts](src/patch.spec.mkt) and [proofs](src/patch.proof.mkt)
use the parent's two-sided, integer-addressed tape with a zero exterior.
Each action contributes its next control, direction, write and emission
to a mathematical history. An unsupported tick adds no action.

- `deterministic` proves duplicate keys agree after successful fitting.
  `absent` proves a missing key really has no observation in the fitted
  log. The fast path trusts the caller to preserve the fit. A stale
  index can miss existing observations. Audit again if inputs changed.
- `exact` proves that every fully supported prefix equals the history
  of **any** teacher agreeing with the observations. The statement
  quantifies over integer horizons, initial controls and positions,
  and arbitrary finite initial tapes. `certified` connects the actual
  reported step count, cursor, every workspace cell and every stored
  emission to the supplied teacher. For an exhausted workspace, it
  proves the next mathematical head is exactly −1 or the tape length.
- `extension` preserves every committed action when more evidence
  covers all old observations. Mutual retention gives `reindex`,
  equality of histories at every horizon, even after missing evidence.
  `indexed` specializes this to any two successful fits of one log,
  including an index and a linear scan.

The native runner is iterative with caller-owned buffers and a
`usize` step limit. Sparse execution needs no dense teacher. Supplying
one for an audit requires a representable table. The guarantee concerns
labeled local transitions under a deterministic law. The observations
alone do not determine the action for a missing key or establish that a
program eventually halts.

## Storage and cost

An empty index chooses linear scan. For a nonempty index allocate at
least one `usize` per distinct key. Extra space reduces clustering.
An open-addressed table stores sample indices and checks the full
control and symbol after every collision. Probing wraps around and
visits at most the number of slots, even on a full table. Training
rechecks every observation against the completed table.

With N observations and S slots in a nonempty index, a lookup takes between
one and S probes, and fitting takes O(S + N·S) in the worst case.
Without the index, lookup is O(N) and fitting is O(N²). Both paths
use constant additional execution space beyond the supplied buffers.

## Reproduce with Makoto 0.2

From the repository root, stage both packages in a temporary directory.

```sh
set -e
out="$(mktemp -d)"
base=examples/learn-tape
lib="$out/tape/partial"
b="$lib/bench"
mkdir -p "$b"
cp -R "$base/Kamotsu.toml" "$base/src" "$out/tape/"
cp -R "$base/partial/Kamotsu.toml" "$base/partial/src" "$lib/"
cp -R "$base/partial/bench/Kamotsu.toml" "$base/partial/bench/src" "$b/"
export KAMOTSU_EVIDENCE_CACHE=off
kamotsu --package "$lib" fmt --check
kamotsu --package "$b" fmt --check
kamotsu --package "$lib" check
kamotsu --package "$lib" proof-coverage --report "$out/tape.json"
kamotsu --package "$lib" test --native --sanitize --coverage-report "$out/tape.info"
cp "$base/partial/bench/Kotowari.toml" "$b/"
kamotsu --package "$b" test --native --sanitize --coverage-report "$out/driver.info"
bin="$b/target/release/patchbench"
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

The local run checked 1,232 obligations including 537 from the parent.
All 42 examples agreed in the interpreter, native, AddressSanitizer and
ThreadSanitizer runs, including 16 new cases. Local coverage was 299 of
303 executable lines. The four uncovered lines are failure returns
in the two-teacher example. Other tests exercise a full index with
wraparound, contradictory duplicates, stale entries, both tape edges,
truncated streams and a control of `usize::MAX - 1`.

The driver adds two short tests of the independent counter teacher.
With the rewind rule withheld, both execution paths stop with the
same three committed actions and an unchanged output suffix. The
complete run commits all four. All 44 tests agreed across the four
runs, covering 70 of 225 driver lines before the timed release run.

A scratch copy produced five distinct `K0201` proof failures when the
code ignored the symbol in a lookup, ignored the emission in a rule
comparison, reported a gap as normal completion, accepted an altered
teacher action or retained a key without checking its action.

## Native measurements

The [driver](bench/src/main.mkt) independently constructs a complete
teacher and partial observations for a binary counter. Every phase
has a carry control and a return control. Each control can read 16
symbols, but only five of the 32 combinations in a phase appear in
the observations. The largest workload has 160 observations for
1,024 possible rows. Removing the final rewind rule leaves 159 rows
and forces the runner to pause at control 63, position 0.

Both paths use `patch::run` on identical logs. Scan passes a zero-length
index. Indexed dispatch uses 7, 61 or 251 open-addressed slots. Before
timing, the benchmark fits both models, checks retention both ways
and compares the complete cursor, workspace and output buffer against
the audited path for 32 starting values per workload. The timed batches
rotate those 32 inputs and check status and a weighted checksum of the
cursor, all final cells and two emissions. Checksums are scaled by call
count before comparison.

The long queries request 2,048–2,079 actions. The 159-row case stops
early for missing evidence. Short queries request 16–47 actions and
measure the benefit of reusing an unchanged index after fitting,
auditing or checking retention of the previous 159 observations.
The indexed side excludes those one-time costs. Repeat the checks if
the evidence changes.

Three release runs with a 512 KiB shell stack limit completed 336
alternating pairs. All checksum comparisons agreed. Times are median
microseconds per query from `os_steady_ms()` batch measurements.
The ratio is the median of the paired per-query costs
`(baseline_ms / baseline_calls) / (run_ms / run_calls)`. Scheduling
noise on the shared host made this differ from the ratio of medians.

| Baseline | Samples | Baseline µs | Reused index µs | Paired ratio | Index wins |
| --- | ---: | ---: | ---: | ---: | ---: |
| Scan | 5 | 17.09 | 28.81 | 0.51× | 9/48 |
| Scan | 40 | 72.27 | 49.32 | 2.00× | 35/48 |
| Scan | 160 | 265.63 | 32.23 | 8.44× | 48/48 |
| Scan until missing rule | 159 | 14.65 | 1.89 | 8.63× | 48/48 |
| Fit again | 160 | 2.32 | 0.75 | 3.63× | 47/48 |
| Audit again | 160 | 3.36 | 0.60 | 5.09× | 48/48 |
| Check retention again | 160 | 1.25 | 0.56 | 2.40× | 45/48 |

For five observations use the zero-slot scan on this workload.
For the two larger logs the index paid off. These choices are explicit
so callers can measure the crossover on their own observations.

Independent verification replayed all 1,400 benchmark obligations with
no cache or search. The locked rebuild reproduced the executable and
Ofuda byte for byte. This unreviewed macOS ARM64 build uses the trusted
stage S0 backend. SHA-256 file digests follow.

```text
e1baa6bafaf315c7dd5e4ed4175c990a930ecfb337e15f79f8fe926d867b4c9c  patchbench
5b9677f9024b71fb4cf35a0c07143e03849acd7e9ddfae0fcb099fa2a7484d91  patchbench.ofuda
```
