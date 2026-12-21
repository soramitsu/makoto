# Learning a controller with a writable tape

A finite transition table can implement computations whose state keeps
growing. Each step sees the current control and a byte under the head.
It writes a byte, moves left or right or stays put, changes control and
emits a byte. Later steps can read the effects of earlier writes. The
[mathematical tape](src/tape.spec.mkt) spans all integer addresses.
Cells outside the initial input start at zero.

When the initial tape, head and control are all unknown,
[`recover::learn`](recover/README.md) reconstructs their possible
values from a decodable sequence of emissions and a table. It returns
a family of starts and can answer which cells are determined across
the whole family.

## Example

The [binary counter](src/tape.mkt) learns a six-rule program from
seven shuffled local observations, one repeated. A marker (2) precedes
little-endian bits. The carry controller turns ones into zeros as it
moves right. At the first zero it writes a one, then the return
controller moves left until it reaches the marker and starts another
increment. Each carry can reach a previously unseen cell.

```makoto
let mut work = [2u8, 0, 0, 0, 0];
let mut out = [0u8; 5];
let result_counter = certified(&teacher, &m, 3, 0, 1, &mut work, 14, &mut out);
```

After 14 transitions the counter has advanced from 0 to 4.
The workspace is `[2, 0, 0, 1, 0]`, the head is back at 1 and the
first five emissions are `[10, 22, 11, 10, 20]`. The last emission is 22.
The test checks these values against the independently supplied table.

## Using the model

1. Choose the alphabet size `k` from 1 to 256 and a positive number
   of controls. Allocate one `Rule` and one `usize` witness per
   (control, symbol) pair. A row has index `control * k + symbol`.
2. Call `tape::learn(&log, k, &mut m, &mut witness)`. A `Sample`
   records `state`, `read` and a `Rule` with `next`, `write`, `direction`
   and `emit`. Direction 0 stays, 1 goes left and 2 goes right. A next
   control of `usize::MAX` halts after this action commits. Training
   requires every local pair, including unreachable ones. Conflicting
   duplicates, missing rows and illegal rules fail. Discard both
   mutable buffers on failure.
3. Call `tape::certified(&teacher, &m, k, start, origin, &mut work,
   limit, &mut out)` to check the entire teacher table before running.
   For repeated executions, check `tape::verifies(&teacher, &m, k)`
   once. While both tables and the alphabet stay unchanged, use
   `tape::run(&m, k, start, origin, &mut work, limit, &mut out)`.
   This direct path checks rules and symbols as encountered.

Learning costs O(observations + rows), verification O(rows) and
execution O(committed steps + 1). Execution uses a constant amount
of auxiliary storage. The caller owns both the tape window and
the output buffer. The runner stores the first `min(steps, out.len())`
outputs. Truncating that stream does not stop the program.

| Report code | Meaning |
| ---: | --- |
| 0 | Step limit reached |
| 1 | Halted, including an initially halted control |
| 2 | Next action needs a cell to the left of the workspace |
| 3 | Next action needs a cell to the right of the workspace |
| 4 | Invalid shape, origin or encountered control, symbol or rule |
| 5 | Teacher check failed before execution |

`Report.cursor` gives `control`, `pos`, `last` (zero before the first
emission) and the committed step count for this call. A blocked
action makes no write or emission. Extend the workspace with zeroes,
shift the saved position by the number of prepended cells and resume
with that control and the remaining budget. See `edges()` for a retry.

## Proof boundary

The [contracts](src/tape.spec.mkt) establish that every accepted
row has an observation witness and that every observation agrees with
the learned program. Independent verification checks all four fields
at every row. Its guarantee depends on the teacher table representing
the intended deterministic law. Final answers alone cannot establish
unobserved transitions.

The [proofs](src/tape.proof.mkt) use a mathematical action history.
The `exact` lemma proves equal histories by induction for every
nonnegative integer horizon, initial control, signed head position
and initial finite byte string. The `equivalent` lemma derives equal
control, output, head and contents at any integer cell. The `halted`
lemma proves that further ticks after halt add no actions.

The native loop tracks the committed prefix. On a successful teacher
check, `certified` relates the cursor, every workspace byte and every
stored emission to the teacher at the reported step count. The
`outside` lemma keeps all exterior cells blank for a confined prefix.
For codes 2 and 3 the contract proves that the next mathematical head
would land exactly at −1 or the workspace length. The executable uses
finite slices and a `usize` step budget. The proof does not predict
halting or guarantee enough physical memory to complete a computation.

## Reproduce with Makoto 0.2

From the repository root, use a temporary directory to keep release
evidence, local policy and locks out of the example.

```sh
set -e
out="$(mktemp -d)"
pkg=examples/learn-tape
lib="$out/lib"
b="$lib/bench"
mkdir -p "$b"
cp -R "$pkg/Kamotsu.toml" "$pkg/src" "$lib/"
cp -R "$pkg/bench/Kamotsu.toml" "$pkg/bench/src" "$b/"
export KAMOTSU_EVIDENCE_CACHE=off
kamotsu --package "$lib" fmt --check
kamotsu --package "$b" fmt --check
kamotsu --package "$lib" check
kamotsu --package "$lib" proof-coverage --report "$out/tape.json"
kamotsu --package "$lib" test --native --sanitize --coverage-report "$out/tape.info"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$b/Kotowari.toml"
bin="$b/target/release/tapebench"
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

The local run replayed all 537 library obligations. All 26 examples
agreed across interpreter, native, AddressSanitizer and ThreadSanitizer
runs. Coverage reached 228 of 233 executable lines. The five uncovered
lines are failure returns in example helpers. In a scratch copy,
replacing a left move with a stay, writing zero unconditionally and
ignoring the emission during comparison each caused a distinct
`K0201` proof failure.

## Native measurements

The [benchmark](bench/src/main.mkt) runs variants of the binary
counter with 1, 8 and 32 phases. Each phase has two controls.
Independent routines generate the teacher and reverse-ordered
observations. For each of 32 starting values per model the driver
compares every final cell, every emitted byte and the full cursor
against a linear scan of the observations before timing.

Long queries compare scanning for a matching observation at every
step with direct indexing into the learned table. Short queries
compare checking the teacher again or relearning and checking on
each call with reuse of the verified program. Each timed batch
includes resetting the tape and checksumming all final cells, the
control, position, last emission and two output samples. The driver
checks the requested count and compares weighted checksums adjusted
for the different batch sizes.

Three runs under a 512 KiB shell stack limit completed 240 alternating
pairs, all with matching checksums. Each batch cycles through 32 inputs
with 2,048–2,079 steps for scan and 16–47 steps for check and learn.
Times below are median wall-clock microseconds per query. The paired
ratio is the median of `(baseline_ms / baseline_calls) / (run_ms / run_calls)`
within each pair. It can differ substantially from dividing the medians,
particularly on this busy shared host.

| Baseline | Rows | Baseline µs | Reuse µs | Paired ratio | Reuse wins |
| --- | ---: | ---: | ---: | ---: | ---: |
| Scan | 6 | 13.18 | 50.78 | 0.67× | 11/48 |
| Scan | 48 | 86.91 | 64.94 | 2.01× | 32/48 |
| Scan | 192 | 535.16 | 39.55 | 13.01× | 40/48 |
| Check | 192 | 2.90 | 1.13 | 2.63× | 34/48 |
| Learn and check | 192 | 3.54 | 1.42 | 6.20× | 40/48 |

The scan baseline assumes valid, nonhalting benchmark programs.
For six rows its small search loop typically beat the general runner,
which also checks legality and handles halting. Direct lookup paid
off on the larger tables. Reuse assumes the cost of learning and
verification can be shared across queries.

Independent verification replayed 689 of 689 benchmark obligations
without cache or search. The locked release reproduced both files
byte for byte. This unreviewed local macOS ARM64 run used the trusted
stage S0 backend. SHA-256 file digests follow.

```text
d091d60e3a15348ce5b52b5b7a3da9967fb5e29f3b08c62a5898e0c26f4976e0  tapebench
74a74762bda096d40da9d105a9f28a4327bc0ee047f38ee14ef3f906a2cd5b44  tapebench.ofuda
```
