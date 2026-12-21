# Learning tape actions from noisy observations

This native Makoto example learns a [partial writable tape](../partial/README.md)
when several observations of the same key disagree. For logs of
emitted bytes with unknown initial control, head position or tape
contents, see [initial-state recovery](../latent/README.md).

A key consists of
the control and byte read. A vote names **one complete action** with a
next control, write, move and emitted byte. This matters when the most
popular choices for each field combine into an action nobody observed.

For each key, accept a legal action only when the group has at least
`min` observations and that action has **strictly more than half** of
them. Otherwise the runner pauses before changing any state for that
step. The alphabet size `k` can be 1 through 256. Every control except
`usize::MAX` can occur as a key. A transition to `usize::MAX` halts
after the action commits. Moves 0, 1 and 2 stay, go left and go right.

## When the model pauses

In [`pause()`](src/votes.mkt) the log contains eight observations of
three keys. The minimum group size is two.

| Control | Read | Votes | Decision |
| ---: | ---: | --- | --- |
| 0 | 0 | 2 for A, 1 for C | A writes 1, moves right, emits 7 and enters control 1 |
| 1 | 0 | 2 for B, 1 for A | B writes 1, moves left, emits 8 and stays in control 1 |
| 1 | 1 | 1 for C, 1 for B | Pause on a tie |

Starting on `[0, 0]`, the first two actions produce `[1, 1]` and
emit `[7, 8]`. The head has returned to position 0 and now reads 1.
An independent teacher knows what to do, but the learner waits for
more evidence. A ninth observation gives C a 2–1 majority. After
refitting and checking the new model, the example resumes from the
saved cursor, writes 0, emits 9 and halts. In an application check
`patch::retains` before resuming on a revised model, since additional
votes could overturn a prior decision.

## API

Use the `tape::Sample`, `tape::Rule` and `tape::Report` types from the
[parent library](../README.md). The [contracts](src/votes.spec.mkt)
describe the following operations.

- **Inspect one key** with `votes::decide(&log, k, min, q, v)`.
  A `Decision` records its candidate action, total ballots for this
  key and the number supporting that exact candidate. Only code 0
  authorizes execution. On abstention the candidate may depend on
  observation order. Its support need not be the largest plurality.
- **Learn** with `votes::learn(&log, k, min, &mut m)`. Allocate room
  for at most one sample per distinct key. The result is the number
  of selected rows. An invalid alphabet or an undersized output
  returns `usize::MAX`. Discard a failed output. Zero selected rows
  form a valid empty model.
- **Compile** with `votes::compile(&log, k, min, &m[0..n], &mut d)`.
  This verifies both directions of the selection and checks the
  lookup index. An empty index uses a linear scan. For indexed
  dispatch provide at least one `usize` per selected key, preferably
  more to reduce collisions. Discard the index on failure.
- **Run repeatedly** with `patch::run(&m[0..n], &d, k, start, origin,
  &mut work, limit, &mut out)` after successful compilation. Keep the
  model, index and alphabet unchanged. Refit and recompile when the
  observations or threshold change.
- **Check a complete teacher** with `votes::certified` as shown below.
  It rechecks the voting results and compares the selected rules to
  an independent dense teacher. No teacher action is substituted for
  a missing or disputed key.

```makoto
let n = votes::learn(&log, 2, 2, &mut m);
if n == usize::MAX || n > m.len() {
    return false;
}
let ok = votes::compile(&log, 2, 2, &m[0..n], &mut d);
if !ok {
    return false;
}
let r = votes::certified(&teacher, &log, 2, 2, &m[0..n], &d,
                         0, 0, &mut work, 20, &mut out);
```

Decision and execution codes are different.

| Code | `decide` | `certified` |
| ---: | --- | --- |
| 0 | Legal strict majority | Step limit reached |
| 1 | Unobserved key | Halted |
| 2 | Below minimum sample count | Left workspace boundary |
| 3 | Tie or plurality without strict majority | Right workspace boundary |
| 4 | Illegal winning action, key or alphabet | Invalid input |
| 5 | | Missing accepted action |
| 6 | | Partial-model or teacher check failed |
| 7 | | Vote audit failed |

On code 5, use `r.cursor.control` and `work[r.cursor.pos]` with
`decide` to distinguish an unseen key from a disputed one. The step
count and all committed emissions exclude the blocked action. Store
as much output as needed. A short output buffer records a prefix and
does not stop computation. Codes 6 and 7 leave both buffers unchanged.

## What the proofs establish

The first pass uses Boyer–Moore cancellation separately for the queried
key. At every prefix, for each observed action, twice its vote count is
bounded by the total plus the balance if it is the current candidate,
or the total minus the balance otherwise. A strict majority must
therefore be the final candidate. A second pass counts its exact
support. This takes linear time in the raw log and constant extra space.

The [checked lemmas](src/votes.proof.mkt) cover several distinct claims.

- `unique` shows two distinct actions cannot both win. `tolerance`
  proves that with at most f wrong ballots, at least 2f + 1 observations
  of the key and the minimum count met, a legal teacher action wins.
- `learn` guarantees each emitted row won. Successful `compile`
  additionally proves that every eligible observation is represented
  and the model can retrieve each selected action. `compiled` proves
  equality of the action histories at **all integer horizons** for
  any two successful compilations of one log with the same alphabet
  and threshold. Their row orders and index strategies may differ.
- `prefix` proves equality to the teacher for every fully supported
  prefix if the teacher wins on every selected key. The statement
  covers arbitrary starting controls, positions and finite input
  tapes. `certified` checks actual agreement and relates the reported
  cursor, every workspace cell and all stored emissions to the
  teacher. It also proves that the next head position at a workspace
  boundary would lie exactly one cell outside.
- `unresolved` and `abstain` show that a missing action has no
  eligible observation and no hypothetical legal action could have
  met the voting rule at that key.

The corruption bound applies **per observed key**. Each ballot counts
once, including repeated or illegal ballots. An illegal majority cannot
execute. A coordinated wrong majority can win, and the independent
teacher check will reject it when it differs from the teacher. There is
no statistical independence assumption or recovery guarantee for missing
keys. Accepting a vote threshold does not prove that the teacher itself
is correct.

For N samples, learning costs O(N²) in the worst case because it
finds distinct keys and votes over the log. Compilation and auditing
also repeat counts and check index coverage. With S index slots a
lookup takes at most S probes, or scans the selected rows directly
when S is zero. Ordinary execution needs no raw log or teacher.
All runtime buffers belong to the caller. The mathematical tape has
a zero exterior and integer addresses. Physical execution uses finite
workspace and a `usize` step budget.

## Reproduce with Makoto 0.2

From the repository root, stage all dependencies, locks and evidence
in a temporary directory.

```sh
set -e
out="$(mktemp -d)"
base=examples/learn-tape
lib="$out/tape/noisy"
b="$lib/bench"
mkdir -p "$b" "$out/tape/partial"
cp -R "$base/Kamotsu.toml" "$base/src" "$out/tape/"
cp -R "$base/partial/Kamotsu.toml" "$base/partial/src" "$out/tape/partial/"
cp -R "$base/noisy/Kamotsu.toml" "$base/noisy/src" "$lib/"
cp -R "$base/noisy/bench/Kamotsu.toml" "$base/noisy/bench/src" "$b/"
export KAMOTSU_EVIDENCE_CACHE=off
kamotsu --package "$lib" fmt --check
kamotsu --package "$b" fmt --check
kamotsu --package "$lib" check
kamotsu --package "$lib" proof-coverage --report "$out/goals.json"
kamotsu --package "$lib" test --native --sanitize --coverage-report "$out/local.info"
kamotsu --package "$b" test --native --sanitize --coverage-report "$out/bench.info"
cp "$base/noisy/bench/Kotowari.toml" "$b/"
bin="$b/target/release/votebench"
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

The local run replayed 1,711 library obligations, including 1,232
from dependencies. All 57 library examples and 64 benchmark-package
examples agreed under the interpreter, native execution, AddressSanitizer
and ThreadSanitizer. These counts overlap. Fifteen new library examples
cover conflicting votes, insufficient observations, malformed ballots,
ties, outliers, forged and stale models, tape boundaries and large
control IDs. Seven clock-free benchmark examples exercise the generator,
a missing-action case and all five dispatch paths.

Local test coverage reached 291 of 292 library lines. The remaining
line is an error return in the pause example. Portable tests exercised
119 of 237 benchmark lines. Release timings exercise the host clock
and batch driver separately. Five faults in a scratch copy each
produced a distinct `K0201` proof failure. They ignored emissions,
ignored control identity, omitted a vote increment, accepted a tie
or accepted a model that omitted a winning key.

## Native benchmark

The [driver](bench/src/main.mkt) alternates between two writable
cells. A 32-state controller conditionally flips the current bit.
Later steps read the effects of the previous writes. Only 64 of
128 possible keys have observations. Each key gets three correct
actions, one wrong emission and one wrong move. Withholding the
last two ballots leaves the two keys at control 31 with no strict
winner. In that case both paths pause before the next write.

The driver checks 32 starting configurations with limits of 96–127
steps. Before timing it compares every output byte, tape cell and
cursor field across online voting, the audited indexed model and
a scan of the selected rows. Timed batches rotate the same inputs,
check the expected status and step count and compare weighted
checksums of every emission, the tape and the full report. Checksums
are normalized by the number of calls.

Each row summarizes 48 alternating pairs from three runs under a
512 KiB shell stack limit. All 240 checksum comparisons matched.
Times are median wall-clock microseconds per query. The paired
ratio is the median of `(baseline_ms / baseline_calls) / (index_ms /
index_calls)`. This can differ from dividing the two medians.

| Baseline | Raw votes | Accepted keys | Baseline µs | Reused index µs | Paired ratio |
| --- | ---: | ---: | ---: | ---: | ---: |
| Vote on every step | 320 | 64 | 30.60 | 1.56 | 19.59× |
| Scan selected rows | 320 | 64 | 4.88 | 1.65 | 2.93× |
| Learn and compile again | 320 | 64 | 48.83 | 1.65 | 29.33× |
| Audit again | 320 | 64 | 22.46 | 1.65 | 13.95× |
| Vote until disputed key | 318 | 62 | 7.69 | 0.38 | 20.15× |

Indexed reuse won all 48 pairs per workload on this machine. The
online baseline assumes the nonhalting benchmark workload. The
indexed side excludes setup and verification. They can be shared
only while their inputs stay unchanged. The benefits depend on
sample count, query mix and index collisions.

Independent verification replayed all 1,889 release obligations with
no search or cache. The locked rebuild reproduced both files byte
for byte. This local macOS ARM64 run used the unreviewed stage S0
trusted backend. SHA-256 file digests follow.

```text
5149df049f3f28bf189c7ec5a56d7748c2ac2206a433d3fac2c12c645991feac  votebench
9bb2ce91d275dba9fc158fc96d46fa368b01b7b4ad298e80fd4d51140b0b181d  votebench.ofuda
```
