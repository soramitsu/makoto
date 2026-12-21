# Consensus across sparse feedback episodes

[`deduce::solve`](src/deduce.mkt) predicts a held-out state from several
episodes of one deterministic update. It takes observations, an outlier
budget, a starting label and a schedule of delays. It needs no candidate
laws, graphs, period, list of initial states or declared alphabet.

A `Shot { source, delay, value }` says the state starting at `source` was
reported as `value` after `delay` applications. The source and elapsed time
are trusted. The reported endpoint may be wrong. Labels are arbitrary
signed 64-bit values compared only for equality. A label denotes the full
state, with the same meaning across episodes. The budget is global, with
one error per incorrect report, including duplicates.

## Worked example

```makoto
use deduce::Shot;
use deduce::Assignment;

fn held_out() -> bool {
    let log = [
        Shot { source: -7, delay: 2, value: 13 },
        Shot { source: 13, delay: 3, value: 100 },
        Shot { source: 100, delay: 4, value: -7 },
        Shot { source: -7, delay: 2, value: 13 },
        Shot { source: i64::MIN, delay: 5, value: -8 },
        Shot { source: i64::MIN, delay: 5, value: 17 },
    ];
    let hops = [2usize, 3, 4, 2, 3];
    let mut path = [0i64; 5];
    let mut law = [Assignment { source: 0, next: 0 }; 14];
    let answer = deduce::solve(&log, 1, -7, &hops, true, &mut path, &mut law);
    answer.known && answer.value == 100 && deduce::replay(&law, -7, 14) == 100
}
```

The last two reports conflict. At least one must be wrong, consuming the
only permitted error. All other reports therefore hold even where there
is just one observation. Starting at −7, the path at elapsed times 2, 5,
9, 11 and 14 is `13, 100, -7, 13, 100`. No direct report covers tick 14.
The state at tick 1 is unresolved. The learner preserves this gap even
though one possible completion fills it with a fresh intermediate label.

## What the proof establishes

A successful solve supplies **both** a realized law with at most the
allowed errors and a proof that every such total deterministic law must
give the same final answer. The [specification](src/deduce.spec.mkt)
models a mathematical law as an arbitrary finite sequence of assignments,
with later writes taking priority and absent labels mapping to themselves.
Every total update on 64-bit labels has such a representation. The
quantified law is independent of the scratch capacity used to construct
one example. There is no size penalty or periodicity assumption.

For each query key `(source, delay)`, the learner visits disjoint pairs
from the end of the log. An odd first item is unpaired. A pair of different
values for an identical **other** key consumes at least one error. Let
`spare` be the remaining budget after subtracting this lower bound.
A positive delay is accepted only when a value has more than `spare`
supporters and at most `spare` dissenters at the requested key. A different
answer would charge all supporters plus the disjoint conflicts, exceeding
the budget. Zero delay preserves the source. In [the proof](src/deduce.proof.mkt),
`cost` and `sound` establish this counting argument, `forecast` composes it
over arbitrary delay schedules, and `consensus` proves cross-law agreement.

The implementation also constructs one completion in caller storage. It
walks each observed interval, keeping links already built, and assigns
fresh negative labels to missing intermediate states. It skips labels
that occur anywhere in the input. On the final step it uses the inferred
endpoint when known, or tries the current report otherwise. The witness
must pass a full replay of **every** shot with the same budget. An otherwise
plausible direct report can conflict with a longer chain. The
`inconsistent` example rejects exactly this case.

## Scope and API

- Use `solve(log, budget, source, hops, fast, path, law)` for a checked
  prediction. Read the answer, completed path and witness only on
  `known == true`. On success `path[i]` is the endpoint of hop `i`.
  Allocate at least one path cell per hop. The law buffer is overwritten.
  It must accommodate the longest observed delay and all constructed
  assignments. The sum of the observed delays is a conservative allocation
  bound when it fits. Sharing paths often uses less.
- `infer` handles one delay and `predict` reports a prefix of the requested
  schedule. These lower-level answers are conditional on existence of a
  compatible update. They never reinterpret a gap as a one-step edge.
  The schedule consists of relative delays and can include zero. No
  machine-width total is computed.
- `witness` and `replay` expose the constructed completion separately.
  A prediction from that completion alone can be arbitrary at unconstrained
  times. Fresh labels represent one possible trajectory. They are never
  counted as observations.
- Abstention is inconclusive. Global compatibility search is incomplete.
  A different pairing, order of constructing links, or schedule may succeed.
  Insufficient storage or fresh labels also causes abstention. The procedure
  cannot infer a hidden state from an ambiguous sensor label or reconcile
  changes of the update rule between episodes.

## Performance

The reference tests each matching report as a candidate against the log.
With `fast = true`, logs of six reports or fewer use this direct scan.
On larger logs Boyer–Moore cancellation and a single recount cap the
worst case at linear time with constant working storage. Every acceptable
value is a strict majority for its key. The cancellation invariant proves
that skipping the other values cannot hide a qualifying report.

The cutoff bounds the direct scan to at most 42 report visits per key
excluding the common budget pass. It favors short logs whose first
matching report is often correct. In case 1 the direct scan makes 105
visits across eleven queries, down from 132 under unconditional
cancellation. A seven-report regression checks both strategies on a
majority with outliers and an unrelated report. The witness builder
also skips reselection for paths already linked. Constructing and
validating long chains can still dominate runtime because each replay
step scans the assignment buffer.

| Case | Reference μs | Optimized μs | Median paired speedup | Faster pairs |
| --- | ---: | ---: | ---: | ---: |
| 1. Six sparse reports | 3.04 | 2.30 | 1.12× | 11/18 |
| 2. One nonlinear endpoint | 3.70 | 1.45 | 2.54× | 18/18 |
| 3. Nonlinear solve and replay | 123.05 | 47.42 | 2.75× | 15/18 |

The table uses three arm64 processes with six alternating batch pairs per
case, each under a 512 KiB stack limit. Microseconds are the median times
per trial including data generation and checks. The speedup column uses
the median of paired per-trial ratios. Shared-host variance was large.
Case 1 exercises the same direct algorithm in both modes, so timing
differences there carry no algorithmic significance. For case
2, cancellation reduces full candidate recounts from eight to one. Case
3 reduces them from 232 to 29 across 26 hops and three newly linked
endpoints. These counts exclude reserve and election passes.

The [native benchmark](bench/src/main.mkt) alternates label sets
and timing order. Case 1 uses the worked example and checks abstentions
and witness replay. Cases 2 and 3 use the nonlinear teacher
`f(x) = (x*x + 1) mod 11` and its relabeling by adding 100. The log repeats
three keys 32 times each, with seven corrupt reports first at each key.
The observations are `0 → 5` after three steps, `5 → 4` after three and
`4 → 4` after two. Case 2 queries the first key. Case 3 checks the full
26-hop path, an independently replayed prediction at tick 54 and a
witness with at most 21 errors. Each row reports case, pair index,
reference and fast batch sizes, reference and fast milliseconds and
the two checked outputs. The process exits nonzero on disagreement.

## Reproduction

With the pinned Makoto 0.2 tools on PATH, run from the repository root.
The explicit interpreter check catches deviations even for `admits`
examples. Build artifacts and locks stay outside the source tree.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan" KAMOTSU_JOBS=3
src=examples/learn-iterate/consensus
p="$out/consensus"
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
bin="$b/target/release/consensusbench"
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

The library replayed 409/409 obligations and the driver 474/474. All
20 library and 22 driver cases agreed across the interpreter, checked
native, ASan and TSan runs. Every admitted result matched its example.
Interpreter coverage was 234/236 library lines and 36/120 driver lines.
The two unvisited library lines handle exhaustion of fresh negative
labels. The optimized executable separately checks the nonlinear cases
and timing loops.

A scratch copy with eight incorrect edits left twelve obligations open.
The edits affected conflict counting, majority support, cancellation,
remaining budget, path updates, lookup, validation and the final success
guard. The locked release reproduced both the binary and Ofuda byte for
byte. Independent source verification replayed all 474 goals without
cache or proof search and reproduced the binary. Verification used the
unreviewed local S0 profile and its trusted native backend.
