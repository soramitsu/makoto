# Native benchmark for independent reading ambiguities

The [driver](src/main.mkt) compares [blocks](../README.md),
[one uncertain delay](../../split/probe/capped/README.md) and
[one uncertain reading](../../bands/README.md) on exactly the same
observations. Their modes in the raw output are 0, 1 and 2 respectively.

## Construction

For B pairs the state cap is k = 2B + 1. Starting at an `i64::MAX`
marker, observe each of B disjoint intervals twice, ordered from
largest to smallest, then return to the marker. The gaps in this
prefix are all one. The intervals are [2B−2, 2B−1], …, [0, 1].
After the prefix, observe a single label from the first pair, some
fully masked readings and both labels of every pair. The first
pair's two final readings are one tick apart.

* The adjacent case puts the first pair in increasing order. Both
  labels in each of the remaining pairs occur consecutively with
  unknown delays. The baseline solvers can use the fact that adjacent
  disjoint readings require different states.
* The interleaved case reverses the first pair. For all remaining
  pairs, the low readings come first, followed by the high readings.
  Distinct labels from a pair can now occur far apart.

Every uncertain gap offers at least k consecutive delays. A cycle
that gives each pair its two positions in the required order
therefore fits. The marker and 2B singleton readings require at
least k distinct states. The driver requires a minimum witness from
`blocks` and validates every solver's positive result on the original
log. It rejects malformed results, wrong state counts and exclusions.

The 512 cases cross two through five pairs, four through seven masked
rows, the two orders and sixteen lower limits for the first uncertain
gap. The lower limits are 1 through 8 and `usize::MAX` minus 32
through 39. All uncertain windows end at `usize::MAX`.

Each of three native launches gave the same counts.

| Solver | Verified minimum fits | Inconclusive |
| --- | ---: | ---: |
| Blocks | 512 | 0 |
| Capped | 456 | 56 |
| Bands | 384 | 128 |

Exactly 56 inputs were inconclusive for **both** baselines. Blocks
resolved all 56. This suite tests minimum witnesses on constructed
positive cases. It does not measure exclusion rates or establish
a complete solver for general observation logs.

## Timings

Each release launch uses a 512 KiB stack and nine rounds per
workload. The driver rotates solver order between rounds and checks
status, size and witness on every fit. Two pairs use adjacent readings.
Five and 32 pairs use interleaved readings. The two small workloads
have first uncertain delay 1. The 32-pair case starts at `usize::MAX`
minus 128 and runs only blocks. Its 135 rows and 65 states exceed
the baseline parent buffer allocated by this driver.

The table shows median microseconds per call on an Apple M2 Ultra.
The last column gives the seventh and twenty-first ordered times
out of 27 batches across three launches. Each time is the measured
batch duration divided by that batch's repetitions. These wall times
include driver scratch setup and witness checking.

| Pairs | Solver | Outcome | Repetitions | Median µs | Middle range µs |
| ---: | --- | --- | ---: | ---: | ---: |
| 2 | Blocks | Minimum fit | 8,192 | 2.08 | 0.98–19.29 |
| 2 | Capped | Minimum fit | 2,048 | 3.91 | 2.44–7.81 |
| 2 | Bands | Minimum fit | 2,048 | 1.95 | 1.46–2.93 |
| 5 | Blocks | Minimum fit | 8,192 | 29.54 | 13.55–37.60 |
| 5 | Capped | Inconclusive | 64 | 11,031 | 8,563–13,016 |
| 5 | Bands | Inconclusive | 64 | 203 | 125–469 |
| 32 | Blocks | Minimum fit | 1,024 | 230 | 155–295 |

The machine was heavily loaded. The small-case timings varied
enough to obscure the difference between blocks and bands.
In the five-pair case the baselines returned a different status,
so their times measure the cost of an inconclusive attempt.
The 32-pair case demonstrates scaling of the construction alone.

## Qualification

The library replayed all 1,285 native obligations. Its 43 tests and
examples agreed in the interpreter, checked native, ASan and TSan.
Interpreter line coverage was 134/145. Four separate mutations left
open obligations. They removed the original-log check, converted
failed reconstruction into exclusion, substituted the cap for the
proven minimum and dropped the delay overflow guard.

The driver replayed 3,746 obligations including dependencies.
All 114 examples and tests agreed across the same four execution
modes. Interpreter line coverage reached 44/140 driver lines. The
native release exercised the sweep and timing loops. Independent
verification against the checkout regenerated and replayed all
3,746 goals without cache or search and rebuilt the executable
byte for byte. The locked rebuild reproduced both the executable
and its Ofuda. This was an unreviewed local `makoto-linear/4`
release under stage S0 with the trusted backend and runtime listed
in its Ofuda.

## Reproduce

Run from the Makoto checkout with the 0.2 tools on `PATH`. The first
output row lists input count and counts of inconclusive results from
capped, bands and both together. Timing rows list pair count, round,
solver mode, status, repetitions and elapsed milliseconds.

```sh
set -e
src=examples/learn-iterate/wide-search
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off KAMOTSU_JOBS=3 ELAN_HOME="$out/no-elan"
for part in . window unit free packing layer stream stream/replay layer/split layer/split/probe layer/split/probe/capped layer/bands layer/blocks layer/blocks/bench
do
    mkdir -p "$out/$part"
    cp -R "$src/$part/Kamotsu.toml" "$src/$part/src" "$out/$part/"
done
p="$out/layer/blocks"
b="$p/bench"
for pkg in "$p" "$b"
do
    kamotsu --package "$pkg" fmt --check
    kamotsu --package "$pkg" test --native --sanitize --coverage-report "$pkg/lines.info" > "$pkg/test.log" 2>&1 || { cat "$pkg/test.log"; exit 1; }
    cat "$pkg/test.log"
    if grep -q 'result differs' "$pkg/test.log"; then exit 1; fi
done
kamotsu --package "$p" proof-coverage --report "$out/library.json"
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/blockbench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha"
kamotsu --package "$b" build --release --native-proofs --unreviewed --locked
shasum -a 256 -c "$out/first.sha"
printf '%s\n' '[capabilities]' 'allow = ["io","time"]' > "$out/policy.toml"
kamotsu --package "$src/layer/blocks/bench" verify --policy "$out/policy.toml" --unreviewed "$bin.ofuda" "$bin"
for run in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$out/timing$run"
    cat "$out/timing$run"
done
```
