# The next reading can be known while the next state is hidden

[Run this example](src/main.mkt) to compare three kinds of evidence
about one nonlinear feedback process. Its hidden update sends 0 to 2,
1 to 2 and 2 to 1. The sensor reports zero in states 0 and 1 and
one in state 2. Starting at 0, an observer sampling every three ticks
would see `0, 1, 0, 1, 0, 1`. The learners never receive that start
or that sampling interval.

| What the learner gets | What follows |
| --- | --- |
| Only the six symbols, in order | Two states suffice. Three are needed to separate the first and third readings. Both zero and one remain possible one tick later. |
| The three-state sensor map and `0, 1, 0, 9, 0, 1`, one bad reading allowed, independently varying three-to-five-tick gaps | Every explanation emits zero one tick later. The next hidden state can be 0 or 1. |
| A shuffled single-step training row for each state and `0, 1, 0, ?, 0, 1` sampled at one unknown positive interval | Exactly two starts fit. The next sample is zero for every compatible interval, however long. |

## Why the answers differ

**Order only.** [`veiled::learn`](../hidden-order/README.md) constructs
a ring with a state for each distinct symbol. A positive delay can
reach any desired state on that ring. Without a bound on the number
of hidden states, separate occurrences of zero can also have different
internal states. `veiled::witness` constructs two extensions that
reproduce the log and disagree immediately afterwards.

**Unknown update and timing.** [`latent::learn`](../hidden-jitter/README.md)
searches all 27 deterministic updates on this domain. The first gap is
zero, so the initial reading measures the unknown start. The impossible
9 consumes the entire error budget. Each 1 must come from state 2.
Because a zero follows an earlier 1, state 2 cannot map to itself.
The final 1 therefore forces the next emission to be zero. Switching
the successor of 2 between 0 and 1 leaves both explanations possible.
The program calls `latent::trace` for the agreed reading and for both
conflicting state predictions. Each successful replay supplies one
start, a single update, a hidden path and an elapsed time per reading.

**Shared clock.** [`latentgap::train`](../hidden-clock/README.md) learns
both the sensor and the update from labeled steps. The missing reading
is the interval `[0,1]`. An initial zero can come from state 0 or 1.
The first observed one forces an odd sampling interval from either
start. Every subsequent odd interval switches the symbol. Prediction
here refers to the next **sample**. The previous experiment asks about
one **tick** after the final observation.

## Run the comparison

Use pinned Makoto 0.2 tools at the repository root. The program takes
no arguments and exits successfully only when all checks pass with
both schedules.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off KAMOTSU_JOBS=3 ELAN_HOME="$out/no-elan"
src=examples/learn-iterate
for part in jitter hidden-jitter hidden-clock hidden-order compare-hidden
do
    mkdir -p "$out/$part"
    cp -R "$src/$part/src" "$src/$part/Kamotsu.toml" "$out/$part/"
done
p="$out/compare-hidden"
kamotsu --package "$p" fmt --check
kamotsu --package "$p" proof-coverage --report "$out/goals.json"
kamotsu --package "$p" test --native --sanitize --coverage-report "$out/lines.info" > "$out/tests.log" 2>&1 || { cat "$out/tests.log"; exit 1; }
cat "$out/tests.log"
if grep -q 'result differs' "$out/tests.log"; then exit 1; fi
kamotsu --package "$p" build --release --native-proofs --unreviewed
bin="$p/target/release/comparehidden"
(ulimit -s 512 && "$bin")
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha256"
kamotsu --package "$p" build --release --native-proofs --unreviewed --locked
shasum -a 256 -c "$out/first.sha256"
printf '%s\n' '[capabilities]' 'allow = []' > "$out/policy.toml"
kamotsu --package "$src/compare-hidden" verify --policy "$out/policy.toml" --unreviewed "$bin.ofuda" "$bin"
```

The interpreter evaluates recursive contracts as it runs. The portable
`replay` tests check both explicit hidden updates on the clean suffix
`1, 0, 1`. Table codes 8 and 17 decode to `[2,2,0]` and `[2,2,1]`
respectively. Both gaps must be three ticks within the test windows
of two to three. The release entry point also performs the full noisy
search on all six readings with both schedules.

All 2,233 native proof goals replayed. All 72 tests and examples
agreed under the interpreter, checked native, ASan and TSan. Coverage
of the comparison program was 46/85 lines before the separate
release runs. The locked rebuild reproduced the binary and Ofuda.
Independent verification accepted all regenerated proof objects from
the published sources. This is an unreviewed local stage S0 build
with a trusted native backend.

## Native benchmarks

Run the [order](../hidden-order/README.md#reproduction),
[independent-gap](../hidden-jitter/README.md#reproduce) and
[shared-clock](../hidden-clock/README.md#verification-and-reproduction)
benchmarks separately. Each compares the same learner under two
schedules and checks the results before reporting time. The workloads
answer different questions, so use each reference in its own row.

| Work | Reference | Optimized |
| --- | ---: | ---: |
| 256 fits, 512 readings and 511 symbols | 519 ms | 16.5 ms |
| One noisy wide-gap trial with three witness replays | 11,625 µs | 1,871 µs |
| 128 solves, 64 states and nine readings | 1,744.5 ms | 5 ms |

These are median timings on a contended macOS arm64 host. All 306
pairs matched. Short and low-diversity logs sometimes ran faster in
the reference implementation.
