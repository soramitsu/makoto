# Learning the sensor, feedback rule and timing

The [executable comparison](src/main.mkt) starts with six readings

```text
4   9   4   99   4   9
```

Allow one bad reading. The learner receives no initial state or
state-to-symbol map. What can it predict?

| Evidence | Answer |
| --- | --- |
| Only order, with arbitrary positive gaps | Two states suffice. One is impossible. The minimum-size model emits 4 and 9 and makes one error. |
| Two hidden states, independently varying gaps of three to five ticks | The next physical tick must emit **4**. The next state's numerical ID is ambiguous. |
| Three hidden states, same two possible sensor values and timing windows | Both **4 and 9** are possible next tick. Two reconstructed trajectories demonstrate the disagreement. |
| One-tick calibration without sensor values, one unknown shared interval, fourth reading masked | Three hidden starts fit. Every next **sample** emits **4**. |

## Deriving a sensor alphabet

[`blind::learn`](../blind-order/README.md) constructs a smallest
compatible machine from the raw log. Its two emitted values are passed
directly to [`unsensed::learn`](../blind-jitter/README.md). The latter
searches sensor assignments, deterministic state transitions, starts
and delay sequences. It checks one linked history per explanation.

There is a reason this reduction covers **every** two-state sensor,
even if its range was initially unrestricted. [`forced`](src/main.proof.mkt)
proves that omitting a value costs at least its frequency in mismatches.
The proof uses the same `latent::errors` function that scores hidden
trajectories. Both 4 and 9 occur more often than the entire budget of
one. `alphabet` therefore restricts a two-state map to the two orders
of these values. The executable checks the frequency condition.
The first gap is zero because the initial state is measured immediately.

The 99 consumes the budget. A trajectory that can go from 4 to 9
and back to 4 has to switch on every physical tick with two states.
The two labelings of this switch agree on the emitted value and
disagree on the internal ID. The example checks both the update and
the forecast and reconstructs the sensor and timing for each witness.

With a third state, restricting the search to 4 and 9 is sufficient
to show ambiguity. For example, a three-cycle emitting `4, 9, 9` can
reach the first 9 from 4 in four ticks and return to 4 in five.
Sampling after the first 9 can give another 9 a tick later. A two-cycle
with an unused third state also fits and gives 4. Other alphabets
could admit further explanations. The minimum-size choice matters.

## A different experiment with a shared clock

[`shutter::train`](../blind-clock/README.md) gets a shuffled one-tick
log for the update `0 → 2, 1 → 2, 2 → 1` without sensor measurements.
All readings here are exact except the fourth, given as `[4, 9]`.
With even sampling gaps every reading after the first would be
identical, which conflicts with 9 followed by 4. Odd gaps fit all
three starts with suitable sensor assignments. For start 0 and gap 3,
`recover` and `assign` reconstruct `[4, 4, 9]`. Use the same origin in
both calls. The next sample is 4 at every feasible origin and interval.

## Run the comparison

Use the pinned Makoto 0.2 tools from the repository root. A successful
release run returns zero. It evaluates all the searches with both
schedules, including the larger three-state model. The portable
examples check frequency, size selection and clock reconstruction.
Recursive mathematical contracts make the exhaustive joint search
much cheaper to run in the release entry point.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off KAMOTSU_JOBS=3 ELAN_HOME="$out/no-elan"
src=examples/learn-iterate
for part in jitter hidden-jitter blind-order blind-jitter blind-clock compare-blind
do
    mkdir -p "$out/$part"
    cp -R "$src/$part/src" "$src/$part/Kamotsu.toml" "$out/$part/"
done
p="$out/compare-blind"
kamotsu --package "$p" fmt --check
kamotsu --package "$p" proof-coverage --report "$out/goals.json"
kamotsu --package "$p" test --native --sanitize --coverage-report "$out/lines.info" > "$out/tests.log" 2>&1 || { cat "$out/tests.log"; exit 1; }
cat "$out/tests.log"
if grep -q 'result differs' "$out/tests.log"; then exit 1; fi
kamotsu --package "$p" build --release --native-proofs --unreviewed
bin="$p/target/release/compareblind"
(ulimit -s 512 && "$bin")
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha256"
kamotsu --package "$p" build --release --native-proofs --unreviewed --locked
shasum -a 256 -c "$out/first.sha256"
printf '%s\n' '[capabilities]' 'allow = []' > "$out/policy.toml"
kamotsu --package "$src/compare-blind" verify --policy "$out/policy.toml" --unreviewed "$bin.ofuda" "$bin"
```

All 2,967 native goals replayed, including the three learner packages
and their dependencies. All 86 cases agreed under the interpreter,
checked native, ASan and TSan. Interpreter coverage of this driver was
51/106 lines. The locked build reproduced the executable and Ofuda,
and independent verification accepted all regenerated objects. A
mutation accepting equality at the frequency cutoff left one of
seven `main::frequent` proof obligations open. The specification was
locally unreviewed with a trusted stage S0 backend.

## Native benchmarks

Each package times its own reference and optimized implementations.
All 324 paired runs agreed on the checked outputs. Measurements below
are medians on a busy macOS arm64 host.

| Workload and reproduction commands | Reference | Optimized |
| --- | ---: | ---: |
| [512 fits of a 128-reading log, alternating budgets](../blind-order/README.md#reproduction) | 194 ms | 32 ms |
| [One wide-gap noisy joint trial, including witness replays](../blind-jitter/README.md#reproduce) | 15,250 µs | 1,144.5 µs |
| [Eight shared-clock solves with 64 states](../blind-clock/README.md#verification-and-reproduction) | 1,193 ms | 4 ms |

The order learner reuses occurrence counts. The joint learner avoids
restarting each replay at every possible delay. The shared-clock learner
reuses transition powers and intersects only the sensor intervals it
visits. Rates varied across launches. Exhaustive fitting still scales
exponentially with state count and alphabet size.
