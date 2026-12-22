# Forecasting when the clock is missing

[The program](src/main.mkt) runs three experiments on the same nonlinear
feedback process. Starting at 1 it goes to 2, then alternates between
0 and 2. Each experiment receives different observations. Neither the
ordered log nor the noisy reports contain any one-step observations.

| Evidence | What the learner can conclude |
| --- | --- |
| Exact states `[1, 0, 0, 2]` in order, gaps unknown | Starting at the final 2, every compatible process visits 0 again. A return to 1 is possible but unforced. |
| Independent two- or three-tick reports, one error allowed, three possible states | The first report took three ticks. Starting at 0, the state at tick five must be 2. Starting at 1, the next state is ambiguous. |
| Observed single-step update for each possible state and a separate observation `0 → 2` after an unknown positive time | The elapsed time can be any odd positive number. Starting at 1, every such delay leads to 2. |

## How the answers follow

1. [Order only](../untimed/README.md) uses a full-state repeat. Once 0
   repeats, determinism forces the observed suffix to lie on a cycle,
   however many states were missed between snapshots. The learner
   constructs one compatible update. Its timing is only one possibility.
2. [Uncertain durations](../jitter/README.md) treats each report as a
   separate experiment. There are two reports each of `0 → 2`, `0 → 0`,
   `2 → 0` and `2 → 2`, plus one each of `1 → 0` and `0 → 1`.
   All ten gaps can independently be two or three ticks. With only one
   error allowed, both 0 and 2 must be able to visit both 0 and 2
   at those two times. In a three-state domain that forces the two-cycle.
   The report `0 → 1` consumes the error budget. A transition from 1
   directly to 0 or directly to 2 can explain the remaining report
   using different durations. `gap::timeline` reconstructs a compatible
   schedule for the forced timing query. The search considers all
   27 total updates without enumerating the 1,024 possible schedules
   for each one.
3. [Shared duration](../clockfit/README.md) learns the three one-step
   transitions, then calibrates the missing clock on another episode.
   Reaching 2 from 0 requires an odd number of steps. The target
   episode starting at 1 also reaches 2 after every odd number of steps.
   This conclusion depends on both episodes using the same elapsed time.

A state ID must identify the full state of an autonomous deterministic
process. The first experiment permits unseen states. The other two use
a closed domain of three states. Interpreting repeated partial sensor
readings as identical full states can invalidate all three conclusions.

The interpreter, checked native, ASan and TSan agreed on all 58
cases including dependencies. The six comparison cases covered
37/50 driver lines. The locked release reproduced the program and
Ofuda bytes. Independent verification replayed all 1,505 obligations
on the published sources under the unreviewed S0 profile with the
trusted native backend.

## Run the comparison

Use the pinned Makoto 0.2 tools from the repository root. Exit codes
1, 2 and 3 indicate a failed order, interval or shared-clock comparison.
Zero means the reference and optimized paths gave the expected answers.
See the linked packages for paired native benchmarks.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan" KAMOTSU_JOBS=3
for part in untimed jitter clockfit compare-time
do
    src="examples/learn-iterate/$part"
    mkdir -p "$out/$part"
    cp -R "$src/src" "$src/Kamotsu.toml" "$out/$part/"
done
p="$out/compare-time"
kamotsu --package "$p" fmt --check
kamotsu --package "$p" test --native --sanitize --coverage-report "$out/lines.info" > "$out/tests.log" 2>&1 || { cat "$out/tests.log"; exit 1; }
cat "$out/tests.log"
if grep -q 'result differs' "$out/tests.log"; then exit 1; fi
kamotsu --package "$p" build --release --native-proofs --unreviewed
bin="$p/target/release/comparetime"
(ulimit -s 512 && "$bin")
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha256"
kamotsu --package "$p" build --release --native-proofs --locked --unreviewed
shasum -a 256 -c "$out/first.sha256"
printf '%s\n' '[capabilities]' 'allow = []' > "$out/nocaps.toml"
kamotsu --package examples/learn-iterate/compare-time verify --policy "$out/nocaps.toml" --unreviewed "$bin.ofuda" "$bin"
```
