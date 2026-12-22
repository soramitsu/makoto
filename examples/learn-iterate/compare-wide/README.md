# One binary stream, three learners

The [native comparison](src/main.mkt) feeds the same two laps of
observations to three learners. Each lap has a single 1 followed by
`n − 1` zeros. At `n = 65`, two symbols suffice to identify 65 sampled
states. The held-out question is whether the next reading must be 1.

| Stage | Input | Checked result for 65 states |
| --- | --- | --- |
| [Order](../wide-order/README.md) | 130 exact samples at an unknown common cadence | 65-state orbit returning to state 0, next value 1 |
| [Clock](../wide-clock/README.md) | Same samples, with the first zero replaced by the interval [0, 1] | Minimum 65 states, period 65, both forecast extremes 1, withheld zero recovered |
| [Jitter](../wide-jitter/README.md) | Inferred graph and sensors, same 130 readings with uncertain gaps through the second marker | Forced next value 1 |
| Jitter with all gaps uncertain | Same graph, sensors and readings | Both 0 and 1 are possible |

The order learner infers the number of states from the observations.
The clock learner uses that number as its search cap. The jitter
learner receives one calibrated edge per state from `wide::advance`
and the sensor assignments from `widegap::realize`. One tick of this
calibration is one step of the **learned sampled machine**. This
convention leaves the physical tick rate unidentified.

## Why loosening the last gaps matters

The second marker and the zeros after it exclude every shorter period.
A shorter cycle would have to revisit that marker before the log ends.
The first zero is hidden only from the clock fit. Its second occurrence
supplies the missing value. The [clock adapter](src/clockjoin.mkt)
checks both forecast extremes, realizes the sensor table and compares
each entry against both laps. Its [contract](src/clockjoin.spec.mkt)
proves that on success the realized table reproduces the entire exact
log, including the withheld sample, and its first entry agrees with the
order learner's forecast.

Both jitter runs allow an unknown start and zero sensor errors. The
first gap is measured from the start. Each gap through the second
marker independently allows one or two positive ticks. The marker
locates the second lap at state 0. With the remaining gaps fixed to
one tick, the last observed state is 64. Its successor emits 1.

If every gap allows one or two ticks, taking single steps remains
possible. Taking two steps throughout the second lap also works.
Because 65 is odd, these 64 double steps avoid the marker and end
in state 63. Its successor emits 0. The driver requires both forecasts
and independently replays each returned witness, checking every source,
elapsed time, destination, emission and final prediction. The witnesses
may use different schedules from the two just described.

## Checks and reproduction

The driver reserves 130 reports and 65 states. These capacities are
local to this example. The release entry point exercises both reference
and fast schedules at sizes 2, 3 and 65. It returns zero only if every
comparison and witness replay succeeds. Exit codes 1 and 2 identify the
small cases. Codes 3 and 4 identify the forced and ambiguous 65-state
cases, respectively. Interpreter and sanitizer examples include both
two-state schedules, invalid driver sizes and a conflicting clock
forecast. Larger cases run in the release executable.

Use the pinned Makoto 0.2 tools from the repository root.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan" KAMOTSU_JOBS=3
src=examples/learn-iterate
for part in wide-order wide-clock wide-jitter compare-wide
do
    mkdir -p "$out/$part"
    cp -R "$src/$part/src" "$src/$part/Kamotsu.toml" "$out/$part/"
done
p="$out/compare-wide"
kamotsu --package "$p" fmt --check
kamotsu --package "$p" test --native --sanitize \
    --coverage-report "$out/lines.info" > "$out/tests.log" 2>&1
cat "$out/tests.log"
if grep -q 'result differs' "$out/tests.log" ||
    grep 'Interpreter .*contract admits' "$out/tests.log" | grep -v 'observed the same outcome'
then
    exit 1
fi
kamotsu --package "$p" build --release --native-proofs --unreviewed
bin="$p/target/release/comparewide"
(ulimit -s 512 && "$bin")
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha"
kamotsu --package "$p" build --locked --release --native-proofs --unreviewed
shasum -a 256 -c "$out/first.sha"
printf '%s\n' '[capabilities]' 'allow = []' > "$out/policy.toml"
kamotsu --package "$src/compare-wide" verify --policy "$out/policy.toml" --unreviewed "$bin.ofuda" "$bin"
```

Including all three learners, every one of the 2,039 proof goals
replayed with zero cache hits. All 50 examples agreed across the
interpreter, checked native builds, ASan and TSan. Every admitted outcome
matched its observed value. Interpreter coverage of the comparison
driver was 94/123 executable lines. All release comparisons passed under
the 512 KiB stack limit.

The locked build reproduced the binary and Ofuda byte for byte.
Independent verification against the live packages accepted all 2,039
evidence objects without search or cache and reproduced the binary.
This is a local, unreviewed stage S0 run with a trusted back end.
The large comparison outcomes are runtime checks. The formal guarantees
come from the individual learner contracts and the clock adapter's
conditional replay property.
