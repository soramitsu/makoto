# Long gaps in hidden feedback

The [native driver](src/main.mkt) checks [capped](../README.md),
[probe](../../README.md) and
[ticket](../../../../../stream/replay/README.md) against an
independent finite-state oracle. Each fit must also pass
`wander::check` against the original readings and delay ranges.
Ticket has a limit of one million row attempts. If it exhausts that
budget the run fails. The driver also fails on an invalid answer,
an incorrect minimum, a false exclusion or losing a decision probe
had already made.

## Oracle

The oracle tries state counts one through three in order. For each
count it tries every total successor table and every point sensor
table over the relevant alphabet. Any start can be named state zero.
For every reading, the oracle propagates the set of possible states
by taking one successor at a time and comparing its sensor to the
reading. It uses no orbit index, learned transitions, pruning bounds
or delay routine from the learner.

A total function on up to three states reaches a cycle by tick two.
Any cycle length divides six. If the first delay exceeds ten ticks,
the oracle replaces it with `2 + (first − 2) mod 6`. It preserves
the window's width up to nine ticks, long enough to cover the
possible transient and a full period. This leaves every attainable
state intact, including for `usize::MAX` delays. The `parity`
examples check a three-state minimum at the exact maximum delay
and a two-state minimum when the preceding tick is also available.

* **Mixed windows.** All 3⁵ five-reading sequences over 0, 1 and
  [0,1] crossed with all 5⁴ gap sequences from [1,1], [2,9],
  [1,M], [M−7,M] and [M−1,M], where M is `usize::MAX`. The
  151,875 logs use caps one, two and three. The binary sensor
  alphabet suffices because every observed interval lies in [0,1].
* **Markers.** The unit-spaced prefix 2, [0,1], [0,1], 2 forces
  a three-cycle at cap three. A subsequent zero has gap [s,M].
  Fully masked rows and the first suffix bit have gap [1,M].
  The final bit is one tick later. Test lengths 8 through 14,
  starts s in 1 through 6 and M−21 through M−16, and all four
  binary suffixes. The three sensor values 0, 1 and 2 suffice
  here, since any state seen only in a mask may emit zero.

The two output lines count previously decisive cases, newly proved
minima, new exclusions and still unresolved cases.

| Domain | Already decided | New fits | New exclusions | Open |
| --- | ---: | ---: | ---: | ---: |
| Mixed | 455,625 | 0 | 0 | 0 |
| Markers | 272 | 16 | 48 | 0 |

All 455,961 answers from capped matched the independent oracle and
ticket. Probe had 64 open marker cases. These are finite regression
cases. They do not establish that [the new solver](../src/capped.spec.mkt)
always reaches a decision.

## Native measurements

All workloads use the 14-row marker family and a cap of three.
The first row of the table matches `decide(false, false)` in the
[probe examples](../../src/probe.mkt). The suffix 11 is impossible
because the cycle must also emit zero and the marker. The suffix 01
requires a zero on the first bit position. This is a late fit with
s = 2 and an early fit with s = 1.

| ID | Outcome | s | Suffix | Ticket µs | Probe µs | Capped µs | Ticket / capped |
| --- | --- | ---: | --- | ---: | ---: | ---: | ---: |
| 0 | Exclusion | 1 | 11 | 4,937.5 | 73.49 open | 52.25 | 102× |
| 1 | Late fit | 2 | 01 | 2,960.94 | 70.80 open | 40.65 | 66.85× |
| 2 | Early fit | 1 | 01 | 6.88 | 5.19 | 6.44 | 1.10× |

Capped beat ticket on all 36 rejection trials and all 36 late
fits. Ticket used 24,069 and 14,231 attempts respectively.
Probe spent its final 448 attempts and returned undecided on both.
The probe times in those rows measure a different outcome.

Every solver used 15 attempts on the early fit. Capped beat ticket
in 20 of 36 trials and probe in 16 of 36. This control showed no
clear speed benefit. The median paired ratio of probe to capped
on the early fit was 0.80×.

Each elapsed time includes validation of the result and its work
counter. The timing rows print workload ID, trial, three counters,
three batch sizes and three elapsed millisecond values. Within
each triple the order is capped, probe, ticket. Counters describe
the returning stage. They can have different units. The table gives
median microseconds per solve and the median of within-trial ratios.
The shortest batch took 12 ms. The driver times batches in all six
possible orders, twice per launch.
Three launches with a 512 KiB process stack gave 36 triples for
each workload on an Apple M2 Ultra. Host contention was high, so
absolute timings vary.

## Qualification

The unreviewed stage S0 release replayed 3,683 native obligations,
including 238 in the driver. Independent verification against the
published package regenerated the same binary and replayed all
evidence on `makoto-linear/4`. A locked rebuild reproduced the
executable and Ofuda hashes. The native backend remains trusted.
All 124 examples and tests agreed in interpreter, checked
native, ASan and TSan runs. The interpreter covered 164/270 driver
lines. The release executable checks the full oracle and timing
loops separately.

## Reproduce

With the pinned Makoto 0.2 tools on `PATH`, run from the repository
root.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan" KAMOTSU_JOBS=3
src=examples/learn-iterate/wide-search
for d in . packing window unit free stream stream/replay layer layer/split layer/split/probe layer/split/probe/capped layer/split/probe/capped/bench
do
    mkdir -p "$out/$d"
    cp -R "$src/$d/src" "$src/$d/Kamotsu.toml" "$out/$d/"
done
b="$out/layer/split/probe/capped/bench"
kamotsu --package "$b" fmt --check
kamotsu --package "$b" test --native --sanitize --coverage-report "$out/lines.info" > "$out/test.log" 2>&1 || { cat "$out/test.log"; exit 1; }
cat "$out/test.log"
if grep -q 'result differs' "$out/test.log"; then exit 1; fi
kamotsu --package "$b" build --release --unreviewed --native-proofs
bin="$b/target/release/cappedbench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha"
kamotsu --package "$b" build --release --unreviewed --native-proofs --locked
shasum -a 256 -c "$out/first.sha"
printf '%s\n' '[capabilities]' 'allow = ["io","time"]' > "$out/policy.toml"
kamotsu --package "$src/layer/split/probe/capped/bench" verify --unreviewed --policy "$out/policy.toml" "$bin.ofuda" "$bin"
for i in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$out/time$i"
    grep -Fx 'mixed 455625 0 0 0' "$out/time$i"
    grep -Fx 'marker 272 16 48 0' "$out/time$i"
    cat "$out/time$i"
done
```
