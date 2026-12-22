# Cycle rejection and minimum-witness replay

[The native driver](src/main.mkt) compares `stream::learn` and
`ticket::learn` with both fast modes enabled. A separate comparison
times learning a minimum from scratch against `ticket::verify` given
a hand-built fit. Each successful search must return the expected
size and pass `wander::check`. A rejection must have status 1. A
budget stop or a failed comparison makes the executable exit nonzero.

## Independent checks

`agrees` decodes four exact binary readings and three fixed positive
delays, each from 1 through 4. `oracle` tries all successor tables
in order of increasing size until a fit is found, up to four states.
The table counts are 1, 4, 27 and 256. Any initial state can be
renamed zero. The oracle advances one tick at a time and assigns
each sampled state its first reading. A disagreement on a later
visit rules that table out. Unseen states can emit either label.

Every release run compares all 1,024 such logs at caps 1 through 4
with each learner, for 8,192 checked results. These checks exercise
the boundary where a transient can still explain two different
readings. The oracle covers fixed gaps and exact readings only.

## Cases

Rows start at time zero. Until the last two gaps, delays can range
from 1 to `usize::MAX`. All but the last three readings allow either
0 or 1. A fixed gap divisible by the period returns to the same
state once the orbit has entered the cycle. In these cases the
prefix is long enough for every candidate orbit at the given cap
to have entered its cycle by the start of the suffix.

| ID | Rows | Cap | Last three readings | Last two gaps | Required result |
| --- | ---: | ---: | --- | --- | --- |
| 0 | 18 | 2 | 0, 0, 1 | 2, 2 | Last gap excludes periods 1 and 2 |
| 1 | 10 | 3 | 0, 1, 0 | 2, 3 | First gap excludes 1 and 2, second excludes 3 |
| 2 | 9 | 4 | 0, 1, 0 | 4, 3 | First gap excludes 1, 2 and 4, second excludes 3 |
| 3 | 8 | 3 | 0, 1, 0 | 2, [3, 4] | Search finds a three-cycle using 4 |
| 4 | 18 | 3 | 0, 0, 1 | 2, 2 | Supplied three-cycle is minimal |

`shortcut` also checks the first three patterns with six rows and
zero fuel. For case 4 the witness cycles through states 0, 1, 2
with emissions 0, 1, 0. Fifteen unit gaps lead back to 0, then the
last two visits are 2 and 1. The verifier checks this path and
rules out every smaller fit with zero fuel. It rejects a corrupt
final visit. The release driver also inserts a transient state
before the cycle. It requires this four-state answer to pass
ordinary replay and fail minimum verification with 500,000 units
of fuel. The three-state streaming fit needs only 131,107.

## Native results

Three launches on a shared Apple M2 Ultra under macOS 27.3, each
with a 512 KiB stack limit and 12 alternating pairs per case.
Values are median microseconds per call across 36 paired batches.
Rows count search attempts. Case 4 times verification with a
prebuilt witness on the right, so its zero comes from the supplied
fuel limit. Other timed calls have 500,000 units. Each call includes
initializing workspace and checking its result.

| ID | Stream rows | Ticket rows | Stream µs | Ticket µs | Ticket wins |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0 | 131,089 | 0 | 875 | 0.0248 | 36 |
| 1 | 8,446 | 0 | 54.69 | 0.0229 | 36 |
| 2 | 15,378 | 0 | 119.79 | 0.0229 | 36 |
| 3 | 111 | 111 | 1.312 | 1.495 | 16 |
| 4 | 131,107 | 0 | 875 | 0.0610 | 36 |

The millisecond clock measured batches of at least 3 ms. Short
measurements and shared host load limit precision. For the fallback
the extra scan removed no search work and the median paired
stream-to-ticket ratio was 0.90, with one tie. The rejection cases
were chosen to force a large search under the baseline.

The unreviewed stage S0 build replayed all 1,931 obligations,
including 161 in the driver. Independent verification against the
checkout accepted all 1,931 again with no evidence cache or search.
The locked rebuild reproduced both artifact and certificate hashes.
All 65 tests and examples passed in the interpreter, checked native,
ASan and TSan runs. Interpreter coverage was 125 of 209 executable
driver lines. The full oracle and timing loops run in the release
executable. Their measured agreement is a finite regression check.
The general guarantees are the contracts in the [library](../src/ticket.spec.mkt).

## Reproduction

Use the pinned Makoto 0.2 tools from the repository root. The driver
uses I/O and a monotonic clock.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
src=examples/learn-iterate/wide-search
for d in . window packing unit stream stream/replay stream/replay/bench
do
    mkdir -p "$out/$d"
    cp -R "$src/$d/Kamotsu.toml" "$src/$d/src" "$out/$d/"
done
b="$out/stream/replay/bench"
kamotsu --package "$b" fmt --check
kamotsu --package "$b" test --native --sanitize --coverage-report "$out/lines.info"
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/ticketbench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha256"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
shasum -a 256 -c "$out/first.sha256"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/policy.toml"
kamotsu --package "$src/stream/replay/bench" verify --policy "$out/policy.toml" --unreviewed "$bin.ofuda" "$bin"
for trial in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$out/run$trial"
done
```

Each output line gives workload ID, number of readings, cap, expected
minimum (zero for rejection), two row counts, two batch sizes, pair
index and two elapsed times in milliseconds. Streaming comes first
in each pair of columns regardless of call order.
