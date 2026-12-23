# Streaming and tape-based hidden-state search

The [driver](src/main.mkt) compares three native Makoto searches.
Both `stream::learn` modes keep only the live path and per-state
sensor intervals. The basic mode starts at one state. The fast mode
also computes lower bounds from disjoint intervals and unit-gap runs.
The comparison uses `refute::learn` with packing enabled, which keeps
a replayable tape for rejected sizes. These solvers answer the same
minimum-size question for independent positive delay windows.

## Independent oracle

The four readings independently range over `[0,0]`, `[1,1]` and
`[0,1]`. The initial delay is zero. Each of the next three windows is
one of `[1,1]`, `[2,2]`, `[1,2]`, `[2,3]` or `[1,3]`. Together there
are `3⁴ × 5³ = 10,125` logs.

For each log the oracle tries sizes one through three in ascending
order. At each size `n` it considers up to `nⁿ` successor tables and
`2ⁿ` binary sensor maps. The initial state can always be renamed zero.
Every observed state must emit a bit for these integer bands, and
unobserved states can use either bit. The oracle maintains the set
of possible states at each observation. It follows the candidate
table one tick at a time, retaining destinations whose delays and
readings are allowed. This independent calculation uses no orbit
reduction, packing, unit-gap bound or delay truncation.

Both streaming modes and the tape solver are tested at every cap
from one to three. Each launch checks **91,125 solver answers**.
When a fit exists the driver requires the oracle minimum and rechecks
the returned witness with `wander::check`. Otherwise it requires a
rejection. Exhausting the budget never counts as a rejection. Hand
checks at unit gaps cover `0000`, `0101`, `0100` and `0001`, whose
minimum sizes are respectively one, two, three and four.

Other controls check zero fuel, malformed timing, a corrupted positive
witness and an undersized tape. Every streaming result is required
to stay within the supplied row budget.

## Measuring space on a branching rejection

The deep log has 18 readings. The first 15 accept either bit. Next
come the exact readings zero, zero and one. The first reading is at
tick zero. Each of the first 15 gaps spans `[1, usize::MAX]`. The
last two gaps require exactly two ticks each.

No two-state deterministic machine can fit this log. The square of
a function on two states is either the identity or a constant. If
it is the identity the three final readings must agree. If it is a
constant at least the last two must agree. One state fails too.

The disjoint-band bound starts the tape search at size two. It tries
both return edges. For each edge the first 15 gaps each retain two
delay choices and the last two gaps have one choice each. Earlier
wildcard readings allow every branch to survive until the final
conflict. Each edge needs `2¹⁶−1` cells for the binary tree and
`2 × 2¹⁵` for its final two levels. Together they need **262,142 cells**.
The driver checks that 1,024 and 262,141 cells report insufficient
space and exactly 262,142 cells give a verified rejection.

Both streaming runs finish this rejection before the driver allocates
the comparison tape. They receive slices of 18 visits, 18 scratch
words and two sensor bands, plus a scalar fuel limit of 500,000.
On this 64-bit target the fields of these slices total
`18×32 + 18×8 + 2×16 = 752` bytes. The tape solver receives the
same slice lengths plus `262,142 × 64 = 16,777,088` bytes of cell
fields. These are logical payload counts. They exclude the common
input, slice descriptors, alignment, unused capacity in the driver's
fixed arrays, allocator overhead, scalar temporaries and call frames.
They do not measure process memory.

The basic streaming search attempted 131,107 rows, the fast search
131,089. For the two-state cycle both retain two choices at each wide
gap. For the other two-state entry the first tick reaches a self-loop,
so keeping a second delay there is redundant. The streamed search
uses [the exact endpoint](../../window/) and tries only one. The
basic mode also explores a one-state orbit, adding 18 attempts.
Streaming limits stored history, while the number of attempted rows
can still grow exponentially.

## Timing workloads

| ID | Readings | Cap | Required result |
| ---: | --- | ---: | --- |
| 0 | 16 disjoint bands, all gaps exactly two | 15 | Rejection. Every band requires a distinct sensor output. |
| 1 | 16 zeros followed by one, all gaps exactly one | 17 | 17 states. An earlier repeat would force the final reading to repeat a zero. |
| 2 | Eight wildcard readings, then zero, zero and one with the same gap pattern as the deep test | 3 | Three states. Two fail by the argument above. A three-cycle realizes the readings. |

Workload 0 isolates interval packing. Workload 1 has only two disjoint
bands, so its stronger bound comes from the unit-gap suffix conflicts.
On workload 2 there is no unit-gap run and packing still leaves a
full two-state rejection before the successful size.

Each timed fit must return the expected result. Positive fits are
replayed against the input. The streaming calls have 500,000 units
of fuel. The tape implementation sees a 4,096-cell slice. The timer
includes each learner's internal checks and a separate call to
`wander::check` for each success. Log preparation, tape allocation,
the exhaustive oracle and the deep control are outside timing.
A failed check or nonpositive batch time exits with a nonzero status.

The stream columns below count row attempts, including the successful
path. The tape column counts cells refuting smaller sizes and excludes
the successful size. A zero for a rejection means the packing bound
alone already exceeds the cap. These counts have different meanings
and should be interpreted within their own column.

| ID | Basic attempts | Fast attempts | Tape rejection cells |
| ---: | ---: | ---: | ---: |
| 0 | 940 | 0 | 0 |
| 1 | 2,329 | 17 | 2,295 |
| 2 | 1,056 | 1,045 | 2,046 |

The table below shows medians of microseconds per fit on a shared
Apple M2 Ultra running macOS 27.3. Each of three launches ran 12
matched trials per workload, cycling twice through all six possible
method orders. Batch sizes differ to clear the millisecond timer
resolution. Speedups are medians of 36 individual paired ratios using
per-fit times.

| ID | Fits per batch (basic / fast / tape) | Basic µs | Fast µs | Tape µs | Basic / fast | Tape / fast |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 1,024 / 32,768 / 32,768 | 6.348 | 0.061 | 0.031 | 96.00× | 0.50× |
| 1 | 512 / 32,768 / 512 | 99.609 | 1.297 | 387.695 | 74.56× | 365.18× |
| 2 | 512 / 1,024 / 512 | 7.813 | 8.301 | 583.008 | 1.14× | 44.84× |

The host was busy and the millisecond clock was coarse for short
batches. On workload 0 some batches took one millisecond. Both fast
streaming and tape avoided the entire search there, and the tape
learner finished more quickly in 25 of 36 trials. On workload 1 the
fast streaming mode won all 36 comparisons with each alternative.
The per-launch median basic-to-fast ratios ranged from 51.42× to
175.75×. On workload 2 fast mode beat basic 20 times, tied twice and
lost 14 times. Their similar search sizes and noisy timings give
little evidence of a consistent advantage there. The attempt counts
and measured tape threshold are easier to reproduce than these wall
time ratios.

## Reproduction

Use the pinned Makoto 0.2 tools from the repository root. Only the
comparison driver needs allocation to hold the large rejection tape.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
src=examples/learn-iterate/wide-search
for d in . window packing unit complete stream stream/bench
do
    mkdir -p "$out/$d"
    cp -R "$src/$d/Kamotsu.toml" "$src/$d/src" "$out/$d/"
done
b="$out/stream/bench"
kamotsu --package "$b" fmt --check
kamotsu --package "$b" test --native --sanitize --coverage-report "$out/lines.info"
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/streambench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha256"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
shasum -a 256 -c "$out/first.sha256"
printf '%s\n' '[capabilities]' 'allow = ["io", "time", "alloc"]' > "$out/policy.toml"
kamotsu --package "$src/stream/bench" verify --policy "$out/policy.toml" --unreviewed "$bin.ofuda" "$bin"
for trial in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$out/run$trial"
done
```

The first output line begins with `deep` and gives basic and fast
streaming attempts followed by tape cells. The 14 numeric fields on
each timing line give workload ID, length, state cap, required size
(zero for rejection), the three work counts, the three batch sizes,
trial index and the three elapsed times in milliseconds. Groups of
three always follow basic, fast, tape order.

All 62 tests and examples agreed between the interpreter, checked
native build, ASan and TSan. No observed example result differed.
Interpreter coverage reached 156/292 driver lines. Exhaustive and
timed workloads run in the release binary. The release and locked
builds replayed all 2,361 proof obligations, including their
dependencies. The rebuilt binary and Ofuda matched the originals byte
for byte. Independent verification against the published sources
accepted all 2,361 evidence objects without cache or proof search.
These are unreviewed local specifications and the stage S0 native
backend is trusted.
