# Minimum hidden states with wide timing windows

[`freefit::learn`](src/freefit.spec.mkt) constructs a smallest deterministic
machine, a sensor value for each state and one admissible elapsed time
between observations. It needs no fuel, transition calibration or assumed
number of states beyond the caller's output capacity. The construction
uses a cycle. Its minimum is proved against all admissible
[`wander` explanations](../src/wander.spec.mkt), including machines
with a transient prefix.

A reading is a closed signed 64-bit interval. A fully masked reading
spans the entire range. Let k be the largest number of pairwise disjoint
readings. The method is **decisive** whenever every delay window after
row zero includes at least k consecutive positive integers. This
condition depends on the data. The caller need not supply k.

## A worked fit

The [rotate example](src/freefit.mkt) has three disjoint intervals.
Their sorted right endpoints are 2, 8 and 10. The first reading selects
8, so the returned cycle emits 8, 10, 2 and repeats. Write M for
`usize::MAX` on the 64-bit target.

| Row | Reading | Delay window | State | Emission | Delay |
| ---: | --- | --- | ---: | ---: | ---: |
| 0 | [6, 8] | [0, 0] | 0 | 8 | 0 |
| 1 | [2, 7] | [1, 3] | 2 | 2 | 2 |
| 2 | [−3, 2] | [2, 4] | 2 | 2 | 3 |
| 3 | [9, 10] | [M−2, M] | 1 | 10 | M−1 |

The fit establishes one possible history. The actual hidden process,
sensor and elapsed times need not be unique. A different forecast can
be consistent with the same log.

## Calling the learner

Use package `jointfree`, module `freefit`. The arrays use the types
from `wander`. Give the path and index scratch exactly one slot per
sample. The sensor length is the maximum number of states. All three
output arrays may start with arbitrary values.

```makoto
let answer = freefit::learn(
    &log, &mut path, &mut sensor, &mut ids, true,
    [], [], Model { status: 0, states: 0, entry: 0, tried: 0 },
);
```

The final three arguments are ghost values. The empty values above
suffice for execution. To prove minimality or exclusion for a specific
competitor, pass its path, sensors and model there. These values are
erased. The code never inspects the competing explanation.

| Status | Meaning |
| ---: | --- |
| 0 | Empty log, wrong scratch lengths, reversed reading, invalid first row or invalid positive delay window |
| 1 | k exceeds the sensor capacity. No model within the cap can fit. |
| 2 | A checked minimum fit with `entry == 0`. Use `path` and the first k sensor slots. |
| 3 | A narrow window prevented the chosen jump. Feasibility remains undecided. |

The first sample must have delay [0, 0]. For every later sample the
minimum delay is positive and no larger than the maximum. Zero sensor
capacity is a valid exclusion case. Every nonzero status reports k in
`states`, with a complete disjoint packing in the first k entries
of `ids`. Only status 2 exposes a fitted machine. The field `tried`
counts attempted jumps, including the failed one for status 3. It is
zero for invalid input or exclusion.

The `narrow_fit` example explains why status 3 matters. The exact
readings 0, 1, 1 with unit spacing defeat the two-state cycle. A
two-state machine with a transient initial state and a self-loop
emitting 1 fits them. The example verifies that rival independently.

## Construction and proof

1. [Pack the readings](../packing/README.md) by minimum right endpoint.
   A stationary sensor cannot explain two disjoint readings.
   `packing::safe` therefore makes k a lower bound for every rival.
   A cap below k settles exclusion immediately after the bound and
   initial endpoint lookup.
2. Locate the first endpoint at or above each reading's lower end.
   In the usual case `packing::covered_at` gives a hit. When all
   n rows are packed, the packing certificate takes a shorter route
   and omits explicit coverage. The [counting lemmas](src/freefit.proof.mkt)
   handle this case too. Strict endpoint order gives distinct row
   indices. Omitting any one of n rows would leave at most n−1 choices
   for n distinct indices. The lower bound search must therefore find
   an endpoint within every reading.
3. Rotate the sorted endpoints to place the first observation at
   state zero. Each sensor entry is a singleton interval. For a jump
   from u to v, first advance by the lower delay limit to get q.
   Compute the forward distance d from q to v on the k-cycle.
   `freefit::jump` compares d with `last - first` before adding it
   to `first`. A zero result denotes failure. The [route proof](src/freefit.proof.mkt)
   derives the target using Euclidean division and proves 0 ≤ d < k.
   Thus every wide window admits the jump, even at the machine
   integer limit. No cumulative elapsed time is stored.
4. The path loop preserves `wander::row` for the completed prefix.
   Its success postcondition is `wander::explains`. Since the
   constructed state count equals the lower bound, it is minimal.
   In the public contract, status 3 implies a failed width condition.
   Along with the exact status 0 and 1 conditions, this proves
   constructive completeness for wide logs.

The reference schedule (`fast = false`) repeatedly scans for the next
endpoint and uses linear lookup. It takes O(nk) time for valid inputs.
The optimized schedule sorts the indices, certifies the result, then
uses binary lookup. Its normal cost is O(n log n + n log k) with an
O(nk) polynomial fallback in the packing routine if its sort proposal
fails certification. Both schedules use O(1) work per clock jump,
O(n) index scratch and constant additional runtime storage beyond
the input and output slices. The recursive counting proofs are erased.

## Native benchmark

The [benchmark](bench/src/main.mkt) generates descending pairs of
overlapping intervals. Each pair forces one emission, so k = n/2.
Every delay after row zero ranges from M−n+1 through M. The clock
covers the full solve, an independent `wander::check` and a digest
of every state, delay and emitted value. Input generation and initial
buffer allocation are outside the timed batches.

Three release runs under a 512 KiB process stack limit alternated
which schedule ran first across 12 pairs per size. All 108 paired
checksums matched. The times below are median milliseconds per batch.

| Rows | States | Fits per batch | Reference ms | Optimized ms | Optimized faster |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 128 | 64 | 1,024 | 294.5 | 86 | 32/36 |
| 512 | 256 | 128 | 370 | 54.5 | 35/36 |
| 2,048 | 1,024 | 16 | 519.5 | 5.5 | 36/36 |

Concurrent build load on the arm64 host made timings variable. The
2,048-row reference batches ranged from 276 to 807 ms and the
optimized batches from 4 to 173 ms. The timer resolves milliseconds.
The paired results support the trend for this family. They provide
little precision for estimating speedups on other workloads.

## Proof checks and finite oracle

The library replayed all 1,149 proof obligations, 490 in `freefit`.
The benchmark replayed all 1,214 with dependencies. As a negative
control, a scratch copy excluded both exact endpoint matches and
jumps at the upper delay limit, rejected a cap equal to k, changed
a narrow failure into exclusion and claimed strict improvement over
every competitor. Those five changes together left nine goals open.

The interpreter, checked native, AddressSanitizer and ThreadSanitizer
runs agreed on 36 tests and examples for the library and 37 for the
benchmark, including dependencies. Interpreter coverage reached
158 of 167 executable library lines and 34 of 94 driver lines. The
release benchmark exercises the timed driver separately. The only
changes in the packing dependency expose existing proof and
specification items. Its standalone qualification replayed all
659 obligations and passed all 22 tests and examples on the same
four schedules.

With the evidence cache disabled, a locked rebuild reproduced the
executable and Ofuda hashes. Independent verification against the
published sources replayed all 1,214 obligations without cache or
search and regenerated the executable byte for byte. This was a
local unreviewed rehearsal with the trusted stage S0 back end.
Specification approval remains separate.

The separate consumer below enumerates all 7,776 five-reading logs
over the six nonempty integer intervals in {0, 1, 2}. Its oracle
tries every one- and two-element emission subset before falling back
to three values. The two window families use [i, i+2] at row i > 0
and [M−2, M] respectively. Both schedules ran under both families,
giving 31,104 checked fits and 31,104 matching cap exclusions.
The demo passed 1,171 native release obligations.

<details>
<summary>Native Makoto consumer and finite oracle</summary>

```makoto
use wander::Band;
use wander::Visit;
use wander::Sample;
use wander::Model;

fn accepts(log: &[Sample], a: i64, b: i64) -> bool {
    let mut i = 0usize;
    while i < log.len()
        invariant i <= log.len()
        decreases log.len() - i
    {
        let x = log[i].value;
        if (x.lo > a || x.hi < a) && (x.lo > b || x.hi < b) {
            return false;
        }
        i = i + 1;
    }
    true
}
fn oracle(log: &[Sample]) -> usize {
    if accepts(&log, 0, 0) || accepts(&log, 1, 1) || accepts(&log, 2, 2) {
        return 1;
    }
    if accepts(&log, 0, 1) || accepts(&log, 1, 2) || accepts(&log, 0, 2) {
        return 2;
    }
    3
}
fn one(code: usize, fast: bool, high: bool) -> bool {
    let x = Band { lo: 0, hi: 2 };
    let alternatives = [
        Band { lo: 0, hi: 0 },
        Band { lo: 1, hi: 1 },
        Band { lo: 2, hi: 2 },
        Band { lo: 0, hi: 1 },
        Band { lo: 1, hi: 2 },
        x,
    ];
    let mut log = [Sample { first: 0, last: 0, value: x }; 5];
    let mut digits = code;
    let mut i = 0usize;
    while i < 5
        invariant i <= 5
        decreases 5 - i
    {
        let a = if i == 0 { 0usize } else if high { usize::MAX - 2 } else { i };
        let z = if i == 0 { 0usize } else if high { usize::MAX } else { i + 2 };
        log[i] = Sample { first: a, last: z, value: alternatives[digits % 6] };
        digits = digits / 6;
        i = i + 1;
    }
    let mut path = [Visit { state: 0, delay: 0, saved: x }; 5];
    let mut sensor = [x; 3];
    let mut ids = [0usize; 5];
    let m = freefit::learn(
        &log,
        &mut path,
        &mut sensor,
        &mut ids,
        fast,
        [],
        [],
        Model { status: 0, states: 0, entry: 0, tried: 0 },
    );
    if m.status != 2 || m.states != oracle(&log) || !wander::check(&log, &path, &sensor, m) {
        return false;
    }
    if m.states == 0 || m.states > 3 {
        return false;
    }
    let mut p = [Visit { state: 0, delay: 0, saved: x }; 5];
    let mut t = [x; 3];
    let r = freefit::learn(&log, &mut p, &mut t[0..m.states - 1], &mut ids, !fast, path, sensor, m);
    r.status == 1 && r.states == m.states
}
fn main() -> u8 {
    let mut i = 0usize;
    while i < 7776
        invariant i <= 7776
        decreases 7776 - i
    {
        if !one(i, true, true)
            || !one(i, false, true)
            || !one(i, true, false)
            || !one(i, false, false) {
            return 1;
        }
        i = i + 1;
    }
    0
}
```

</details>

## Reproduction

Run from the repository root with the pinned Makoto 0.2 tools on PATH.
These commands stage the packages in a temporary directory. The demo
uses the second Makoto block above.

```sh
set -e
work="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$work/no-elan"
src=examples/learn-iterate/wide-search
tree="$work/wide-search"
p="$tree/free"
b="$p/bench"
mkdir -p "$tree"
cp -R "$src/Kamotsu.toml" "$src/src" "$tree/"
for d in packing free free/bench
do
    mkdir -p "$tree/$d"
    cp -R "$src/$d/Kamotsu.toml" "$src/$d/src" "$tree/$d/"
done
for pkg in "$tree/packing" "$p" "$b"
do
    kamotsu --package "$pkg" fmt --check
    kamotsu --package "$pkg" proof-coverage --report "$pkg/goals.json"
    kamotsu --package "$pkg" test --native --sanitize --coverage-report "$pkg/lines.info" > "$pkg/tests.log" 2>&1 || { cat "$pkg/tests.log"; exit 1; }
    cat "$pkg/tests.log"
    if grep -q 'result differs' "$pkg/tests.log"; then exit 1; fi
done
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/freebench"
shasum -a 256 "$bin" "$bin.ofuda" > "$work/first.sha256"
kamotsu --package "$b" build --release --native-proofs --unreviewed --locked
shasum -a 256 -c "$work/first.sha256"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$work/policy.toml"
kamotsu --package "$src/free/bench" verify --policy "$work/policy.toml" --unreviewed "$bin.ofuda" "$bin"
for trial in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$work/run$trial"
done

demo="$p/show"
mkdir -p "$demo/src"
sed -n '/^use wander::Band;$/,/^```$/p' "$src/free/README.md" | sed '$d' > "$demo/src/main.mkt"
cat > "$demo/Kamotsu.toml" <<'TOML'
[package]
name = "freedemo"
version = "0.1.0"
edition = "2027"
strict_dependencies = true

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[dependencies]
jointfree = { path = ".." }
widesearch = { path = "../.." }
TOML
kamotsu --package "$demo" build --release --native-proofs --unreviewed
(ulimit -s 512 && "$demo/target/release/freedemo")
```
