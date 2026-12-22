# Pruning hidden-state search with consecutive readings

[`unitcut::bound`](src/unitcut.spec.mkt) proves a lower bound on the
number of states in any explanation of a `wander` log. It uses runs
of consecutive unit-time samples. Repeated readings can require
different states when their later observations diverge.

For example, four low readings followed by a high reading require
**five states** when every gap is one tick. If two of the first four
positions visited the same state, determinism would carry that
equality forward until the high reading coincided with a low one.
The two observed bands alone distinguish only two states.

## Example

The two masked samples at the end add no constraints. The returned
bound is tight for this trace. A five-state machine with a cycle
starting at state 1 can produce all seven samples. The program checks
the explanation with `wander::check` and applies the pruning theorem
to both schedules.

```makoto
use wander::Sample;
use wander::Band;
use wander::Visit;
use wander::Model;

fn late(fast: bool) -> bool {
    let low = Band { lo: -9, hi: -2 };
    let high = Band { lo: 3, hi: 4 };
    let hidden = Band { lo: i64::MIN, hi: i64::MAX };
    let x = Sample { first: 1, last: 1, value: low };
    let y = Sample { first: 1, last: 1, value: high };
    let z = Sample { first: 1, last: 1, value: hidden };
    let log = [Sample { first: 0, last: 0, value: low }, x, x, x, y, z, z];
    let c = unitcut::bound(&log, fast);
    let sensor = [low, low, low, low, high];
    let path = [
        Visit { state: 0, delay: 0, saved: hidden },
        Visit { state: 1, delay: 1, saved: hidden },
        Visit { state: 2, delay: 1, saved: hidden },
        Visit { state: 3, delay: 1, saved: hidden },
        Visit { state: 4, delay: 1, saved: hidden },
        Visit { state: 1, delay: 1, saved: hidden },
        Visit { state: 2, delay: 1, saved: hidden },
    ];
    let m = Model { status: 2, states: 5, entry: 1, tried: 0 };
    let ok = wander::check(&log, &path, &sensor, m);
    if !ok {
        return false;
    }
    proof {
        unitcut::safe(log, c, path, sensor, m);
    }
    assert c.size <= m.states;
    c.size == 5 && c.start == 0 && c.end == 7
}
fn main() -> u8 {
    let a = late(true);
    let b = late(false);
    if a && b { 0u8 } else { 1u8 }
}
```

## Using the bound

Call `unitcut::bound(&log, true)` for reverse scanning or pass
`false` for the forward reference. The returned `Cut` identifies a
half-open block `[start, end)`. Its first `size` samples must visit
different hidden states. Skip every candidate with fewer than
`size` states. No scratch slice is needed. The empty log returns
three zeros. A nonempty log returns a size of at least one.

Each sample after the first carries the delay since the preceding
sample. A block continues only when both delay bounds equal 1.
For example, the exact readings 0, 0, 7 with gaps [1,2] and [1,1]
admit a two-cycle with delays 2 and 1. Treating the first delay as
certainly 1 would incorrectly prune that explanation. The [tests](src/unitcut.mkt)
check this case and a later, stronger run following
a gap spanning 1 through `usize::MAX`.

The bound is a necessary condition. A candidate at or above the
bound still needs a checked trajectory. The routine does not
validate malformed logs. Closed intervals count as disjoint only
when one ends strictly before the other starts. The overlapping
sequence [0,1], [1,2], [2,3] gives a unit bound of 1 because each
adjacent pair can agree. [Interval packing](../packing/README.md)
gives 2. Take the larger of the two bounds when both are available.

## Algorithm and proof

For a block [a,b), compare each position j with j−p for a fixed
positive shift p. Let t be one plus the last conflicting right-hand
index relative to a. If there is no conflict, set t to p. Every
pair at that shift with its second index before a+t must visit
distinct states. Otherwise, advancing both by the same number of
unit ticks would force equal states at a disjoint pair.

The algorithm begins with the block length as its proposed bound
and takes the minimum with t for each shift. It stops once the
shift reaches the proposed bound because larger shifts cannot
reduce it. It keeps the largest result among blocks, ignoring
blocks too short to improve the current answer.

The [proofs](src/unitcut.proof.mkt) are stated against the parent
learner's actual `wander::explains` predicate.

- `locked` uses `wander::target` and the unit delay checks to carry
  equality forward. The common state's sensor lower endpoint would
  have to lie in both observed intervals.
- `distinct` lifts the last observed conflict for a shift to every
  earlier pair of the same shift in the certified prefix.
- `safe(log, cut, path, sensor, m)` counts the distinct state labels
  in that prefix and proves `cut.size <= m.states` for **every**
  compatible explanation, regardless of uncertain delays elsewhere.
- `maximum` proves that no larger prefix of the same block satisfies
  this conflict certificate once `peak` holds. This is a statement
  about the certificate for one block. It does not claim that a
  model of that size always exists.

Both schedules use constant auxiliary space and O(L²) worst-case
time for L samples. The forward schedule compares every pair at
each tested shift. The reverse schedule stops at the first
disjoint pair encountered from the right. It removes a trailing
run of full i64 masks once before considering the shifts. A long
run in one band followed by a disjoint marker and optional masks
then takes linear time. All executable scans are iterative.

## Native benchmark

The [driver](bench/src/main.mkt) constructs a block of L rows. The
first k−1 readings are [−5,1] and reading k is [10,15], counting
from one. The remaining L−k entries are full masks for L = 128
and [−20,20] for the larger traces. The latter still overlap both
bands but must be examined. The exact bound is k = 7L/8 in all
three cases. A timed solve checks the returned block and size and
hashes the result. Input generation is outside the clock.

Median milliseconds per batch on macOS arm64 over three release
runs with a 512 KiB stack are shown below. Each run used 12 pairs
per size with alternating order. All 108 paired checksums matched.

| Rows | Bound | Solves | Forward ms | Reverse ms | Reverse faster | Interval comparisons per solve, forward → reverse |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 128 | 112 | 16,384 | 1,406 | 4 | 36/36 | 8,008 → 111 |
| 512 | 448 | 256 | 347.5 | 75.5 | 34/36 | 128,800 → 29,119 |
| 2,048 | 1,792 | 16 | 337.5 | 48 | 33/36 | 2,063,488 → 460,543 |

The host was busy and the timer resolution was 1 ms. For 2,048 rows
forward batches ranged from 33 to 665 ms and reverse batches from
7 to 286 ms. The final column counts calls to the disjointness
test, excluding the linear block and mask scans. Forward scanning
compares L−p pairs at each shift p from 1 to k. Reverse scanning
makes k−1 comparisons with a masked tail, or k(L−k+1)−1 with a
partial tail. Timings measure bound construction alone.

## Verification and reproduction

The package and its dependency replayed 514/514 goals. The benchmark
replayed 551/551. Checked native, ASan and TSan agreed with the
interpreter on all 26 library tests and examples, and 27 in the
benchmark package. Coverage reached 119/121 executable library lines
and 22/74 driver lines. Timing and output paths ran separately in
the release benchmark. The example above also ran as an independent
release consumer with 516 proof goals.

Twelve simultaneous changes to a disposable copy, including weakening
unit-gap checks, altering interval comparisons and changing theorem
conclusions, left 17 obligations open. These included the safety and
maximum proofs.

The locked rebuild reproduced both the binary and the Ofuda.
Independent verification against the published sources regenerated
551 goals, replayed them without search or cache and reproduced the
binary bytes. This is an unreviewed local stage S0 rehearsal with a
trusted native backend.

Use the pinned Makoto 0.2 tools on PATH from the repository root.
The extra log check catches differences between declared examples
and observed outcomes.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
base=examples/learn-iterate/wide-search
src="$base/unit"
w="$out/wide-search"
p="$w/unit"
b="$p/bench"
mkdir -p "$b"
cp -R "$base/src" "$base/Kamotsu.toml" "$w/"
cp -R "$src/src" "$src/Kamotsu.toml" "$p/"
cp -R "$src/bench/src" "$src/bench/Kamotsu.toml" "$b/"
for pkg in "$p" "$b"
do
    kamotsu --package "$pkg" fmt --check
    kamotsu --package "$pkg" proof-coverage --report "$pkg/goals.json"
    kamotsu --package "$pkg" test --native --sanitize --coverage-report "$pkg/lines.info" > "$pkg/tests.log" 2>&1 || { cat "$pkg/tests.log"; exit 1; }
    cat "$pkg/tests.log"
    if grep -q 'result differs' "$pkg/tests.log"; then exit 1; fi
done
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/unitcutbench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha256"
kamotsu --package "$b" build --release --native-proofs --unreviewed --locked
shasum -a 256 -c "$out/first.sha256"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/policy.toml"
kamotsu --package "$src/bench" verify --policy "$out/policy.toml" --unreviewed "$bin.ofuda" "$bin"
for trial in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$out/run$trial"
done
```

<details>
<summary>Independent cross-check on 139,968 seven-sample logs</summary>

This extra native release consumer replayed 534 goals. It checks all
3⁷ choices of two exact labels and a missing value, combined with all
2⁶ assignments of unit delays or delays in [1,2]. The reference and
reverse scans agreed on every field of every cut. The parent learner
found a compatible explanation in every case. For all 128 exact binary
logs with unit delays, the bound matched the first model size found
by exhaustive increasing-size search.

There are at most 28 choices of size and cycle entry up to seven
states. A branching factor of two over six gaps gives at most 127
search nodes per choice. The fuel allowance of 3,556 covers this
entire search. Build this example as a separate binary package with
dependencies on `unitcut` and `widesearch`.

```makoto
use wander::Sample;
use wander::Visit;
use wander::Band;

fn compare(labels: usize, gaps: usize) -> u8 {
    let all = Band { lo: i64::MIN, hi: i64::MAX };
    let mut log = [Sample { first: 0, last: 0, value: all }; 7];
    let mut path = [Visit { state: 0, delay: 0, saved: all }; 7];
    let mut sensor = [all; 7];
    let mut exact = gaps == 0;
    let mut x = labels;
    let mut t = gaps;
    let mut i = 0usize;
    while i < 7
        invariant i <= 7
        decreases 7 - i
    {
        let value = if x % 3 == 0 {
            Band { lo: -4, hi: -4 }
        } else if x % 3 == 1 {
            Band { lo: 13, hi: 13 }
        } else {
            all
        };
        if x % 3 == 2 {
            exact = false;
        }
        if i == 0 {
            log[i] = Sample { first: 0, last: 0, value: value };
        } else {
            let hi = if t % 2 == 0 { 1usize } else { 2usize };
            log[i] = Sample { first: 1, last: hi, value: value };
            t = t / 2;
        }
        x = x / 3;
        i = i + 1;
    }
    let a = unitcut::bound(&log, true);
    let b = unitcut::bound(&log, false);
    if a.start != b.start || a.end != b.end || a.size != b.size {
        return 1;
    }
    let m = wander::learn(&log, &mut path, &mut sensor, 3556, false);
    if m.status != 2 {
        return 2;
    }
    proof {
        unitcut::safe(log, a, path, sensor, m);
    }
    assert a.size <= m.states;
    if exact && a.size != m.states {
        return 3;
    }
    0
}
fn main() -> u8 {
    let mut i = 0usize;
    while i < 139968
        invariant i <= 139968
        decreases 139968 - i
    {
        let status = compare(i / 64, i % 64);
        if status != 0 {
            return status;
        }
        i = i + 1;
    }
    0
}
```

</details>
