# A certified lower bound for hidden-state search

[`packing::bound`](src/packing.spec.mkt) returns the maximum number of
pairwise disjoint nonempty reading intervals in a `wander` log.
A state has one stationary sensor interval, so it cannot explain two
disjoint readings. If the bound is k, every search size below k can
be discarded. A cap below k rules out every model under that cap.

Both schedules take `&[Sample]`, a mutable index slice of the same
length, and a Boolean selecting the optimized schedule. The first k
scratch entries on return identify actual input rows in increasing
interval order. The remainder is scratch. The code uses native
Makoto with no heap allocation or fixed state limit.

## Example

Four samples have the values [9,10], [2,7], [−3,2], [6,8] with one
tick between consecutive samples. The bound returns indices 2, 3, 0.
Their right endpoints 2, 8, 10 together hit every interval in the
log. A three-state orbit 0 → 1 → 2 → 1 with sensor intervals [9,10],
[6,7], [−3,2] achieves this lower bound.

```makoto
use wander::Band;
use wander::Sample;
use wander::Visit;
use wander::Model;

fn assignment(fast: bool) -> bool {
    let a = Band { lo: -3, hi: 2 };
    let b = Band { lo: 2, hi: 7 };
    let c = Band { lo: 6, hi: 8 };
    let d = Band { lo: 9, hi: 10 };
    let log = [
        Sample { first: 0, last: 0, value: d },
        Sample { first: 1, last: 1, value: b },
        Sample { first: 1, last: 1, value: a },
        Sample { first: 1, last: 1, value: c },
    ];
    let mut scratch = [usize::MAX; 4];
    let k = packing::bound(&log, &mut scratch, fast);
    let path = [
        Visit { state: 0, delay: 0, saved: a },
        Visit { state: 1, delay: 1, saved: a },
        Visit { state: 2, delay: 1, saved: a },
        Visit { state: 1, delay: 1, saved: a },
    ];
    let sensor = [d, Band { lo: 6, hi: 7 }, a];
    let m = Model { status: 2, states: 3, entry: 1, tried: 0 };
    let ok = wander::check(&log, &path, &sensor, m);
    if !ok {
        return false;
    }
    proof {
        packing::safe(log, scratch, k as int, path, sensor, m);
    }
    assert k <= m.states;
    k == 3 && scratch[0] == 2 && scratch[1] == 3 && scratch[2] == 0
}
fn main() -> u8 {
    let a = assignment(true);
    let b = assignment(false);
    if a && b { 0u8 } else { 1u8 }
}
```

Intervals are closed. For example [0,1] and [1,2] share 1, so that
pair alone yields one. Adding [2,3] raises the bound to two. A full
i64 range can stand for a missing reading. Empty intervals are
ignored. The bound does not validate sample times or certify that a
trace is well formed. Continue using `wander::check` for proposals.

This is a lower bound on the number of hidden states. Even a maximum
packing can be smaller than the true minimum. For example, unit
delays and exact readings 0, 0, 1 need three states because a
two-state orbit must already repeat a visited state at sample 2.
Only two intervals are disjoint.

## What the proofs establish

The [proofs](src/packing.proof.mkt) have two independent parts.

1. `safe(log, scratch, k, path, sensor, m)` requires only
   `packed(log, scratch, k)` and
   `wander::explains(log, path, sensor, m)`. It proves
   `k <= m.states`. Every selected row contains the lower endpoint
   of its associated state's sensor interval. Strict separation
   gives different visited state labels for every pair. Counting
   selected labels below successive integer cutoffs shows that
   there are at most `m.states` labels. This argument makes no
   assumptions about the scheduling of visits or the order of
   search.
2. `maximum(log, scratch, k, other, n)` proves `n <= k` for any
   competing packing with `n <= log.len()`. Its input certificate
   `complete` comes from either execution path. If k is smaller
   than the log length, every nonempty interval must contain a
   selected right endpoint. Given any competing packing, its
   final interval must start at or before the last endpoint.
   None of its preceding intervals can use that endpoint. Removing
   the final competing interval and the last endpoint preserves
   a cover of the remaining competing intervals. Induction yields
   the bound. A result equal to the log length is already maximal.

To use the bound in a completeness proof, retain the scratch
certificate until calling `packing::safe`, or carry its sequence
as a ghost value. The example above instantiates the theorem after
checking a concrete explanation.

## Optimization

The reference repeatedly finds the smallest right endpoint of an
interval that starts strictly after the previous selection. It scans
the full log at most k+1 times. The optimized path uses the caller's
scratch for an in-place heap sort by right endpoint and source index,
skipping the sort when the input is already ordered. A forward pass
compacts the disjoint indices into that same buffer. A second pass
uses binary search over selected endpoints to certify coverage of
all nonempty readings. A failed check falls back to the reference.
The pruning and maximality proofs do not depend on a sorting axiom
or an assumed permutation.

The successful optimized path takes O(L log(L+1)) time for L rows.
Reference and fallback cost O(L(k+1)). Both use the same L indices
and constant additional runtime space. For small k, the reference
can be cheaper than sorting.

## Native benchmark

The [driver](bench/src/main.mkt) generates reverse-ordered pairs
[4j,4j+2] and [4j+1,4j+3]. Each pair overlaps and different pairs
are disjoint. A timed solve computes the bound, checks k = L/2 and
the selected endpoints, and hashes all k selected row indices and
right endpoints. Inputs and scratch are prepared outside the clock.

Median milliseconds per batch over three macOS arm64 release runs
with a 512 KiB stack limit are shown below. Each run used 12 pairs
per size and alternated execution order. All 108 paired checksums
matched.

| Rows | Bound | Solves | Reference ms | Optimized ms | Faster pairs |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 128 | 64 | 2,048 | 175 | 130 | 22/36 |
| 512 | 256 | 256 | 300.5 | 105.5 | 30/36 |
| 2,048 | 1,024 | 32 | 589 | 12.5 | 36/36 |

The host was busy and the timer resolution was 1 ms. At 2,048
rows the reference ranged from 64 to 777 ms and optimized batches
from 6 to 194 ms. This measures bound construction alone. The
saving during model search depends on the number and cost of the
smaller candidates pruned.

## Verification and reproduction

Including the `wander` dependency, the library replayed all 659
proof goals and the benchmark replayed all 723. The interpreter,
checked native executable, ASan and TSan agreed on all 22 tests
and examples in the library package and 23 in the benchmark package.
Coverage was 160/174 executable library lines and 29/86 driver
lines. Release runs exercised the clock and output code separately.
The example above passed as a standalone release consumer with 665
goals and a 512 KiB stack.

A disposable copy with simultaneous changes to interval selection,
verification and several theorem conclusions left 12 goals open,
including the safety and maximality proofs. The locked rebuild
reproduced the binary and Ofuda. Independent verification against the
published source tree regenerated all 723 goals, replayed them
without search or cache and reproduced the binary byte for byte.
This is an unreviewed local stage S0 rehearsal with a trusted native
backend.

Use the pinned Makoto 0.2 tools on PATH from the repository root.
The extra log check catches differences between declared examples
and observed outcomes.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
base=examples/learn-iterate/wide-search
src="$base/packing"
w="$out/wide-search"
p="$w/packing"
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
bin="$b/target/release/packingbench"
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
<summary>Standalone native cross-check for all 65,536 four-row inputs</summary>

This release consumer passed all 65,536 cases with 697 replayed goals.
It checks every combination of four signed
intervals with both endpoints in 0 through 3, including reversed
intervals. It compares both schedules and every chosen index. Its
independent oracle tries all 16 subsets of each log. The time fields
are deliberately uniform because the bound uses the interval data
alone.

```makoto
use wander::Band;
use wander::Sample;

fn slot(tag: usize) -> Sample {
    let code = tag % 16;
    let a = (code % 4) as% i64;
    let b = (code / 4) as% i64;
    Sample { first: 1, last: 2, value: Band { lo: a, hi: b } }
}
fn counts(log: &[Sample], mask: usize) -> usize
    requires log.len() == 4
{
    let mut j = 0usize;
    let mut k = 0usize;
    let mut bits = mask;
    while j < 4
        invariant j <= 4 && k <= j
        decreases 4 - j
    {
        if bits % 2 == 1 {
            let x = log[j].value;
            if x.lo > x.hi {
                return 0;
            }
            let mut m = mask;
            let mut i = 0usize;
            while i < j
                invariant i <= j
                decreases j - i
            {
                let y = log[i].value;
                if m % 2 == 1 && x.lo <= y.hi && y.lo <= x.hi {
                    return 0;
                }
                m = m / 2;
                i = i + 1;
            }
            k = k + 1;
        }
        j = j + 1;
        bits = bits / 2;
    }
    k
}
fn main() -> u8 {
    let mut a = [0usize; 4];
    let mut b = [0usize; 4];
    let mut t = 0usize;
    while t < 65536
        invariant t <= 65536
        decreases 65536 - t
    {
        let log = [slot(t), slot(t / 16), slot(t / 256), slot(t / 4096)];
        let ka = packing::bound(&log, &mut a, true);
        let kb = packing::bound(&log, &mut b, false);
        if ka != kb || ka > 4 {
            return 1;
        }
        let mut j = 0usize;
        while j < ka
            invariant j <= ka
            decreases ka - j
        {
            if a[j] != b[j] {
                return 2;
            }
            j = j + 1;
        }
        let mut best = 0usize;
        let mut mask = 0usize;
        while mask < 16
            invariant mask <= 16
            decreases 16 - mask
        {
            let c = counts(&log, mask);
            if c > best {
                best = c;
            }
            mask = mask + 1;
        }
        if best != ka {
            return 3;
        }
        t = t + 1;
    }
    0
}
```

To repeat this check, use a binary package depending on both
`widesearch` and `packing` and build the code above as its entry point.
A successful run returns zero. Errors 1, 2 and 3 indicate a size
disagreement, a witness disagreement and disagreement with subset
enumeration, respectively.

</details>
