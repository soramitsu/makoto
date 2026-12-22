# Exact delay reduction for one transition

In [wide-search](../), a state moves to the next index each tick and
the last state returns to index `a`. Suppose the current state `s` is
known within a candidate orbit of size `n`. Which independent delays
from `first` through `last` need to be tried? At most the first `n`.
This native Makoto package computes the **shortest complete prefix**
of that window and the **earliest equivalent delay** for any requested
tick. Both operations take constant time and use no allocated storage.

For example, in a ten-state orbit returning to state eight, start at
zero and allow any positive delay. The first nine ticks visit states
one through nine. Tick 98 reaches state eight again. The smallest
complete interval is `[1, 9]` and the earliest representative of tick
98 is eight.

```makoto
fn main() -> u8 {
    let first = 1usize;
    let last = usize::MAX;
    let hi = window::cutoff(10, 8, 0, first, last);
    let u = window::earliest(10, 8, 0, first, 98);
    if hi != 9 || u != 8 || wander::advance(10, 8, 0, u) != wander::advance(10, 8, 0, 98) {
        return 1;
    }
    let v = window::earliest(10, 8, 0, first, last);
    if v != 9 || v > hi {
        return 2;
    }
    0
}
```

The [benchmark manifest](bench/Kamotsu.toml) shows both dependencies.
The library requires `a < n`, `s < n` and `1 <= first <= t` for
`earliest`, or `1 <= first <= last` for `cutoff`. The initial zero
delay of a log is handled separately by the parent package.

## Formula and proof

Write `p = n−a` for the cycle length and `b = max(first, a−s)` for the
first allowed tick at which the state lies on that cycle. These
formulas use mathematical integers.

* `earliest(n, a, s, first, t)` returns `t` for `t < b` and
  `b + (t−b) % p` otherwise.
* `cutoff(n, a, s, first, last)` returns `min(last, b+p−1)`. Both ends
  of the retained interval are inclusive. The implementation compares
  differences before addition, so `first+n` and `b+p` never need to
  fit in a machine word.

The [native proofs](src/window.proof.mkt) reason directly about
`wander::target`. They establish the Euclidean remainder identities
needed to reconcile its first-wrap and cycle branches. When `s+t >= a`,
the destination is `a + (s+t−a) % p` even before the first wrap.

* `truncate` proves `first <= u <= t`, `u < first+n` and exact target
  equality for `u = representative(n, a, s, first, t)`.
* `endpoint` bounds the inclusive cutoff. `complete` shows that the
  representative of every permitted tick lies in that prefix.
* `separate` proves that distinct retained delays reach distinct
  states. Before the cycle, destinations are strictly increasing and
  less than `a`. In the cycle the retained ticks differ by less than
  one period and hence have distinct residues.
* `minimal` proves no allowed earlier delay reaches the same state.
  Together these results give exactly one retained delay per reachable
  destination, including single-state cycles and windows ending
  before the cycle.

This is a local result. Replacing a delay preserves the destination and
therefore any fixed sensor reading at that destination. A shared period,
a constraint on absolute times or a globally coupled sum of delays
could forbid independent replacements. The lemmas do not claim that
the original delay is identifiable.

## Tests and native measurements

Before timing, each release launch enumerates all orbit sizes one
through twelve, all entries and start states, seven first ticks and
every upper endpoint through `first+3n`. The independent simulator
steps one tick at a time and records first visits. It checks 132,314
windows per launch, comparing the cutoff, earliest delay and a direct
scan in increasing order. Additional controls cover `usize::MAX`,
a one-state orbit, a prefix ending before the cycle and an incorrect
neighboring delay. A failed check exits nonzero.

Each timed batch makes 262,144 queries. The starting state varies,
the first tick cycles through 1 to 16, and the requested delay lies
within 100 ticks of `usize::MAX`. Both paths compute the tight cutoff,
check that the returned tick is in range, compare destinations and
accumulate a checksum. The direct path scans from the first tick until
it reaches the destination. The fast path uses `earliest`. Both are
measured on the same queries with alternating run order.

Three launches on a shared Apple M2 Ultra running macOS 27.3 gave 36
paired batches per row. Times are medians in milliseconds. Speedups
are the median of individual paired ratios.

| States | Entry | Scan ms | Fast ms | Paired speedup | Fast wins | Ties |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 2 | 2 | 1 | 2× | 23 | 9 |
| 64 | 21 | 6 | 1 | 5× | 34 | 1 |
| 256 | 85 | 123 | 1 | 47× | 36 | 0 |

All 108 pairs matched. Many fast batches took just one clock unit and
the host was busy, making these ratios coarse. They measure one delay
query workload. End-to-end search performance depends on the log,
sensor constraints and number of candidate orbits.

## Reproduction

Use the pinned Makoto 0.2 tools from the repository root.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
src=examples/learn-iterate/wide-search/window
p="$out/pkg"
b="$p/bench"
mkdir -p "$b"
cp -R "$src/../src" "$src/../Kamotsu.toml" "$out/"
cp -R "$src/src" "$src/Kamotsu.toml" "$p/"
cp -R "$src/bench/src" "$src/bench/Kamotsu.toml" "$b/"
for pkg in "$p" "$b"
do
    kamotsu --package "$pkg" fmt --check
    kamotsu --package "$pkg" test --native --sanitize --coverage-report "$pkg/lines.info"
done
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/windowbench"
shasum -a 256 "$bin" "$bin.ofuda" > "$out/first.sha256"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
shasum -a 256 -c "$out/first.sha256"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/policy.toml"
kamotsu --package "$src/bench" verify --policy "$out/policy.toml" --unreviewed "$bin.ofuda" "$bin"
for trial in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$out/run$trial"
done
```

Output columns give states, entry, query count, pair index, scan
milliseconds, fast milliseconds and checksum. The scan runs first
on even indices.

The library including `wander` replayed 389/389 goals, with 19/19
tests and examples passing. The benchmark replayed 499/499 with
23/23 passing. The interpreter, checked native, ASan and TSan all
agreed with no observed example differences. Interpreter coverage
reached 35/35 executable library lines and 52/112 driver lines.
The exhaustive and timed workloads run in the release driver. The
standalone example above also built with 394 proofs and returned zero.

In a disposable copy, substituting division for remainder, returning
the first delay on the transient branch and increasing the cutoff by
one left five proof obligations open. The unchanged locked release
matched the executable and Ofuda byte for byte. Independent verification
against these sources replayed all 499 evidence objects without cache
or proof search. This is a local rehearsal with unreviewed specifications
and the trusted stage S0 native backend.
