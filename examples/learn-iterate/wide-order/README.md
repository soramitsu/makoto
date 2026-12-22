# Minimum hidden machines at an unknown sampling period

`wide::learn` takes an exact ordered log of `u64` readings. It learns
the minimum number of states, an initial state, a deterministic update
and a fixed sensor map, with no given hidden labels, state count,
transition candidates, sensor model or time bounds. Its only timing
constraint is that **every pair of consecutive samples is separated by
the same unknown positive number of ticks**. The machine is autonomous.
Equal readings need not come from the same state.

The size is data-dependent. A run of `n−1` zeros followed by a one
requires `n` hidden states even though there are only two readings in
the alphabet. For independently varying gaps see [blind-order](../blind-order/).
If gaps can vary independently, a cycle with one state per distinct
reading suffices for an exact fit. See [wide-clock](../wide-clock/) for
interval readings and forecasts under an explicit state cap.

## Example

The `wideorder` library exports module `wide`. The benchmark manifest
shows the local dependency declaration. This complete example checks
two distinct predictions that are both consistent at the minimum size.

```makoto
fn main() -> u8 {
    let log = [0u64, 0, 0, 1, 0, 0, 0, 0];
    let mut z = [0usize; 8];
    let f = wide::learn(&log, &mut z, true);
    if f.states != 5 || f.entry != 4 {
        return 1;
    }
    if !wide::possible(&log, &z, f, 0) || !wide::possible(&log, &z, f, 4) {
        return 2;
    }
    if wide::forecast(&log, 5, 0) != 1 || wide::forecast(&log, 5, 4) != 0 {
        return 3;
    }
    0
}
```

The five states emit `[0, 0, 0, 1, 0]`. Start in state zero and move
forward one state per sample. State four can loop to itself, giving
next reading zero. It can also return to state zero, giving next
reading one. Both reproduce the eight observations.

* `learn(log, &mut z, fast)` needs exactly one `usize` per reading.
  It returns `Orbit { states, entry }`. The state count is positive
  exactly when the log is nonempty and the workspace length matches.
  `fast = true` reuses matches. `false` starts each match from scratch.
  Keep the log and the returned workspace together for querying ties.
* With `d = f.states`, state `s` emits `log[s]` for `s < d`.
  `advance(d, f.entry, s)` steps the sampled machine once. The update
  sends `d−1` to `f.entry` and all other states to their successor.
* `possible(log, z, f, a)` checks whether returning to `a` instead
  still explains the log at the same size. It requires the learned
  certificate for that log. `forecast(log, d, a)` returns the next
  sampled reading for a fitting orbit. Both queries take constant time.
  Iterate `a` from zero through `d−1` to enumerate the possibilities.
  The implementation selects the shortest fitting cycle at the minimum
  size. Uniqueness is never assumed.

## A teacher sampled every third tick

In this second client a nine-state teacher takes three steps between
samples. The sampler visits states one, four and seven. The learner
receives the readings alone and recovers a three-state orbit with a
unique next reading. States that were never sampled remain hidden.

```makoto
fn main() -> u8 {
    // Teacher only. Every third tick starting at hidden state one.
    let sensor = [9u64, 0, 7, 8, 1, 4, 3, 0, 5];
    let mut s = 1usize;
    let mut i = 0usize;
    let mut log = [0u64; 9];
    while i < 9
        invariant i <= 9 && s < 9
        decreases 9 - i
    {
        log[i] = sensor[s];
        let mut t = 0usize;
        while t < 3
            invariant t <= 3 && s < 9
            decreases 3 - t
        {
            s = if s == 8 { 0 } else { s + 1 };
            t = t + 1;
        }
        i = i + 1;
    }
    // The learner only sees the nine readings.
    let mut z = [0usize; 9];
    let f = wide::learn(&log, &mut z, true);
    if f.states != 3 || f.entry != 0 {
        return 1;
    }
    if wide::forecast(&log, f.states, f.entry) != sensor[s] {
        return 2;
    }
    if wide::possible(&log, &z, f, 1) || wide::possible(&log, &z, f, 2) {
        return 3;
    }
    0
}
```

## How the fit and lower bound work

Let the log length be `n`. A candidate with `d` states and return
edge to `a` has cycle length `p = d−a`. It fits precisely when every
position `i` from `d` to `n−1` repeats the reading at `i−p`. For
each positive shift `p < n`, `z[p]` records the longest matching
suffix between the log and the log shortened by `p`. A maximum length
`b` gives `d = n−b` and `a = d−p`. When no positive match exists,
choose `d = n` and `p = 1`. In particular a one-reading log learns a
self-loop. The special choice `p = n` is also permitted for queries
when `d = n`.

The fast path computes the Z-array of the reversed word without copying
it. Inside the rightmost known match, an earlier match supplies the
prefix up to the remaining room in that interval. If that earlier
match ends inside the interval then its very next comparison fails.
Otherwise successful comparisons advance the right endpoint. There
are at most `n` such advances and at most one failing comparison per
shift. This gives linear time, versus quadratic worst-case time for
the direct comparison. Both use `n` workspace words and iterative
native loops. The timing argument is separate from the checked
functional contracts.

The proofs in [wide.proof.mkt](src/wide.proof.mkt) establish the
following properties.

* `reuse` justifies every copied match. The contracts for `extend`,
  `fill` and `learn` establish maximality of all positive-shift
  matches, the chosen fit and success for valid buffers.
* `replay` proves that the learned orbit emits each recorded reading.
  `possible` decides exactly the fitting return edges and `future`
  relates the forecast formula `log[n−d+a]` to the next visited state.
* `minimum` quantifies over arbitrary rival emission and transition
  tables, a sampled state path and an arbitrary positive integer
  period `h`. The rival's update runs `h` times between readings.
  A repeated hidden state at indices `i < j` forces the remaining
  observations at those offsets to agree. If `j < d` that produces
  a suffix match longer than the maximum. Thus the first `d` sampled
  states must all differ. The proof counts at most one appearance
  of each rival state there, giving the universal lower bound.

A sampled machine itself realizes the bound by choosing period one.
More generally, the first `d` sampled states of any minimum machine
exhaust its states. Naming them in visit order leaves exactly the
choice of where the last state goes at the next sample. The checked
return-edge test covers these choices. The true state count may be
larger, in which case further forecasts are possible.

Physical tick duration and the update between samples are unidentified.
For instance, any sampled transition can be subdivided with new
intermediate states to obtain a larger machine and a longer constant
period with identical readings. The model assumes exact symbols, a
stable sensor and no missing samples.

## Native measurements

The release driver builds an even-length log of zeros with one
`u64::MAX` at index `n/2−1`. Its long overlapping runs stress the
direct path. The two symbols require `n/2+1` states and at least two
fitting return edges with different next readings. Each timed batch
learns from scratch, checks the expected state count and entry, verifies
both predictions and accumulates a checksum using sampled Z-table
entries. Initial log construction is excluded. Any failed check,
disagreement or nonpositive time fails the process.

Before measurement the driver enumerates all 512 binary strings of
length nine. For each log it checks both implementations against an
independent forward enumeration of every orbit at every size from
one to the claimed optimum. It rejects any smaller fit, checks every
minimum-size return choice, compares the next reading by replay and
checks that the chosen edge is feasible. These 1,024 fits per launch
are checked by the process exit code.

Times are median milliseconds per batch on a shared Apple M2 Ultra
running macOS 27.3. Speedups are medians of the individual paired
ratios. The reference runs first on even pairs. The shared host showed large
fluctuations, particularly for short fast-path batches. At 512 readings
the per-launch median ratios varied from 14.99× to 234.30×. These wall
times describe this workload and machine only.

On this input family the algorithmic difference is easier to reproduce
than the elapsed ratios. Write `n = 2m`. Reading backwards gives `m`
zeros, one exceptional symbol, then `m−1` zeros. The direct matcher
examines runs of lengths `m−1` down to zero on the first side and
`m−1` down to one on the other. Including `m` failed tests gives
`m²` symbol comparisons. Reuse leaves two runs of `m−1` successful
tests and the same `m` failures, or `3m−2` comparisons. At 4,096
readings that is 4,194,304 versus 6,142 comparisons per fit.
These analytical counts exclude branches and indexing. With short
matches on high-entropy logs the direct scan may be competitive.

| Readings | Hidden states | Fits per batch | Direct ms | Fast ms | Paired speedup | Fast wins |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 64 | 33 | 16,384 | 120.5 | 7.5 | 4.28× | 32/36 |
| 512 | 257 | 2,048 | 912.5 | 5 | 168.82× | 36/36 |
| 4,096 | 2,049 | 256 | 6,552 | 5 | 1,234.47× | 36/36 |

All 108 pairs agreed across 3 launches with a 512 KiB stack.

## Reproduction

Use the pinned Makoto 0.2 tools from the repository root.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
src=examples/learn-iterate/wide-order
p="$out/pkg"
b="$p/bench"
mkdir -p "$b"
cp -R "$src/src" "$src/Kamotsu.toml" "$p/"
cp -R "$src/bench/src" "$src/bench/Kamotsu.toml" "$b/"
for pkg in "$p" "$b"
do
    kamotsu --package "$pkg" fmt --check
    kamotsu --package "$pkg" test --native --sanitize --coverage-report "$pkg/lines.info"
done
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/wideorderbench"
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

Each row gives reading count, minimum hidden-state count, fits per batch,
pair index, direct milliseconds, fast milliseconds and checksum. The
direct path runs first on even indices.

The library replayed 313/313 proof obligations. The release driver
including the library replayed 386/386. All 15 library and 17 combined
tests and examples agreed in interpreter, checked native, ASan and TSan
runs. No observed example result differed. Interpreter coverage reached
79/84 executable library lines and 58/134 driver lines. Exhaustive and
timed workloads run in release mode. Both standalone examples above
also built with native proofs and returned zero.

A disposable copy with an inverted match comparison, incorrect overlap
reuse, broken wrap, inverted return-edge test and constant forecast
left six obligations open across those five functions. The locked
release rebuilt the binary and Ofuda byte for byte. Verification against
these sources replayed all 386 evidence objects without cache or proof
search. This is a local rehearsal with unreviewed specifications and
the trusted stage S0 native backend.
