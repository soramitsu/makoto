# Learning feedback from untimed snapshots

[`lapse`](src/lapse.mkt) takes observations in chronological order.
There are **no timestamps, no upper bounds on the gaps and no supplied
family of updates**. The assumptions are a single autonomous deterministic
process, exact observations of its full state and at least one update
between consecutive observations. Equal IDs must mean identical full states.
The state domain can contain arbitrarily many unseen states.

The learner determines which observed states must recur and which pairs
must be reachable after some positive number of ticks. It also returns
a concrete total update with positive delays reproducing the observations.
Exact positive-tick forecasts are generally a different question.

## What can be inferred

Let `e` be the earliest observation **index** whose state appears again.
Use the log length if no state repeats. For any observed indices `i` and
`j`, every compatible process reaches the state at `j` from the state at
`i` after some positive delay exactly when

```text
i < j   or   j >= e
```

Set `i = j` to ask whether that state must recur. In particular, the
entire suffix from `e` onward must recur, including states seen only
once. A state before `e` could recur in the real system. Its recurrence
is simply not forced by the data.

For example, consider `[4, 2, 0, 0, 3, 2, 1]`. The first duplicate seen
online is `0` at index 3. When `2` reappears at index 5 it proves that
recurrence starts **at least as early as index 1**. One compatible update
is `4 → 2 → 0 → 3 → 1 → 2 → …`. The gaps `[1, 1, 4, 1, 2, 3]` reproduce
the log. Every compatible process must eventually get from `1` back to
`2`. Other compatible updates can take longer than one tick.

```makoto
fn main() -> u8 {
    let log = [4usize, 2, 0, 0, 3, 2, 1];
    let mut order = [0usize; 5];
    let mut rank = [0usize; 5];
    let f = lapse::learn(&log, &mut order, &mut rank, true);
    if f.count != 5 || f.cut != 1 || f.again != 5 {
        return 1;
    }
    if lapse::reach(&log, &order, &rank, f, 2, 3) != 4 {
        return 2;
    }
    if lapse::reach(&log, &order, &rank, f, 6, 1) != 1 {
        return 3;
    }
    if lapse::reach(&log, &order, &rank, f, 6, 0) != 0 {
        return 4;
    }
    if lapse::successor(&order, &rank, f, 1) != 2 {
        return 5;
    }
    let r = rank[1];
    if r >= f.count {
        return 6;
    }
    let possibilities = lapse::tick(f, r, 10);
    if possibilities.left == possibilities.right {
        return 7;
    }
    0
}
```

## Interface

- Use stable `usize` IDs, preferably dense. For variable-length byte
  strings, [`mapstate::intern`](../freeform/README.md) can supply the IDs.
  `order` needs one slot per distinct observation value. `rank` must
  accommodate every input ID as an index. Both arrays can be reused
  with arbitrary initial contents.
- `learn(&log, &mut order, &mut rank, fast)` returns `Fit`. A zero
  `count` signals empty input, inadequate storage, an out-of-range ID
  or an unsuccessful consistency check. Otherwise `order[0..count]`
  lists the states by first appearance, `rank[id]` gives their positions,
  and `cut` is `e`. If `cut < count` then `again` identifies another
  occurrence of the same state. With no repeats, `cut` and `again` equal
  the log length.
- `audit` checks the repeated pair or the no-repeat boundary, inverse
  mapping and placement of every observation. Keep the log and learned
  arrays together and unchanged. Call `audit` before using externally
  supplied certificates.
- `reach` accepts observation indices. Zero means positive reachability
  is unforced. A positive result is both a guarantee of eventual
  reachability and a concrete realizing delay **in the learned witness**.
  `lag` computes the same delay directly from first-visit ranks.
- `successor` executes one update of that witness on a state ID. The
  final rank returns to `cut` when a repeat is known. With no repeats it
  advances to the fresh state `rank.len()`. Unknown IDs also enter this
  absorbing state.
- `tick(f, p, h)` uses a first-visit rank `p` and a `u64` horizon.
  At zero it returns `p` twice. At every positive horizon the two
  returned `u128` values are distinct fresh symbolic names in two
  compatible processes. They witness ambiguity. They are neither
  array indices nor estimates of the teacher's state.

## Why the guarantees hold

The [specification](src/lapse.spec.mkt) quantifies over strictly
increasing mathematical integer epochs with the first at zero. These
times only occur in the proof. The learner never searches a time range.
A deterministic update is modeled by an arbitrary table on state IDs
with identity outside the table. Every finite trajectory segment admits
such a representation by assigning IDs to the states visited. A repetition
also makes its entire subsequent orbit finite. No table size or bound on
the elapsed times is supplied to learning.

The [proofs](src/lapse.proof.mkt) separate the universal statements from
the example update.

1. `periodic` proves the positive time between two equal states is a
   period of every later state. `forced` advances by a sufficiently large
   multiple of that period to prove a positive return path. A period can
   exceed the least period.
2. `replay` shows the learned update realizes the observations with
   positive delays, including successive identical snapshots.
   `counterexample` proves that no positive number of steps in this
   same update can reach a previous transient state. Together these
   give both directions of the reachability criterion.
3. To test a horizon `H > 0` from an observed state, arrange all observed
   ranks on a ring and insert `H` fresh states just after the query.
   `injective` checks the labels, and `compatible` proves every observed
   pair can still be followed in order with positive delays. Relabel
   the fresh block in two disjoint ways. `different` shows the states at
   tick `H` now disagree. The argument works even if every observation
   is identical. The construction uses mathematical integers and no
   storage proportional to the horizon.

If a sensor hides part of the state, the same reading need not imply the
same future. Known timestamps, a restricted state space or extra structure
on the update could also change which forecasts are identifiable.

## Native measurements

The reference searches the previously discovered states for each
observation. The optimized path checks `rank[id]` and validates it
against the active prefix of `order`. A stale entry can only be used
when both directions agree, so a new fit needs no pass clearing the
rank table. For `L` snapshots with `N` distinct IDs, this reduces the
worst-case search from `O(LN)` to `O(L)`. Both implementations include
the same linear audit. Reachability, witness stepping and symbolic
ambiguity queries take constant time.

The [driver](bench/src/main.mkt) checks every ordered pair in every
length-five log over three IDs, in both implementations. This gives
12,150 pair checks across 243 logs. It compares the cutoff with an
independent pair search, steps the learned witness to each requested
target, checks each positive lag and verifies absence of unforced paths
over one full traversal. These controls run before timing.

Each timed batch varies the final state, learns and audits the update,
queries a return delay, takes a witness step, checks a horizon and
accumulates a checksum. The long workloads have a distinct prefix and
one final repeat. The dense workload cycles through four IDs. The
benchmark alternates the first implementation in each of 12 pairs per
launch. Three launches use a 512 KiB stack.

| Snapshots | Fits per batch | Reference ms | Indexed ms | Paired speedup | Faster pairs |
| --- | ---: | ---: | ---: | ---: | ---: |
| 16, long | 131,072 | 14 | 6.5 | 1.83× | 26/36 |
| 128, long | 16,384 | 390 | 6 | 54.52× | 36/36 |
| 512, long | 4,096 | 1,172.5 | 6 | 173.77× | 36/36 |
| 128, dense | 16,384 | 20 | 7 | 2.15× | 27/36 |

All 144 pairs agreed. The time columns are pooled batch medians. The
speedup is the median of the 36 individual reference/indexed ratios.
The shared host showed substantial scheduling noise. For instance,
the median paired ratio on the longest log ranged from 148.19× to
200.00× by launch. One dense pair tied. Results describe these runs
and may differ on an idle host.

## Reproduction

Use the pinned Makoto 0.2 tools from the repository root.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
src=examples/learn-iterate/untimed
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
bin="$b/target/release/untimedbench"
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

Output fields are workload, snapshot count, fits, pair index, reference
milliseconds, indexed milliseconds and checksum. The reference runs
first on even pair indices.

The library replayed all 386 obligations and the driver replayed all
486 including the library. All 20 library and 26 combined tests and
examples agreed under the interpreter, checked native, ASan and TSan.
Every observed result matched its example. Portable line coverage
was 147/154 for the library and 76/145 for the driver. The example
above also ran as a standalone native application.

A combined negative control changed the wrap boundary, repeated-state
test, final witness edge and second ambiguity label. Seven goals stayed
open. The release and locked rebuild produced identical binary and
Ofuda files. Independent verification accepted 486/486 evidence
objects against the published sources without search or cache. This
local rehearsal uses unreviewed specifications and the trusted stage
S0 backend.
