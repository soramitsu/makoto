# Learning from two uncertain arrivals

[`pairs::learn`](src/pairs.spec.mkt) searches for the smallest
deterministic hidden machine explaining interval readings at unknown
times. Use it on a single autonomous trajectory with a fixed observation
map. Transitions and sensor values need no prescribed functional form.
The fitted machine is one explanation. Other minimum machines can make
different predictions.

## Example

Take six consecutive readings 4, [0,1], [0,1], [2,3], [2,3], 4.
With at most five states the marker forces a five-cycle. Its four
interior positions can have repeated outputs. At unknown later times
observe 0 and then 2. Take four fully masked samples. Finally observe
two consecutive zeros and, after another unknown gap, two consecutive
threes. Every unknown gap can be as wide as [1, `usize::MAX`].

The two threes use both high positions. This leaves nowhere for
the earlier 2. A last pair of 3,2 instead admits the cycle 4,0,0,3,2.
[`marker`](src/pairs.mkt) exercises both outcomes and checks that the
one-window pass leaves the first example open.

Depend on `jointpairs` here and `widesearch` five directories up.
For L observations and cap C use L visits, C bands, L × C parent
indices and two separate L-row scratch logs. Reuse the buffers
on the next call. Only read the fitted path and sensor after status 2.

```makoto
let mut path = [Visit { state: 0, delay: 0, saved: mask.value }; 16];
let mut sensor = [mask.value; 5];
let mut mem = [0usize; 80];
let mut outer = [mask; 16];
let mut inner = [mask; 16];
let none = Model { status: 0, states: 0, entry: 0, tried: 0 };
let r = pairs::learn(&log, &mut path, &mut sensor, &mut mem,
                     &mut outer, &mut inner, [], [], none);
```

| Status | Guarantee |
| ---: | --- |
| 0 | Invalid input, wrong scratch shape or failed check |
| 1 | No explanation up to C states |
| 2 | A path and sensor table verified on the original log, with minimum state count |
| 3 | Undecided, including insufficient workspace |

The last three arguments stand for an arbitrary rival explanation in
the proof. The compiler erases them. The `tried` field belongs to
the returning stage and does not count all branches.

## Search and proof

1. [`blocks::learn`](../../../../blocks/README.md) attempts to
   arrange a cycle using disjoint observations and adjacent readings.
   Its packing supplies a lower bound even when the cycle fails.
2. Try [`capped::learn`](../README.md) on the full log. Return a
   decision immediately, preserving the existing one-gap cases.
3. For each uncertain gap, copy the log once and pin one allowed
   delay at a time. A rival with n states has a representative in
   the first n allowed ticks. The [shortening proof](../src/capped.proof.mkt)
   preserves the destination, all later starting states and every
   sensor constraint, including for a transient followed by a cycle.
4. Call `capped::learn` on this copy. It can choose a different
   second gap for each branch. Its own shortening proof applies
   to the already modified rival. No assumption of independent
   arrival states enters the proof.
5. After finding a fit of size k, search subsequent branches with
   cap k − 1. [`extend`](src/pairs.proof.mkt) proves that every
   larger rival already loses or ties. A checked fit at the global
   lower bound can return even if some branches remain open.
   Otherwise a sweep needs every branch settled. Repeat the winning
   trial at its original budget and recheck on the unmodified log.
   An unsuccessful replay leaves the sweep undecided.

Each level considers at most L C representative delays, with a fixed
number of levels. For positive L and C, the worst-case cost is
O((1 + L C)² (L² + L C⁴)) word operations and O(L C + L + C)
storage. Window widths do not multiply this bound. The extra search
can be expensive on ambiguous cases. It can return 3 even when a
solution exists. Use the [exact search](../../../../../README.md)
when the remaining cost is acceptable.

## Validation

The library replayed all 3,508 obligations. All 118 tests and
examples agreed across the interpreter, checked native, ASan and
TSan. The interpreter covered 120/128 executable lines.

The [native benchmark](bench/README.md) compares the decisions with
a separate enumeration of all sixteen possible interior labelings of
the forced cycle. The library exercises maximum delays, failed and
successful decisions, malformed buffers and winner reconstruction
with a deliberately weak lower bound. Native proof replay rejected
mutations that left the budget unchanged or skipped an additional
state count while extending coverage.

A separate run checked the solver on the [older successor-table
oracle](../bench/README.md), which includes mixed observations
without a forced five-cycle. All 455,961 log and cap combinations
matched the oracle. The staged release replayed all 4,042 goals.

To repeat that comparison, stage the packages in the [two-window
instructions](bench/README.md#reproduce). Also copy `src` and
`Kamotsu.toml` from `capped/bench` into a disposable sibling of
`pairs` named `cross`. In that copy replace the `jointcapped`
dependency with `jointpairs = { path = "../pairs" }`.
In `solve` add `let mut inner = [start(); 14];` next to `work`,
call `pairs::learn` in mode zero and insert `&mut inner[0..n]`
immediately after `&mut work[0..n]`. Leave the other modes and
the oracle unchanged. With `out` set by the staging instructions,
run the following commands.

```sh
cross="$out/layer/split/probe/capped/cross"
kamotsu --package "$cross" build --release --native-proofs --unreviewed
(ulimit -s 512 && "$cross/target/release/cappedbench") > "$out/cross-time"
grep -Fx 'mixed 455625 0 0 0' "$out/cross-time"
grep -Fx 'marker 272 16 48 0' "$out/cross-time"
```
