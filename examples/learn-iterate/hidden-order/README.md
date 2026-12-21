# Learning hidden states from untimed readings

[`veiled`](src/veiled.mkt) learns a smallest deterministic finite machine
from a nonempty ordered sequence of exact `u64` emissions. Each hidden
state emits a single value. Many different states may emit the same value.
There is at least one transition between samples and no upper bound on
the gap. No transition rule, emission map, state count, timestamps or
candidate machines are supplied.

Let **D** be the number of distinct readings. The minimum is exactly
**D hidden states**, even for observations in an arbitrary order. This
does not identify the real machine. In particular, the assumptions here
are weaker than [observing full states](../untimed/README.md).

| Question | What the observations establish |
| --- | --- |
| Can two different readings come from the same hidden state? | No. Each state has one fixed emission. |
| Are two equal readings the same state? | Yes in every minimum-size realization. In a larger machine they can be distinct. |
| How many states does separating two occurrences require? | D for unequal readings and D + 1 for equal readings at different positions. |
| Does a repeated reading prove a return to the same hidden state? | No. All observation positions may have distinct states. |
| Is a particular emission forced H ticks after a sample? | At H = 0 the answer is the sample. At every positive H any `u64` value is possible, even with the whole log fixed. |
| Can a gap have a finite upper bound inferred from the log? | No. Each particular gap can have any positive length. |

The last three answers quantify over all compatible finite machines.
Assuming minimality or a fixed state budget changes the inference problem.

## Example

For `[9, 4, 4, 9, 7]` the learner returns three states. They emit
`[4, 7, 9]` in ascending order. The assigned state IDs are
`[2, 0, 0, 2, 1]`. A deterministic cycle `0 → 1 → 2 → 0`, starting at
state 2 with successive gaps `[1, 3, 2, 2]`, reproduces the observations.
The equal readings at positions 1 and 2 can be separated by adding a
fourth state emitting 4. A different compatible machine emits 55 ten
ticks after the first 4 and emits the second 4 one tick later.

```makoto
fn main() -> u8 {
    let log = [9u64, 4, 4, 9, 7];
    let mut emit = [0u64; 5];
    let mut first = [0usize; 5];
    let mut state = [0usize; 5];
    let d = veiled::learn(&log, &mut emit, &mut first, &mut state, true);
    if d != 3 || state[1] >= d || state[2] >= d {
        return 1;
    }
    let delay = veiled::gap(d, state[1], state[2]);
    let cost = veiled::separation(&log, &emit, &first, &state, d, 1, 2);
    if delay != 3 || cost != 4 {
        return 2;
    }
    let a = veiled::fork(&state, d, 2, 1);
    let b = veiled::fork(&state, d, 2, 2);
    if a == b {
        return 3;
    }
    let t = veiled::instant(1, 10, 2);
    if t != 12 || veiled::witness(&log, 1, 10, 55, t) != 4 {
        return 4;
    }
    if veiled::witness(&log, 1, 10, 55, 11) != 55 {
        return 5;
    }
    0
}
```

## Training and replay

- `learn` uses three caller-owned buffers. Give `state` exactly one
  slot per reading. Give `emit` and `first` at least D slots each. The
  log length always suffices. A zero return signals empty data,
  inadequate space, an incorrect state-buffer length or an unsuccessful
  consistency check. A positive result is the certified minimum D.
- Only the first D entries of `emit` and `first` are active. `first[r]`
  is an occurrence witnessing emission `r`. The implementations use its
  earliest occurrence. `audit` checks the witnesses, strict ordering,
  array lengths and every state assignment. Keep the arrays together.
- The learned ring starts in `state[0]`. `advance(d, x)` runs one tick.
  `gap(d, x, y)` gives a positive delay realizing the transition from
  observed state `x` to observed state `y`, including a full circuit
  if they coincide. These are example delays. The observations alone
  do not determine the actual elapsed times.
- `separation` returns the minimum size permitting two positions to
  differ, or zero for the same position. `fork(&state, d, p, i)`
  assigns a fresh ID D to occurrence `p` and preserves the other IDs.
  Append `log[p]` to the emission table and use the ring of size D + 1.
- `instant(p, h, i)` gives the sample times in a different model.
  `witness(&log, p, h, label, t)` emits at absolute tick `t` in this
  model. Tick zero is the first observation. The chain inserts `h`
  states emitting `label` after position `p` and finishes at an absorbing
  state with the same emission. Absolute times use `u128` to accommodate
  the full `u64` horizon plus the observation index. No storage scales
  with the horizon.

## Proofs

The [specification](src/veiled.spec.mkt) and [proofs](src/veiled.proof.mkt)
separate the lower bound from the chosen transition structure.

1. **Minimum.** Any rival state assignment must emit the correct value
   at every observation. Select one observation for each distinct
   reading. These representatives must occupy distinct states in the
   rival machine. `minimum` proves the count bound by showing that adding
   one rival state can account for at most one representative. This
   lower bound uses no restriction on how the rival moves between samples.
   `ring` and `replay` prove that D states suffice with strictly positive
   delays.
2. **Identity.** With exactly D states every rival state is occupied by
   a representative. `identity` proves equality of readings is equivalent
   to equality of states in every minimum-size model, up to renumbering.
   `cost` proves the stronger bound for a separated pair. `split` and
   `split_replay` construct the matching D + 1 upper bound.
3. **Ambiguity.** `deterministic`, `retained` and `ordered` check a finite
   chain with one distinct state per observation, optional inserted
   states and a final self-loop. `arbitrary` proves that any supplied
   emission is possible at any strictly positive horizon. The proof
   uses mathematical integers without an elapsed-time cap. The public
   API implements finite queries on that model.

The measurements below compare search methods. They provide no evidence
that the minimum machine is the original one.

## Native measurements

The reference makes repeated passes to find each next distinct label
and assign all its occurrences. This costs `O(LD)` for L observations.
The optimized path keeps a sorted prefix for alphabets of up to 16
values, with direct comparisons for tiny tables and early exits at the
endpoints. Larger alphabets use iterative heapsort over observation
indices in the state buffer, followed by compression and binary lookup.
The worst case is `O(L log L)`. Both methods audit the result.

The [driver](bench/src/main.mkt) checks all 243 five-reading logs over a
three-symbol alphabet. In both modes it compares the minimum with an
independent distinct count and exercises all 12,150 ordered pairs across
the two runs. It checks ring replay, separation cost, split assignments
and alternative chains. Additional controls cover extreme emissions,
wrong certificates, insufficient space and the largest `u64` horizon.

Each timed batch changes the last reading, trains, audits, checks a delay
and queries a compatible chain. The many-label workloads have L − 1
distinct readings. The dense workload has four. Three launches with
512 KiB stacks each run 12 pairs per workload, alternating order.

| Readings | Distinct labels | Fits per batch | Reference ms | Optimized ms | Paired speedup | Faster pairs |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 16 | 15 | 32,768 | 46 | 23.5 | 1.45× | 25/36 |
| 128 | 127 | 2,048 | 285.5 | 59.5 | 4.40× | 32/36 |
| 512 | 511 | 256 | 519 | 16.5 | 29.02× | 36/36 |
| 128 | 4 | 16,384 | 38.5 | 12.5 | 1.22× | 23/36 |

All 144 checksum pairs matched. Times are pooled batch medians.
Speedups are medians of the 36 individual reference/optimized ratios.
The shared host showed substantial variability. Per-launch median ratios
for 128 readings with 127 labels ranged from 1.81× to 10.37×. The dense
case had one slower launch at 0.83×. These results describe this workload
and host, with the clearest advantage on the largest alphabet.

## Reproduction

Use the pinned Makoto 0.2 tools from the repository root.

```sh
set -e
out="$(mktemp -d)"
export KAMOTSU_EVIDENCE_CACHE=off ELAN_HOME="$out/no-elan"
src=examples/learn-iterate/hidden-order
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
bin="$b/target/release/hiddenorderbench"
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

The driver prints the workload, log length, batch size, pair index,
reference milliseconds, optimized milliseconds and checksum. The
reference runs first for even pair indices.

The library replayed 567/567 proof obligations. The driver replayed
696/696 including its dependency. All 25 library and 30 combined
tests and examples agreed under the interpreter, checked native, ASan
and TSan. No observed example result differed. Portable coverage was
262/281 library lines and 96/174 driver lines. The standalone application
above also passed.

A combined corruption of the gap, separation cost, fork assignment and
chain boundary left eight proof obligations open. The locked rebuild
matched both the executable and Ofuda byte for byte. Independent
verification accepted all 696 evidence objects against these sources
without cache or search. This local rehearsal used unreviewed
specifications and trusted the stage S0 native backend.
