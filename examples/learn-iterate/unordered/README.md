# Recovering both orders of a hidden pair

`couple::learn` fits the integer recurrence

```text
x(t+1) = x(t) * y(t) + k
y(t+1) = x(t) + y(t) + l
```

from complete signed `i32` observations at ticks 1 and 2. It infers both
constant offsets, every compatible ordered integer pair at tick 0 and the
tick 3 prediction. The update family and the two tick numbers are fixed.
Neither the offsets nor the initial states need a candidate list or a
user-supplied range. This example needs two exact observations. It can
also use an exact or interval reading of one initial coordinate.

## Example

```makoto
use couple::Hint;
use couple::Row;

fn hidden() -> bool {
    let a = Row { x: 6, y: 5 };
    let b = Row { x: 30, y: 11 };
    let h = Hint { enabled: false, second: false, lo: 0, hi: 0 };
    let m = couple::learn(a, b, h);
    m.k == 0 && m.l == 0 && m.low == 2 && m.high == 3
        && m.forward && m.reverse && m.next_x == 330 && m.next_y == 41
}

example hidden() admits true;
```

| `forward` | `reverse` | Compatible starts | Forecast |
| --- | --- | --- | --- |
| false | false | None | Abstain. Both prediction fields are zero. |
| true | false | `(low, high)` | `(next_x, next_y)` |
| false | true | `(high, low)` | `(next_x, next_y)` |
| true | true | Both orders | One shared `(next_x, next_y)` |

Always check the flags before using either the roots or the forecast.
A genuine forecast can be zero. An equal pair occurs only once, in
forward order. A disabled `Hint` ignores all other fields. When enabled,
`second` selects `y(0)` if true and `x(0)` otherwise. The interval
`[lo, hi]` includes both endpoints and is empty if `lo > hi`.

In the example, `x(0)` in `[3, 5]` selects `(3, 2)` and `y(0)` in
`[3, 3]` selects `(2, 3)`. No later measurement distinguishes them.
The example in [the contract](src/couple.spec.mkt) with observations
`(-16, 2)` and `(-27, -16)` learns `k = 5` and `l = -2`. The hint
`x(0)` in `[-4, -2]` selects `(-3, 7)` and the prediction is `(437, -45)`.

## Inversion and proof

With rows `a` and `b` the offsets follow from `a → b`. Subtracting the
offsets from `a` yields the initial product `p` and sum `s`.

```text
k = b.x - a.x * a.y         l = b.y - a.x - a.y
p = a.x - k                 s = a.y - l
q = s*s - 4*p = (y(0) - x(0))²
```

[The implementation](src/couple.mkt) bisects the possible separation.
It accepts a pair only if the separation squares to `q` and agrees with
the difference after halving `s - gap`. This excludes negative and
nonsquare values and checks parity. It tests each order against the hint.

The measurements imply `|s| ≤ 2³³` and `q < 2⁶⁸`. Thus every exact
separation is below `2³⁴`. All arithmetic uses checked `i128` after
widening. Translating `s - gap` by `2³⁵` before division implements
floor division even for negative roots. The search uses constant space,
no allocator and at most 34 bisections. It returns early on an exact
square and tightens the upper endpoint to 16, 256, 4096 or 65536 when
the measured `q` allows. A test recovers `(-6442450943, 0)` and its
reverse, with a coordinate outside the observation type.

[The checked lemmas](src/couple.proof.mkt) cover three separate claims.

- The `learn` contract and `sound` show that each reported ordering
  reproduces both observations and satisfies the hint. Given the
  certificate in that contract, `complete` takes *any* mathematical
  integers `x, y, k, l` satisfying the same observations and proves
  the offsets agree and the pair is reported. Two false flags thus
  exclude every compatible integer solution.
- `indistinguishable` proves by induction that swapping the initial
  coordinates preserves both states at every positive tick. The
  statement uses mathematical integers and has no finite rollout limit.
- `extrapolate` connects two matching rows to the third state in the
  trajectory specification. The executable forecast covers tick 3.

The proofs concern this recurrence and its input contract. They assume
the observations obey the model when interpreting the forecast as a
prediction of the teacher.

## Native comparison

[The driver](bench/src/main.mkt) compares complete fits against a
fixed-width reference using 34 bisections. It generates observations
from `(1, gap + 1)` and offsets `(-1, -2)`. Each scenario covers 16
consecutive gaps and four hint modes. Before timing, it compares all
nine result fields and separately checks the known offsets, roots and
flags. The timed batches rotate over those 64 inputs, mix every result
field into a wrapping checksum and reject unequal checksums or
nonpositive durations. The first implementation alternates on each
of 16 pairs per scenario. Times include fixture generation and checksum
work. The release performs timing and printing separately from the
portable tests.

On a shared Apple M2 Ultra, three launches with a 512 KiB stack gave
the following results for 524,288 fits per batch. Each cell shows the
median in milliseconds over 48 batches with the observed range in
parentheses. All 144 paired checksums agreed.

| Initial gap | Fixed width | Adaptive |
| --- | ---: | ---: |
| 0–15 | 392 (64–652) | 24 (9–209) |
| 112–127 | 350.5 (80–624) | 92 (16–283) |
| 30000–30015 | 351.5 (242–716) | 172 (34–509) |

The timings varied considerably under load, and individual pairs could
favor the reference. The median fell in each launch for each scenario.
The speedup depends on the observed gap. For separations of 65536 or
more, the initial bracket has the full width.

## Reproduction

From the Makoto repository root, using the repository's Kamotsu toolchain
on `PATH`, copy the two packages to fresh scratch space.

```sh
set -eu
export KAMOTSU_EVIDENCE_CACHE=off KAMOTSU_JOBS=2
src=examples/learn-iterate/unordered
out="$(mktemp -d)"
p="$out/unordered"
b="$p/bench"
mkdir -p "$b"
cp -R "$src/Kamotsu.toml" "$src/src" "$p/"
cp -R "$src/bench/Kamotsu.toml" "$src/bench/src" "$b/"
kamotsu --package "$p" fmt --check
kamotsu --package "$b" fmt --check
kamotsu --package "$p" proof-coverage --report "$out/library.json"
kamotsu --package "$b" proof-coverage --report "$out/driver.json"
kamotsu --package "$p" test --native --sanitize --coverage-report "$out/library.info"
kamotsu --package "$b" test --native --sanitize --coverage-report "$out/driver.info"
kamotsu --package "$b" build --release --native-proofs --unreviewed
bin="$b/target/release/pairbench"
cp "$bin" "$out/first"
cp "$bin.ofuda" "$out/first.ofuda"
kamotsu --package "$b" build --release --locked --native-proofs --unreviewed
cmp "$out/first" "$bin"
cmp "$out/first.ofuda" "$bin.ofuda"
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/Kotowari.toml"
kamotsu --package "$b" verify --policy "$out/Kotowari.toml" --unreviewed "$bin.ofuda" "$bin"
for i in 1 2 3
do
    (ulimit -s 512 && "$bin") > "$out/rows-$i"
    cat "$out/rows-$i"
done
```

The example above was also checked and run in a disposable package.
The library replayed 188 of 188 obligations. All 8 tests and examples
passed, covering 78 of 78 executable lines. Including the driver gave
287 of 287 obligations and 11 tests and examples, covering 61 of the
driver's 121 lines. Checked native, ASan and TSan runs agreed with the
interpreter. The timed release also exercised the clock, digest and
reporting path.

Eight separate mutations in scratch copies each left an open proof
obligation (`K0201`). They changed the product offset sign, included 256
in the smallest bracket, admitted a lower square, applied the forward
hint to the reverse order, duplicated an equal pair, subtracted the
forecast offset, introduced an asymmetric update, or erased the reverse
case from the completeness conclusion.

The locked release reproduced the executable and Ofuda byte for byte.
An independent verification replayed all 287 goals without search or
cache and rebuilt the executable identically. This was an unreviewed
stage S0 build with a trusted native backend. Kamotsu reported Ofuda
identity `ffe6285636c135799ffe866d5a7aba6c6ef141b098a344f0185b978cd1389641`
and artifact identity
`b1b4692e1d2372d3eb195a2743c1bf2e78cac5e42af6e6310853c676718b34ee`.
