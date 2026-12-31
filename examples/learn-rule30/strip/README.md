# Which left halves could sustain an alternating Rule 30 center?

Consider an arbitrary starting configuration with a zero at the center.
Let N(m) count the binary strings in positions −1 through −2m that admit
**some** choice of all other cells making the center alternate through
time 2m inclusive. The right half may differ for every candidate.
Our computer-assisted upper bound for every integer m ≥ 0 is

```text
N(m) ≤ min(52550033/10000 · (11/10)^m, 524630912/10000 · (1093/1000)^m).
```

For m = 64, direct counting gives a much smaller bound of **190,700**.
Any such 128-bit string has at least **18 ones**, including one in
positions −114 through −128. These necessary conditions hold for
arbitrary support on either side. They do not resolve the
[prize question](https://rule30prize.org/) about the trajectory from a
single live cell. We have no novelty or priority determination.

## How a trace fixes the left side

Use the [alternating-center setup](../README.md#alternating-center-starting-with-zero),
inspired by the [period-two notes](https://www.wolframcollatzmahler.com/mathematicians.html).
Write q(j) for the cell immediately to the right at time 2j. For
neighboring columns L,C,R the local rule rearranges to

```text
L(t) = C(t+1) XOR (C(t) OR R(t)).
```

When C is the alternating center, at odd t the OR is one, so the
first m bits of q determine L through time 2m−1. Then shift the pair
of known columns one place left and repeat with one less time step.
This determines 2m cells at time zero. An upper bound on possible
q words suffices even if some reconstructed left strings coincide.

## Counting signals without fixing the exterior

Retain w cells to the right. Initially their contents are arbitrary.
Each state is a set of possible w-bit rows at even time. For an input
symbol b, keep the rows whose nearest bit is b, evolve twice with
center bits 0 then 1, and take the union over all four choices at the
far boundary. Every actual trajectory survives this rule. Free boundary
choices may admit spurious signals. State 0 is empty and state 1
contains every row. Each symbol has a unique destination from each
state, so counting labeled paths counts **distinct** signals.

The [generator](main.mkt) enumerates sets in discovery order and
searches for integer weights. A bucket match alone never merges two
states. Its certificate starts with width, state count, numerator p
and lower weight bound B. Each following row gives an ID, its two
destinations a,b and its weight W. The [reader](check.mkt) independently
uses the opposite bit order, the four live truth-table entries, and a
reversed initial enumeration. It reconstructs each new set on first
use, checks equality on every revisit, requires the empty set exactly
at ID 0, and checks all counts, numeric fields and end of input.
A second copy of a nonempty set would not invalidate the bound.

Write T(i,k) for accepted words of length k from state i. The reader
checks W(0) = 0, W(i) ≥ B = 10,000 at all nonempty states, and

```text
1000 · (W(a) + W(b)) ≤ p · W(i).
```

For k = 0 the indicator of a nonempty state is at most W(i)/B.
Since T(i,k+1) = T(a,k) + T(b,k), induction gives
T(i,k) ≤ W(i)/B · (p/1000)^k. Take i = 1 and use N(m) ≤ T(1,m).
No numerical estimate of an eigenvalue enters this argument.

| Width | States including empty | W(1) | p | T(1,16) | T(1,32) | T(1,48) | T(1,64) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 6 | 32 | 39,463 | 1,400 | 439 | 58,098 | 7,767,957 | 1,039,180,791 |
| 24 | 67,659 | 52,550,033 | 1,100 | 316 | 5,211 | 36,928 | 217,551 |
| 26 | 179,182 | 524,630,912 | 1,093 | 316 | 5,174 | 34,950 | 190,700 |

The width-six counts at lengths 16 and 32 reproduce the earlier
backward calculation. For widths 24 and 26 the reader enumerates
every length-64 path and checks each recovered string in two ways.
One computes columns in parallel with the displayed XOR identity,
using a zero center at time 128. The other works backward in time
from that bit and tries both left bits in the rule table. Each
compares all 128 initial cells. Width 24 has eight signals with
outermost one at distance 114 and width 26 has six. Each has one
signal with just 18 ones. [Widening and replay](../actual/README.md) subsequently realized four
of the six minimum-radius words, excluded two, and attained the
minimum count.

## Consequences and limits

For uniformly sampled first 2m left bits, the probability that any
right half works is at most N(m)/4^m. With the usual binary prefix
metric, the upper box dimension of left halves allowing indefinite
alternation is at most log₂(1.093)/2 < 1/15. Indeed at scale 2^(−2m)
one can use the N(m) prefix cylinders, and odd prefix lengths cost
at most one extra bit. The strict inequality follows from 1.093⁵ < 1.58
and 1.58³ < 4. This is a sparsity bound. The countably many
finite-support rows already have Hausdorff dimension zero and the
bound does not exclude them. The [continuation](../actual/README.md) tests the boundary on
these six signals and obtains a stronger bound for length 64.

## Reproduce

Use a 64-bit host. Run from the repository root with the pinned
self-hosted seed. Each tool is standalone Makoto. The largest generator
and checker each used about 13 GB of resident memory here. Run them
sequentially. Omit 26 from the loop for a smaller check at about 2.5 GB.

```sh
set -eu
work=$(mktemp -d)
for tool in main check; do
  "${MAKOTO_SEED:-target/toolchain/makoto-seed}" < "examples/learn-rule30/strip/$tool.mkt" > "$work/$tool.c"
  cc -std=c11 -O2 -fwrapv -fno-strict-aliasing -DMAKOTO_TEST "$work/$tool.c" -o "$work/tests"
  "$work/tests"
  cc -std=c11 -O2 -fwrapv -fno-strict-aliasing "$work/$tool.c" -o "$work/$tool"
done
for width in 06 24 26; do
  case "$width" in
    24) "$work/main" > "$work/$width.csv" ;;
    *) "$work/main" "$width" > "$work/$width.csv" ;;
  esac
  "$work/check" < "$work/$width.csv" > "$work/$width.txt"
  cat "$work/$width.txt"
done
sed '3s/,2,3,/,0,3,/' "$work/06.csv" > "$work/bad.csv"
if "$work/check" < "$work/bad.csv"; then exit 1; else test "$?" -eq 1; fi
```

The last test changes an edge while keeping the weight inequality
valid. The reader must reject the discarded nonempty image. Further
negative tests changed a weight, a reused edge, the empty state, a
decimal field and the width, then tried truncated and doubled files.
The 6 and 24 runs also matched under address and undefined-behavior
sanitizers. The two tools share the Makoto compiler and runtime.
The mathematical interpretation of the computation needs review.
