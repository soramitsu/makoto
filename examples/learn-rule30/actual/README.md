# Exact left-side minima for two alternating traces

Start with **any** binary row and require its center to alternate,
starting at zero, for L ticks including time zero. Let r be the
largest distance of a live cell among the first L−1 cells to its
left, or zero if all are dead. Let h count the live cells there.
Minimize each quantity separately, allowing any right half.

| L | Signals at width 26 | Minimum r | Attaining signals | Minimum h | Attaining signals |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 129 | 190,700 | 114 | 4 | 18 | 1 |
| 193 | 4,590,297 | 173 | 2 | 28 | 2 |

These are computer-assisted results for finite times. The two minima
in each row occur on different examples. The minimum possible
**two-sided** radius of a finite seed is also 114 or 173 respectively,
because the right sides in the radius examples fit well inside these
distances. Neither result decides eventual periodicity for the
[single live cell](https://rule30prize.org/).

## Lower bounds

First validate the [width-26 graph](../strip/README.md). A signal q
records the immediate right neighbor at times 0,2,4,…,L−3. Every
actual row yields a path from state 1 avoiding state 0. The graph
allows an arbitrary exterior at every tick, so some paths may be
impossible. Each signal fixes the L−1 initial left cells by the
[recovery equation](../strip/README.md#how-a-trace-fixes-the-left-side).
The [checker](check.mkt) traverses all paths of lengths 64 and 96.
It uses temporal bit vectors, crossing the 128-bit boundary explicitly
in the longer calculation. It asserts the bounds on every leaf.

For L = 129 exactly six paths attain the radius bound and one attains
the count bound before checking the exterior. For L = 193 exactly
two attain each bound. A reported number of signals always counts
different words, irrespective of the number of rows producing them.

## When widening removes a signal

The [search](main.mkt) begins with the 19 right cells that determine
the first ten samples. Two more initial bits determine each next
sample. For fixed odd width w = 2d−1, the strip at time 2t must
give the next d prescribed samples starting at index t. We can
test that condition without knowing the exterior by finite propagation
speed. Retain all distinct rows in successive slices by applying two
steps with both choices of boundary at each step, then applying the
test. Stop as soon as the final sample is covered.

Work backwards, keeping a row precisely when some edge reaches the
next retained slice. For width w+2, append all four bit pairs to
each surviving initial row. Any genuine solution restricts to one of
those rows, so this elimination cannot lose it. Also try every
surviving initial row padded with zeros and replay its entire signal.
This last step can provide an actual witness. A nonempty slice alone
does not establish existence.

The [search log](expected.txt) lists target ID, width, initial rows
tested, total forward slice memberships and surviving initial rows.
IDs 1 and 5 have zero survivors at width 29. They share a 60-bit
suffix with decimal value 651088189196620834, earliest bit first
in the least significant position.

For a separate check the reader starts afresh at the suffix, reverses
bit order, uses the four live neighborhoods of Rule 30 and never
uses the backwards pass. Of the 29-bit rows, 471,040 emit the
first fifteen samples. It then performs 45 two-tick advances with
unrestricted boundary bits, enforcing the next fifteen samples
after each. No rows survive. That suffix cannot occur **anywhere**
in such an alternating signal, since the start can be shifted by any
even number of ticks. Seven of the 190,700 length-64 words contain
it, giving the improved upper bound **190,693** for possible initial
left strings. Other impossible words could still remain.

## Upper bounds by ordinary evolution

The [checked rows](verified.txt) use IDs 0–6 for L = 129 and 7–10 for
L = 193. In both cases bit zero of each integer is the nearest cell
or earliest sample. Initial cells outside the specified masks are zero.

* Short rows give ID, q, r, h, high and low 64-bit halves of the left
  mask, and the right mask or the exclusion verdict.
* Long rows give ID, high and low halves of q split at bit 64, r, h,
  192 left bits written nearest first, and the right mask.

The reader recovers the long witnesses a second way, by descending
time and trying the two possible left neighbors against the truth
table. It evolves a complete cone of 257 or 385 cells without forcing
the center, checking every center bit and sample. For every accepted
short witness it also rejects each single left-bit flip and a flip of
the first right bit.

## The seven-cell pattern

For row 9 put a live cell at distances 1,8,15,…,190 to the left
and one at distance 6 to the right. This gives 28 live cells at
left. Its samples alternate 0,1 through all 96 positions.
There is a simple general reason for the left pattern. If the samples
alternate this way, write each temporal column as four repeating bits
in a number with its earliest bit in the units place. The center has
value 10. Use 4 for the right column, because its odd-time values are
masked. Rotate the center one time step and XOR it with the OR of
the current pair. The next seven left columns are

```text
11, 6, 12, 8, 8, 12, 10.
```

The last pair, 10 with right neighbor 12, gives the same next column
as 10 with right neighbor 4. The cycle repeats. For finite traces
only the shrinking valid prefix of each column matters. Thus the
initial live cells on the left occur exactly at distances 1 modulo 7.

The same cycle gives an upper bound for every length. Extend the
seven columns periodically in space in both directions. The local
recurrence holds also at the join, and the center alternates. Truncate
this row at radius L−1 on both sides. By propagation speed the first
L center bits stay unchanged. Hence the minimum h is at most
⌈(L−1)/7⌉. The result for L = 129 shows that equality can fail.
The one-cell **right** mask of row 9 was checked for the finite
experiment. The all-length construction uses a periodic right half
before truncation.

## Reproduction

Use the pinned seed and width-26 certificate from the private bundle,
or generate that certificate with the [strip commands](../strip/README.md).
Use the same file for both readers. The second assumes the first has
validated the entire graph. Run on a 64-bit machine with about 13 GB
available for the first reader.

```sh
set -eu
work=$(mktemp -d)
seed=${MAKOTO_SEED:-target/toolchain/makoto-seed}
d=examples/learn-rule30
cert=evidence/rule30/strip/26.csv
for unit in strip/check actual/main actual/check; do
  "$seed" < "$d/$unit.mkt" > "$work/study.c"
  cc -std=c11 -O2 -fwrapv -fno-strict-aliasing -DMAKOTO_TEST "$work/study.c" -o "$work/tests"
  "$work/tests"
  cc -std=c11 -O2 -fwrapv -fno-strict-aliasing "$work/study.c" -o "$work/study"
  "$work/study" < "$cert" > "$work/out"
  case "$unit" in
    strip/check) cat "$work/out" ;;
    actual/main) cmp "$work/out" "$d/actual/expected.txt" ;;
    actual/check) cmp "$work/out" "$d/actual/verified.txt" ;;
  esac
done
```

Both actual programs also passed address and undefined-behavior
sanitizers. The second reader rejects a width-24 file. The programs
share a compiler and runtime. No novelty or formal verification is claimed.
