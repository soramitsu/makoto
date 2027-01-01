# Equal-height filter comparison

See [the predeclared design](PLAN.md), [raw counts](ablation.csv),
and [Makoto source changes](changes.patch).
The 45 control sextuples each use height 10¹⁰ in every arm.

| Mask | Planner restrictions | Classes | Nonzero probes |
|---|---|---:|---:|
| 0, 2 | Full or first powers only | 501,804 | 271,371 |
| 1, 3 | Base primes ≤251 | 893,088 | 611,397 |
| 4, 6 | No explicit odd denominator-order shortcut | 1,010,484 | 785,891 |
| 5, 7 | Both restrictions | 1,779,600 | 1,439,806 |
| 8 | Prior direct search | 2,963,388 | 5,039,622 |

No arm had any primitive survivors or extensions on these 45 rows.
All nine arms recovered the same two incompatible sixths on a separate
five-element control at height 2,000,000, excluded from the totals.

No selected modulus used a proper prime power in this sample. Disabling
proper powers had no aggregate effect here. The full planner chose
primes above 251 on 42 rows. The prime cap alone increased probes on
33 rows and reduced them on nine. Disabling the odd-order shortcut
alone increased probes on 38 and reduced them on three. That switch
also removes the supplemental primes supplied by this shortcut.
Mask 7 still uses the new planner, so the residual difference against
arm 8 includes the ordering and stopping rules. Counts exclude setup.
They do not measure relative elapsed time or establish a result on
other rows or heights.

From the root of the checkout or review bundle with the seed built,
apply the experimental changes to a private temporary copy.

```sh
set -eu
umask 077
export MAKOTO_SEED="${MAKOTO_SEED:-$PWD/target/toolchain/makoto-seed}"
tmp=$(mktemp -d)
a=examples/learn-diophantine/ablation
mkdir "$tmp/examples"
cp -R toolchain std "$tmp/"
cp -R examples/learn-prizes examples/learn-diophantine "$tmp/examples/"
(cd "$tmp" && patch -p0 < "$a/changes.patch")
sh "$tmp/examples/learn-prizes/build.sh" diophantine "$tmp/study"
"$tmp/study" --ablate > "$tmp/report.csv"
cmp "$a/ablation.csv" "$tmp/report.csv"
sh "$tmp/examples/learn-prizes/build.sh" diophantine "$tmp/tests" tests
"$tmp/tests"
```

The private build passed the existing tests. Its test output matched
the ordinary study log byte for byte, and its default run reproduced
the previous default output. The first nine-arm run took 29.27 seconds
on a shared Mac, including source reconstruction.
