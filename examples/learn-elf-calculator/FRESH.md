# A frozen comparison of Pivot, Scout and Orbit

Pivot and Scout emitted **byte-identical programs on 48 private synthetic
puzzles**. Both used 12,497 instructions. Orbit used 12,540 and won on one
puzzle. The earlier edition 23 checker accepted all three files. This
experiment measures local program lengths. It establishes neither a
competition score nor a guarantee that Pivot always matches Scout.

## Design and results

The [generator](validation/fresh.mkt) fixes six families of eight puzzles
before any search. Within a family, six to thirteen groups of six targets
give 36–78 targets per puzzle. The initial bank grows from one to 48 values.
The value limit alternates between the largest target and 10¹⁸. Tests check
the planted relations, global uniqueness of all 2,736 targets and rejection
of malformed inputs. The final two families are controls. All three solvers
receive the same file. A win means strictly fewer instructions for Pivot.
The [comparison](validation/fresh-stats.mkt) checks IDs and instruction
bounds, lists each difference and includes every row in the totals.

| Puzzle IDs | Construction | Pivot | Scout | Orbit | vs Scout W/T/L | vs Orbit W/T/L |
| --- | --- | ---: | ---: | ---: | --- | --- |
| 1–8 | Six prime multiples of each root | 2,808 | 2,808 | 2,809 | 0/8/0 | 2/5/1 |
| 9–16 | Additive cycles with four alternating gaps | 1,307 | 1,307 | 1,307 | 0/8/0 | 0/8/0 |
| 17–24 | Three prime multiples with conflicting offsets | 2,322 | 2,322 | 2,364 | 0/8/0 | 6/2/0 |
| 25–32 | Rectangles mixing ratios and differences | 1,919 | 1,919 | 1,919 | 0/8/0 | 0/8/0 |
| 33–40 | Simple additive ladders | 1,142 | 1,142 | 1,142 | 0/8/0 | 0/8/0 |
| 41–48 | Independent draws | 2,999 | 2,999 | 2,999 | 0/8/0 | 0/8/0 |
| Total | All 48 | 12,497 | 12,497 | 12,540 | 0/48/0 | 8/39/1 |

## Why puzzle 3 matters

Puzzle 3 has eight roots, each multiplied by 13, 17, 19, 23, 29 and 31.
All three solvers tried settings 1 through 8 in order. The
[graph selection code](src/forest.mkt) lets Scout replace Orbit's mixed
graph with an additive graph when the latter has a higher estimated saving.
Pivot then considers changes to Scout's selection. The audit records 16
links for all three, with two channels for Orbit and four for Scout and
Pivot. The [program search](src/finalists.mkt) logged the following
lengths for the winning settings.

| Solver | Setting | Initial | After link checks | After rewriting |
| --- | ---: | ---: | ---: | ---: |
| Orbit | 7 | 317 | 317 | 297 |
| Scout and Pivot | 5 | 327 | 327 | 306 |

Orbit's winning program already led by ten instructions before rewriting.
Rewriting narrowed that lead by one. The graph comparison missed the
shorter program despite equal link counts and search budgets. The logs
do not identify the exact operands or prove which change caused the loss.
The eight independent controls reported zero graph channels and used the
same fallback. Equal results on these cases leave other fallback paths open.

## Replay from a repository or review archive

Run the following block in a POSIX shell at a source root containing this
study. It needs a C11 compiler and the Makoto seed. Set `MAKOTO_SEED` to an
absolute executable path to reuse a pinned seed. Otherwise the block uses
the local toolchain or archived selfhost snapshot. For an independent
replay, set `ELF_CHECKER` to the absolute path of the edition 23
`target/elf-calculator` executable. The default runs the current build's
checker. The original runs were concurrent. The block runs them in sequence
and compares lengths only. It leaves the logs and programs in a private
temporary directory.

```sh
set -eu
umask 077
root=$PWD
src=$root/examples/learn-elf-calculator/validation
work=$(mktemp -d)
echo "$work"
tools=toolchain
if [ -f "$root/selfhost/seed.c.gz" ]; then tools=selfhost; fi
seed=${MAKOTO_SEED:-$root/target/$tools/makoto-seed}
if [ ! -x "$seed" ] && [ -z "${MAKOTO_SEED:-}" ]; then
    if [ "$tools" = selfhost ]; then
        seed=$work/makoto-seed
        gzip -dc selfhost/seed.c.gz > "$work/seed.c"
        test "$(shasum -a 256 < "$work/seed.c" | cut -d' ' -f1)" = "$(cat selfhost/seed.sha256)"
        cc -std=c11 -O2 -Werror=return-type "$work/seed.c" -o "$seed"
    else
        PATH=/usr/bin:/bin sh toolchain/bootstrap.sh --snapshot
    fi
fi
test -x "$seed"
MAKOTO_SEED="$seed" sh examples/learn-prizes/build.sh elf-calculator "$work/study"
checker=${ELF_CHECKER:-$work/study}
test -x "$checker"
cd "$work"
build_pair() {
    cc -std=c11 -O2 -fwrapv -fno-strict-aliasing "$1.c" -o "$1"
    cc -std=c11 -O2 -fwrapv -fno-strict-aliasing -DMAKOTO_TEST "$1.c" -o "$1-tests"
    "./$1-tests"
}
"$seed" < "$src/fresh.mkt" > fresh.c
build_pair fresh
./fresh > input.csv
echo '05e949bc6cf6130f1c7eab66de2749d3dfb0b92ad6d1894246cea44699f10cfa  input.csv' | shasum -a 256 -c -
cp "$src/fresh-stats.mkt" framed.mkt
for mode in pivot scout orbit; do
    ./study "--audit-$mode" input.csv "$mode.csv" > "$mode.txt"
    "$checker" --check-example input.csv "$mode.csv" > "$mode.replay"
    tail -1 "$mode.txt" | cmp - "$mode.replay"
    printf 'fn %s() -> [usize;96] { [' "$mode" >> framed.mkt
    grep '^row,' "$mode.txt" | cut -d, -f2,7 | paste -sd, - |
        sed 's/^1,/1usize,/' >> framed.mkt
    printf '] }\n' >> framed.mkt
done
"$seed" < framed.mkt > stats.c
build_pair stats
./stats > result.txt
cat result.txt
grep -qx 'all,12497,12497,12540,0,48,0,8,39,1' result.txt
cmp pivot.csv scout.csv
```
