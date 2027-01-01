# Private function lookup index

[The patch](compiler.patch) adds a bounded name index to the Makoto
compiler. It applies only to a fresh copy of [the source](../../src).
The build checks the original frame against [the qualification
record](../../seed.qualification) and the staged frame against a local
development digest. This experiment has no source qualification and
installs nothing.

## Run from the repository root

Use a current Makoto seed, a C11 compiler, `patch` and `/usr/bin/time`.

```sh
study=toolchain/maintainer/function-index
work=$(mktemp -d "$PWD/target/function-index.XXXXXXXX")
export TMPDIR="$work"
seed=${MAKOTO_SEED:-"$PWD/target/toolchain/makoto-seed"}
sh "$study/build.sh" "$seed" "$work/dev" check
sh "$study/bench.sh" "$work/dev"
sh "$study/bench.sh" "$work/dev" self
for suite in qualified-example qualified-assert qualified qualified-table methods local-shadow; do
    sh "toolchain/$suite-test.sh" "$work/dev/compiler" "$work/dev/checked"
done
```

The default build produces only the private compiler. Pass `sources` to
inspect the two frames without compiling. The `check` mode also builds
a baseline with identical flags and a checked variant for the existing
record, section, import and qualified header tests. [The differential
tests](test.sh) compare C, stderr and exit status, including partial
output for nine refusals. They compile and run the generated call trees,
capacity cases, a deliberate collision, overlapping metadata and a
[three-module program](scopes.mkt) with a companion import.

[The benchmark](bench.sh) times translation only. Each pair uses the
same input and must return zero, write identical C and have empty stderr.
The `self` run uses the original compiler frame for both tools. It also
checks that the private compiler rebuilds its own C and executable bytes.

## Catalog layout

The original header gives the first companion slot `n`, or the end of
the implementation offsets. If space permits, `index_records` shifts
the type pairs to higher slots, copying the last pair first to handle
overlap. This makes room for `n` bucket heads
and `n` links immediately after all declaration and marker offsets.
The type footer points to the relocated pairs. A word remains available
for the optional `#io01` flag. No array grows.

Link zero tags the layout. Unused links have the same tag. Each head
and active link stores 50,000,000 plus a catalog slot, outside every
source offset and type tag. A link to
`n` ends a chain. Reverse insertion of implementation functions skips
markers and leaves each chain in ascending declaration order.
`indexed_section` searches the original sorted offsets.
`find_fn` hashes the member of a qualified call and retains the full
token, module and import checks in the original selection loop.
Collisions can still require a linear scan. A catalog without this layout
keeps the previous lookup path, including the lexical fallback when the
declarations themselves overflow.

## Measurements

On macOS arm64 with Apple clang 21.0.0, both timed tools used
`cc -std=c11 -Werror=return-type -O2`. The checked compiler used
`-O0` for correctness tests only. The 1,946,981-byte original frame
(`297a8a21…`) reproduced the unpacked snapshot (`5db78503…`) in all
six translations. The private frame (`f1ec8ea7…`) reproduced both
its 9,381,959-byte C output (`4c4aef2a…`) and the 1,830,024-byte
compiler executable (`c73ef36a…`).

Each row gives three raw times in seconds and the median retired
instruction count from `/usr/bin/time -lp`. CPU sums user and system
time at the reported precision. Under heavy contention the one-minute
load average exceeded 400. The self translations ran in two overlapping
groups of three, one per compiler. The script runs pairs sequentially
and reverses the second pair. Wall times are included for context.

| Input | Compiler | CPU seconds | Wall seconds | Median instructions | Change |
| --- | --- | --- | --- | ---: | ---: |
| self | baseline | 10.46 / 10.63 / 10.52 | 156.50 / 160.10 / 157.17 | 137,724,330,370 | — |
| self | indexed | 9.30 / 9.42 / 9.46 | 123.24 / 126.86 / 126.76 | 127,461,894,347 | -7.45% |
| prefix | baseline | 0.25 / 0.27 / 0.24 | 3.73 / 3.96 / 3.67 | 4,026,574,364 | — |
| prefix | indexed | 0.07 / 0.08 / 0.07 | 0.94 / 0.74 / 0.63 | 1,073,372,233 | -73.34% |
| mixed | baseline | 0.09 / 0.09 / 0.10 | 0.98 / 0.72 / 0.45 | 1,436,928,164 | — |
| mixed | indexed | 0.07 / 0.07 / 0.08 | 0.74 / 0.71 / 0.24 | 1,036,406,602 | -27.87% |
| fits | baseline | 0.15 / 0.17 / 0.16 | 1.22 / 1.66 / 2.10 | 2,559,133,283 | — |
| fits | indexed | 0.07 / 0.07 / 0.07 | 0.64 / 0.54 / 0.52 | 1,073,186,876 | -58.06% |
| over | baseline | 0.15 / 0.16 / 0.17 | 1.76 / 1.90 / 2.26 | 2,561,513,504 | — |
| over | indexed | 0.16 / 0.16 / 0.17 | 1.94 / 2.03 / 2.22 | 2,595,170,483 | 1.31% |
| integrity | baseline | 0.07 / 0.07 / 0.07 | 0.75 / 0.88 / 0.96 | 1,004,360,943 | — |
| integrity | indexed | 0.07 / 0.07 / 0.07 | 0.66 / 0.92 / 0.65 | 1,003,300,773 | -0.11% |
| scopes | baseline | 0.00 / 0.00 / 0.00 | 0.05 / 0.05 / 0.02 | 87,291,920 | — |
| scopes | indexed | 0.00 / 0.00 / 0.00 | 0.01 / 0.03 / 0.03 | 87,964,827 | 0.77% |

[The generator](workload.mkt) produces 2,048 reachable functions with
one or eight prefixes. The exact-fit case uses all 16,384 catalog words
including the legacy flag. One more helper selects the linear path,
which used 1.31% more instructions and had the same median CPU time.
The integrity tool and the small scope fixture showed little change.
The self translation used 7.45% fewer instructions and reduced median
CPU time from 10.52 to 9.42 seconds.
