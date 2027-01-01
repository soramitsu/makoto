# Private magnitude division experiment

[division.mkt](division.mkt) replaces only `zmag_div` in a private copy of
[the magnitude runtime](../../runtime/magnitude.mkt). No installed compiler
or package uses this variant. The seed, source proofs and qualification
records still describe the original implementation.

## Run from the repository root

Use a POSIX shell and a 64-bit C11 toolchain. The quick path builds a
seed from the digest-checked snapshot, prepares the private compiler input
and compares the standalone Makoto implementations. It skips compiling
the full development compiler.

```sh
set -eu
export PATH=/usr/bin:/bin
mkdir -p target
work=$(mktemp -d "$PWD/target/division.XXXXXXXX")
export TMPDIR="$work"
dir=toolchain/maintainer/fast-division
sh "$dir/build.sh" --snapshot "$work/quick" quick
```

For the full test and three paired measurements per workload, reuse the
seed just built or set `MAKOTO_SEED` to an existing bootstrap executable.

```sh
seed=${MAKOTO_SEED:-"$work/quick/seed"}
BENCH=1 sh "$dir/build.sh" "$seed" "$work/dev" check
```

Each build requires a new directory. Mode `sources` stops after embedding,
`compile` (default) produces `compiler`, and `check` also builds `checked`
and runs [test.sh](test.sh). To repeat tests without rebuilding compilers,
run `sh "$dir/test.sh" "$seed" "$work/dev" check`. Set `SANITIZE=1` to
instrument the local clients with ASan and UBSan. The original suites use
their own compile flags. For timings, use uninstrumented clients and
`BENCH=1` with either `quick` or `check`. [bench.sh](bench.sh) can also
rerun the binaries in the printed test directory. It uses `/usr/bin/time`
with a separate output file, collecting retired instructions on macOS.

## What changes

The divisor width ignores high zero words. Buffer checks still use the
original slice lengths and run before any early return. Inputs and outputs
must be separate and the caller must zero both outputs, as in the original.

* With one significant divisor word `d`, scan the numerator from high to
  low. For radix `B = 2^32`, the previous remainder is less than `d`, so
  `remainder * B + word < d * B < 2^64`. The quotient digit fits a word
  and the next remainder restores the bound.
* For a wider divisor, copy a smaller numerator to the remainder or return
  quotient one for equality. Otherwise the leading `m - 1` numerator words
  are below the `m`-word divisor. Copy them into the remainder and use the
  original bit loop for the remaining words. This skips exactly
  `32 * (m - 1)` leading steps on normalized inputs.
* [The existing callers](../../src/emit.mkt) still implement truncation for
  executable BigInts and Euclidean division for model integers.

[build.sh](build.sh) checks the original frame against
[seed.qualification](../../seed.qualification). It compiles
[runtime/source.mkt](../../runtime/source.mkt) with the selected seed,
reproduces the existing embedded line byte for byte, then renders the
replacement. It checks the whole development frame against a separate
digest before building the compiler. Review `original.mkt` against
`runtime/magnitude.mkt` and `original.compiler` against `src/compiler.mkt`
in the work directory. These checks identify the experiment. Promoting
it requires the normal independent bootstrap and qualification process.

## Checks and workloads

[limbs.mkt](limbs.mkt) compares all quotient and remainder words for
2,481 records, including empty, padded, equal, maximum-window and
deterministic mixed-width inputs. It checks the remainder bound and runs
separate traps for zero divisor and short outputs. [bigint.mkt](bigint.mkt)
constructs known signed quotients and remainders, checks division and
remainder by zero and prints 256 different 512-bit values using repeated
division and remainder by ten. [carry.mkt](carry.mkt) exercises Euclidean
rounding through four full quotient words and same-width comparisons
around 2^128. Success and trap comparisons require the
expected status and identical stdout and stderr. The full check runs
[magnitude-test.sh](../../magnitude-test.sh) beside the staged runtime and
[bigint-test.sh](../../bigint-test.sh) with both private compilers.

The direct measurements use the same seed for both standalone functions.
Each call varies the low numerator word and accumulates the two low result
words. The decimal measurement uses the seed and the private compiler on
the same BigInt client, including allocation and output. All four workloads
use identical C11 flags for the old and new clients. Timing excludes
compilation. Each batch runs old then new, new then old, old then new.

## Measurement on macOS ARM64

The baseline compiler input began with SHA-256 `297a8a21` and the
development input with `8d585dcb`. Apple Clang 21 compiled the ordinary
development compiler with `-O1` and the checked compiler with `-O0`.
Both sides of every benchmark used
`-std=c11 -O1 -fwrapv -fno-strict-aliasing -Werror=return-type -Werror=incompatible-pointer-types`.

The table gives raw user CPU seconds in run order and the median retired
instruction counts for whole processes. The host was heavily loaded.
A displayed `0.00` is below the timer's precision. Instruction counts
also include process startup, input and output.

| Workload | Original CPU (s) | Private CPU (s) | Original instructions | Private instructions |
| --- | --- | --- | ---: | ---: |
| 131,072 divisions of 16 words by ten | 0.82, 0.84, 0.83 | 0.00, 0.01, 0.00 | 12,772,571,508 | 85,668,501 |
| 65,536 divisions of 8 words by 16 words | 0.56, 0.56, 0.56 | 0.00, 0.00, 0.00 | 8,382,163,892 | 31,574,215 |
| 32,768 divisions of 16 words by 12 words | 0.39, 0.37, 0.37 | 0.10, 0.09, 0.10 | 5,766,664,916 | 1,746,802,141 |
| 256 decimal conversions | 0.31, 0.30, 0.30 | 0.01, 0.01, 0.01 | 3,918,487,718 | 167,153,257 |

All pairs agreed on output and exit status with empty diagnostics.
The decimal output was 39,936 bytes in each run.
