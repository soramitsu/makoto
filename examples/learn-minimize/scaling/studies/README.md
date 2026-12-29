# Replaying an optimizer study

Run these commands in `examples/learn-minimize/scaling` with a current
`kamotsu` and `makotoc` on PATH. The archive commands use Bash, gzip,
shasum and standard command-line tools. They work without Python, COCO
or Lean. Set `KAMOTSU` to select a particular compiler installation.

```sh
./study.sh --help
./study.sh wide --pilot wide/unconditional.csv.gz
./study.sh ridge6
./study.sh ridge6 /path/to/fresh/results
./test_scaling.sh
```

The first argument selects one of the 19 [studies](cohorts.txt).
The optional directory supplies the CSVs for that study. Plain CSV
takes precedence over gzip. The earlier studies used to construct its
baseline come from this checkout. Use the corresponding study's
`reproduce.sh` or reproduction instructions to restore its solver sources.
For example, `./study.sh ridge6 --replay /path/to/previous/src` also
requires the **ridge6** optimizer as the current solver in that tree.

## How the comparisons work

* [The study reader](src/main.mkt) and [trial decoder](../summary/src/trial.mkt)
  read the same signed costs, checkpoint gaps, hit calls and times as
  `summarize.sh` and `compare.sh`. The report gives one observation per
  problem, with separate measurements for repeated runs. Misses are
  charged at the relevant cap. Primary comparisons reject delayed hits,
  worse checkpoints, early stops and inconsistent incumbent counts.
  Pilots retain regressions for inspection.
* `--reference` writes the previous cohort for the six path-based
  studies. Each generation replaces the affected trials, resets old
  prefix counts and appends its new samples. The reader checks the
  path order, budget, digest spelling and first-change records.
  `--changes` writes both versions of each selected replay, including
  longer observations where required. Both commands write CSV only.
* Timing tables group observations by batch, including the rejected
  pilot runs. The [comparison package](../compare/src/main.mkt) reports
  matched durations. For each dimension the control table reports when
  half of **all** problems reached 50% closure. Solvers with too few hits
  have no halfway time. The [target reader](../timing/src/main.mkt)
  verifies the stopping threshold and signed return count before the
  study computes pooled and per-case ratios. The isolated timing runs
  use all six permutations with the same seed for every library layout.
  The [loader](load.c) invokes the Rust clock in separate processes.
  The [standard statistics module](../../../../std/statistics.spec.mkt)
  provides in-place sorting, binary64 medians and the rank for a central
  95% sign-test interval. A sample of fewer than six observations has
  no such finite interval.
* [The input list](inputs.txt) names every batch, including the optional
  wide pilot. [The transport](pack.sh) decompresses files and sorts
  unordered observations. It checks the [study digests](checksums.txt)
  over batch names, headers and deterministic CSV fields. The six
  [reference digests](references.txt) also bind the predecessor rows
  in traversal order. Wall times may vary. A new solver, a changed
  decimal spelling or a different case selection can fail the historical
  check. Use `compare.sh` for exploratory comparisons on other inputs.

The digest pins protect the archived measurements independently of the
computed report. Inspect a candidate input projection with
`bash studies/pack.sh ridge6 ridge6 "$(mktemp -d)"`. The last argument
is a **scratch directory** for the uncompressed CSVs and `ledger`.
Only update the checked-in pins after reviewing the input differences.
[The regression fixtures](expected.txt) contain selected lines from the
original reports. Only the tests read them.

## Live measurements

Install the [pinned dependencies](../requirements.txt) in a Python 3.12
environment with the matching development headers and embedding library.
The live commands also need Rust, a C++17 compiler and a C compiler.
Activate the environment or set `PYTHON` to its interpreter. Run
`./test_scaling.sh --live` from the current checkout to include checks
of COCO domains, Q48 conversion, callbacks, caches and proposal traces.

Makoto schedules the workers, selects problems, scores observations
and reconstructs changes. The [foreign host](../coco/record.cc) embeds
CPython to call the external solver and COCO bindings. It performs
synchronous grid conversions, enforces the callback budget and records
raw observations. The library calls and clock are outside the source
proofs. Historical timings used the original callback implementation.
Compare fresh timings within a matched run.

The launchers build private packages to share the reader and formatting
modules without writing locks into the source tree. For repeated checks
the test runner sets `STUDY_DRIVER`, `COMPARE_DRIVER` and `TARGET_DRIVER`
to the matching binaries from a single checkout.
