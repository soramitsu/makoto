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
  In each process the [loader](load.c) calls three independent
  [Makoto timing libraries](../bend8/isolate.mkt).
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

## Historical path replay

Run the following commands in `examples/learn-minimize/scaling`. The
[history launcher](../historical.sh) selects [Makoto search policies](../../../../selfhost/learn/minimize.mkt)
by name. For path comparisons and isolated timings, use a C11 compiler
and the self-hosted seed. The default is `target/selfhost/makoto-seed`
under the repository root. Build it with
`PATH=/usr/bin:/bin sh selfhost/bootstrap.sh --snapshot` from that root,
or set `MAKOTO_SEED` to an existing executable's absolute path.

| `--study` | `--previous` | Reference problems |
| --- | --- | ---: |
| reconsider | crossing | 5,800 |
| range14 | reconsider | 6,200 |
| horizon5 | range14 | 6,600 |
| trough7 | horizon5 | 7,000 |
| bend8 | trough7 | 7,800 |
| ridge6 | bend8 | 8,200 |

By default [the path driver](../reconsider_paths.sh) measures the
previous policy on COCO. Use Python 3.12 with the
[pinned dependencies](../requirements.txt), development headers,
embedding library and a C++17 compiler. Activate the environment or
set `PYTHON` to its interpreter. To reuse measured costs, add
`--cache DIR` to the path command. The directory must contain a
little-endian binary64 NumPy vector named `D_I.npy` for each dimension
`D` and instance `I`, with 1,024 entries for 320D or 2,048 for 640D.

```sh
work=$(mktemp -d)
./reconsider_paths.sh --study ridge6 --previous bend8 --out "$work/paths.csv"
gzip -dc ridge6/paths.csv.gz | cmp - "$work/paths.csv"
```

For a shorter regression, run `sh studies/history-check.sh` to check all
41,600 reference rows and job keys, the two timing archives, all six
load orders and a synthetic cache. Add `--live` to measure every archived
change and two unchanged cases per study on COCO. For one study, add
`--check-sample` to the path command. The sample output must match the
corresponding archive rows byte for byte.

The [seed reader](../reconsider/traces.mkt) checks the first and best
costs, five checkpoints and three hit counts before replay. It expects
the standard one-dimensional `numpy.save` header. It reads only the
requested vectors and rejects truncated or oversized entries. The
comparator rejects nonfinite costs, costs outside the supported Q48
range and bytes after the stream terminator.

The [comparator](../reconsider/path.mkt) gives the two policies the same
cost history while they propose identical inputs. It records the first
differing call, or zero for a complete match. Only the previous policy
continues to receive recorded costs after a difference. The changed
path needs a live evaluation to compare objective values.

### Integer proposal checks

The [input checker](../check_inputs.mkt) compares two independent search
histories. It covers 19 dimensions, mixed spans, single-word boundaries
and full-width integers. It checks the coordinates and call counts before
accepting the pair. The ten recorded cost streams are common controls.
Run from the scaling directory with the COCO environment above.

```sh
for previous in sweep twins ninth fourlate crossing reconsider range14 horizon5 trough7 bend8
do
    ./overhead.sh --previous "$previous" --check-inputs
done
./overhead.sh --previous ridge6 --check-inputs --movable 288
sh studies/early-check.sh
sh studies/early-check.sh --pre-sweep
```

Each run compares the named policy to its immediate successor. The first
ten runs should report 869,120 identical proposals each. The last pair
compares Ridge6 to regional search, which changes the policy below 288
movable axes. With the cutoff, 721,920 proposals should agree.

[The early studies check](early-check.sh) exercises 11 cases where two
adjacent policies deliberately diverge. The `--pre-sweep` run adds 43
cases from Continuation through Sweep. Each run verifies both versions' costs
and progress against the published observations and checks the first
differing Q48 input against both live coordinate matrices.

Use `./overhead.sh --previous POLICY --prepare DIR` to save the ten
recorded streams in `DIR/costs.bin`. This preparation writes only the
measurements. The timing libraries are built separately from Makoto.

### Paired timings

Run from `examples/learn-minimize/scaling` with the self-hosted seed.
The default test runs offline. Live runs need the pinned COCO environment
described above. Use new paths for every CSV.

```sh
sh overhead/test.sh
sh overhead/test.sh --live
work=$(mktemp -d)
./overhead.sh --previous bend8 --current ridge6 --short-batches --out "$work/normal.csv"
./overhead.sh --previous bend8 --current ridge6 --short-batches --reverse-layout --out "$work/swap.csv"
```

The [pairs](../overhead/pairs.txt) include all 20 consecutive comparisons
from Blended through Ridge6 and the earlier baselines and diagnostic
builds used by individual studies. Omit `--current` to select the successor
of an ordinary policy. The first three policies, Blended, Retraced and
Wide, implement the short Q48 workload only. They share Continuation's
ten recorded cost streams. Blended and Retraced use a deterministic
key table with full coordinate comparisons. The timing layouts model
the historical choices in Makoto, including the opening keys, permutation
cache, projection arithmetic and table growth. Archived Rust timings
describe the original binaries. Compare new times within the same build.

The [timer](../overhead/measure.mkt) calls two [independent searches](../overhead/slot.mkt).
Each has its own axis cache. Before timing it checks all coordinates and
both words of every cost at 64, 128 and 256 calls against the prefix of a
full run. The live test performs these checks on all pairs and all five
dimension patterns without timing. A separate check uses the ordinary
Makoto solver as the reference for the specialized timing path.

Each timed cell runs 2,400 searches per version. The first slot alternates
between batches. `--reverse-layout` exchanges the compiled slots and
CSV headings. `--single-unit` requires a C compiler and linker with LTO
support. Choose at most one dimension option.

| Option | Sizes per batch cycle | Offset from 320 or 640 |
| --- | ---: | --- |
| Default | 5 | 0 |
| `--vary-dimensions` | 5 | 0 through 4 |
| `--collide-dimensions` | 5 | 0 through 24 by 6 |
| `--evict-dimensions` | 10 | 0 through 54 by 6 |
| `--overflow-dimensions` | 20 | 0 through 114 by 6 |

Short batches use one cycle. The default uses ten. The [packer](../overhead/src/main.mkt)
checks the workload, dimension, budget, repetition, run count and positive
times on every row before creating the output.

### Timing searches with a cost ceiling

[The target launcher](../target_time.sh) uses a pair of named policies for
each study from Plateau through Ridge6. The current policy defaults to
the study name. Each solver receives the same Q48 ceiling. Its [Makoto
callback](../coco/solver.mkt) returns a positive evaluation count for a
hit and a negative count for an exhausted budget. A hit on the last call
counts as a hit. Zero signals failure. The [measurement reader](../timing/src/main.mkt)
checks both counts against the independently recorded first hits before
publishing a CSV.

Run the following from the scaling directory. The offline test replays
98 schedules and all 32 archived reports. The live check adds a warmup
and two measured pairs per case using the pinned COCO environment. For
Ridge6 it uses the 640-call archive with uninterrupted alternation.

```sh
sh timing/check.sh
sh timing/check.sh --live
work=$(mktemp -d)
cp plateau/replay320.csv.gz plateau/replay640.csv.gz "$work/"
sh target_time.sh --study plateau --previous stalls --pairs 2 --out "$work/target.csv"
sh target_time.sh --study plateau --pairs 2 --archive "$work/target.csv"
```

The replay tables must be beside the measured or archived CSV. A plain
CSV takes precedence over the corresponding gzip file. A fresh run
measures the Makoto solver and the callback host on the current machine.

### Isolated timings

These commands collect COCO costs and build one library per policy.
The [timing driver](layout.sh) checks the execution orders and elapsed
times. Each library warms up once and times five 640D searches per call,
each with a budget of 256. The layout check starts a fresh process for
each of the six library load orders. Use a new output file or directory
so the run preserves existing measurements.

```sh
work=$(mktemp -d)
./bend8_isolate.sh --prior horizon5 --previous trough7 --out "$work/bend8.csv"
./bend8_isolate.sh --prior horizon5 --previous bend8 --out "$work/ridge6.csv"
./ridge6_layout.sh --prior horizon5 --previous bend8 --out "$work"
```

The first command compares Horizon5, Trough7 and Bend8. The last two
compare Horizon5, Bend8 and Ridge6. The layout files are `load-1.csv`
through `load-6.csv`. Compare timing samples within a matched run.
The archived timing values describe the original binaries and host.

## Live measurements

Install the [pinned dependencies](../requirements.txt) in a Python 3.12
environment with the matching development headers and embedding library.
The full legacy test suite still uses Rust, a C++17 compiler and a C compiler.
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
