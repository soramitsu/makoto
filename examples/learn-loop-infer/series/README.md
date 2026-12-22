# Learning a polynomial from a difference table

The [source analyzer](../README.md#try-it) recognizes two loops and emits
the invariants needed to verify them. Both use the [Newton basis](../../learn-newton/README.md).
Entry `k` in the initial row multiplies the binomial coefficient `C(n,k)`.
For example, the row `[3, -2, 4, 0, 0, 0, 0, 1]` represents
`3 - 2n + 4 C(n,2) + C(n,7)`.

| Unannotated source | Checked output | Guarantee on success |
| --- | --- | --- |
| [Runtime row](inputs/project.mkt.in) | [project::shift](src/project.mkt) | Every entry equals its corresponding forward difference after the requested steps. |
| [Literal row](inputs/seventh.mkt.in) | [seventh::forecast](src/seventh.mkt) | The returned value equals the polynomial at the requested count. |

The runtime version updates entries from low to high. At each inner
loop step the prefix holds values for time `t + 1` and the suffix still
holds values for time `t`. This keeps both operands of the next addition
at the same time. The invariant quantifies over the caller's entire
slice, so the proof applies to any nonempty row length.

## From observations to unseen inputs

[reuse::learn](src/reuse.mkt) takes a teacher's starting value, its
increment coefficients, consecutive observations starting at step zero,
a target count and two mutable buffers. Each buffer needs exactly
`delta.len() + 1` entries and the observations must cover at least that
many steps including zero. For the seventh-degree example use

```text
base     = 3
delta    = [-2, 4, 0, 0, 0, 0, 1]
samples  = [3, 1, 3, 9, 19, 33, 51, 74]
count    = 8
result   = Some(107)
```

`basis::discover` fits the table, checks the initial value and every
increment coefficient against the teacher, and replays the samples.
`reuse::learn` then executes the generated runtime loop. The proof joins
the row invariant to the teacher's accumulated value for any requested
count, including counts outside the samples. Matching samples alone
would leave many possible extrapolations.

For repeated scalar queries, keep the fitted row immutable and use
`basis::scalar` with separate scratch space. It skips orders above the
count and drops trailing zeros. [reuse::agree](src/reuse.spec.mkt)
proves that when both runs produce a value the first entry of the
shifted row matches that scalar. It returns `None` if either fails.

## Bounds and failure modes

- The runtime row has no fixed degree cap. Available memory and checked
  `i128` arithmetic limit execution. `project::shift` returns `false` on
  an empty row or overflow. A failure can leave the row partially
  updated. Treat the buffers as scratch on a failed fit or evaluation.
- These are conditional correctness proofs. The scalar evaluator can
  succeed when a high-order difference that it skips would overflow
  in the full loop. The proofs make no promise of identical failures.
- The CLI accepts at most 16 KiB of source. This limits literal table
  size, while the runtime slice length is independent of source size.
  `discover::degree` reports the last nonzero signed decimal coefficient's
  index for a recognized literal table. Runtime tables, all-zero literals
  and unsupported sources give `None`. The [source grammar](../README.md#supported-input)
  handles higher orders through these two table forms. Explicit repeated
  powers of the loop counter are limited to cubic increments.

## Reproduce the checks and native measurements

The [full walkthrough](../README.md#try-it) regenerates both sources
and compares their bytes. To run only the checked-in examples and their
[benchmark](bench/src/main.mkt), start at the repository root with
Makoto 0.2 on your path.

```sh
set -e
out="$(mktemp -d)"
for part in learn-newton learn-loop-infer/series learn-loop-infer/series/bench; do
    mkdir -p "$out/$part"
    cp -R "examples/$part/Kamotsu.toml" "examples/$part/src" "$out/$part/"
done
series="$out/learn-loop-infer/series"
kamotsu --package "$series" check
kamotsu --package "$series" proof-coverage --report "$out/coverage.json"
kamotsu --package "$series" test --native
kamotsu --package "$series/bench" build --release --native-proofs --unreviewed
printf '%s\n' '[capabilities]' 'allow = ["io", "time"]' > "$out/timing.toml"
bin="$series/bench/target/release/seriesbench"
kamotsu --package "$series/bench" verify --policy "$out/timing.toml" --unreviewed "$bin.ofuda" "$bin"
kamotsu --package "$series/bench" build --release --locked --native-proofs --unreviewed
"$bin" > "$out/series.txt"
"$bin" > "$out/repeat.txt"
cat "$out/series.txt" "$out/repeat.txt"
```

Locally, all 550 proof goals replayed and all 51 tests and examples
including dependencies agreed between native execution and the
interpreter. The benchmark release replayed 636 goals. The locked
rebuild produced an identical executable.

Each invocation runs 16 pairs per case and alternates which path goes
first. Both halves use the same changing counts and compare rolling
checksums. Before timing, the driver checks all four counts against
a separate multiplicative formula for the binomial coefficient. Scratch
storage is allocated before starting the clock.

| Baseline | Counts | Calls per half | Median baseline / scalar | Scalar wins |
| --- | --- | ---: | ---: | ---: |
| Literal degree 7 | 29–32 | 65,536 | 0.23× | 5/32 |
| Refit and shift degree 7 | 29–32 | 65,536 | 0.88× | 11/32 |
| Copy and shift degree 7 | 29–32 | 65,536 | 0.66× | 11/32 |
| Copy and shift degree 96 | 29–32 | 32,768 | 33.39× | 32/32 |
| Copy and shift degree 96 | 96–99 | 2,048 | 1.49× | 23/32 |

These are medians of paired `generated_ms / optimized_ms` ratios from
two macOS Arm64 release runs on a busy machine. The scalar path always
starts with a fitted row. The refit row includes discovery in the
baseline only. The largest gain occurred when order 96 could be skipped,
leaving only orders zero through two. For the small fixed row the
literal evaluator was faster. Timing varied across runs, so measure
representative counts and coefficient patterns before choosing a path.
