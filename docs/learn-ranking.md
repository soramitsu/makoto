# Benchmarking learned expression ranking

The [follow-up comparison](learn-adaptive.md) adds adaptive scheduling,
generated counterexamples and wider inputs. The Makoto study also
runs nine more tasks and a third ranking. The results here use its
original twelve tasks and the size and learned rows.

Use [`--induce --ranking learned`](learn.md#induce-an-expression-from-whole-values)
to try common typed operators earlier. On 12 held-out compositions it
reduced search work by **64%** at the normal limit. Under a smaller limit
it solved **11 of 12** tasks, one more than size ordering. Size ordering
remains the default. It used less work on all four guarded tasks, and
both rankings published the same 13 of 16 functions in a separate CLI test.

## What the ranking learns

The [training corpus](../crates/makoto-learn/src/induction/costs.rs)
uses pairs of observations and answers for single operations at widths
8, 16, 32 and 64. It includes wrapping addition, subtraction and
multiplication, AND, OR, XOR, complement, two shifts with u32 counts,
selection by a Boolean and six casts between adjacent widths. The original
size search solves all 46 tasks once per process when the built-in table
is requested. Only live instructions from the resulting programs count.
The held-out teachers, source names, field indices and literal values
never enter this table.

For an operator taking one width and returning another, let `n` count
occurrences of that typed operator and `m` be the largest count in the
corpus. The ranking assigns the following positive integer cost.

```text
min(4, 1 + ceil(log2((m + 1) / (n + 1))))
```

The built-in corpus gives each of 46 typed operators one occurrence.
They cost one and unseen operators cost two. For example, a wrapping
byte sum costs one at the root and a checked byte sum costs two. Fields
and constants always cost one. Rust callers can fit a different table
using `induction::Costs::train(&programs)` and pass
`induction::Ranking::Learned(&costs)` to `induction::learn_with`.
The latter accepts a work limit and records `induction::Stats` even on
failure. The built-in table in these runs had digest
`sha256:e832640874d64468d890f18cde9ee2488f242d021b48c94bd3de46a38c955bec`.

The [enumerator](../crates/makoto-learn/src/induction/search.rs) visits
layers of increasing total cost. At equal total cost it visits cheaper
root operations first, preserving the previous traversal within a group.
The shortcut for finishing with a conditional can return as soon as both
arms match their branches, so the result need not have minimum cost.
Typed equivalence, fault handling and validation on all observations
are unchanged. Work charges cover candidate evaluation on each witness,
operand scans, conditional matching and layer traversal. Class counts
measure retained representatives. Process memory was not measured.

A learned search can use three quarters of the work budget before
switching to size order. A class storage limit can trigger the switch
earlier. The retry keeps the current witnesses and all remaining work,
including the reserved quarter. It uses the same teacher answer tape.
The budget is shared across refinements and retries, so a badly matched
ranking can still miss a solution that size ordering finds.

## Equal-budget search

The [Makoto study](../toolchain/learn/induction/study.mkt) builds its
[operator table](../toolchain/learn/induction/corpus.mkt) from 46 separate
size-ordered fits. It fits each composition from 64 deterministic rows
and checks that all three rankings issue the same sequence of interventions, including
on failed searches. For two byte inputs the test grid covers the entire
domain. For three bytes it sweeps the final byte at 16 values of each
of the first two. For a u16 and a u8 it uses the same 16 levels for
each byte of the u16. All rows seen during training or interventions
are removed from these grids before scoring.

| Work limit per task | Order | Solved | Exact on unseen inputs of solved tasks | Candidates | Peak classes | Total work | Fit time |
| ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 65,536 | Size | 10/12 | 654,828/654,828 | 68,965 | 2,199 | 249,072 | 11.76 ms |
| 65,536 | Learned | 11/12 | 720,359/720,359 | 28,607 | 1,231 | 123,454 | 4.98 ms |
| 16,777,216 | Size | 12/12 | 785,891/785,891 | 379,548 | 68,526 | 16,800,183 | 181.28 ms |
| 16,777,216 | Learned | 12/12 | 785,891/785,891 | 107,657 | 16,323 | 5,992,824 | 64.30 ms |

Both orders used 62 additional teacher queries per suite. At the small
limit only learned ranking solved masked XOR, and neither solved bit
blending. That failed learned search used the one retry. At full budget
the number of attempts fell from 36 to 29 without a retry. Work,
candidates and time include failures. Peak classes is the maximum over
all attempts.

| Composition | Size work | Learned work |
| --- | ---: | ---: |
| Saturating subtraction | 1,385 | 2,798 |
| Absolute difference | 1,629 | 2,946 |
| Division or zero | 2,692 | 6,706 |
| Remainder or input | 2,694 | 6,708 |
| Wrapping multiply-add | 49,946 | 9,038 |
| Halve a wrapped sum | 21,165 | 2,542 |
| Clear masked bits | 9,147 | 796 |
| Masked XOR | 71,602 | 15,223 |
| Bit blend | 16,610,579 | 5,934,906 |
| Widening sum | 16,607 | 7,178 |
| Widening product | 6,482 | 3,336 |
| Narrowing sum | 6,255 | 647 |

Bit blending dominates both totals. Excluding it, work still fell from
189,604 to 57,918. The first four rows show the cost of delaying
comparisons, checked operations, division and remainder.

The times above sum per-task medians of three interleaved fits, alternating
which order runs first. They include interventions and exclude the one-time
cost table construction, test grids, emission and verification. Measurements
used release code on a shared Apple M2 Ultra running macOS with Rust 1.95.
The deterministic counts are more reproducible than the timings.

## End-to-end CLI comparison

The [CLI benchmark](../examples/learn-general/induction_ranking.py)
creates 16 packages with two byte inputs. Each fit gets 128 generated
observations, zero error tolerance and the same validation panels of
4,096 random and 512 boundary inputs. It runs the original compiler and
the two current orderings three times each, rotating the order with the
evidence cache off. Timing includes process startup, training the built-in
table when requested, fitting, validation, source generation and proof
replay, or time to rejection. The other four learners run once each
with their own budgets.

Each published package must replay its declared contract with zero
assumptions. The synthetic contract only constrains the origin. Outside
the timer the benchmark compiles each distinct generated source to C,
builds it with Clang and evaluates all 65,536 pairs. It checks the teacher
against an independent Python function and compares the generated result
to the teacher. This separate test establishes agreement over each finite
grid. It does not extend to an arbitrary future teacher.

| Learner | Published and exact | Where it succeeded |
| --- | ---: | --- |
| Previous `--induce` | 13/16 | All except `weave`, `xor_product`, `xor_half` |
| `--induce --ranking size` | 13/16 | Same 13 |
| `--induce --ranking learned` | 13/16 | Same 13 |
| `--learn-representation` | 4/16 | `mask`, `half`, `wide`, `mean` |
| `--discover` | 2/16 | `mask`, `swap` |
| `--architecture bit-tree` | 2/16 | `mask`, `swap` |
| `--learn-memory` | 1/16 | `mask` |

All 48 published results, representing 23 distinct output packages,
matched their teachers on every input. The two current rankings used 68 additional
queries each across all 16 teachers. The previous compiler and current
size order agreed on generated source, instructions and refinement traces
for every success. Learned ranking changed the programs for `half`,
`distance`, `wide` and `mean`. Both rankings produced 75 instructions
in total across the 13 programs.

| Cases | Ranking | Candidates | Peak classes | Work | Sum of median CLI times |
| --- | --- | ---: | ---: | ---: | ---: |
| 13 published | Size | 1,617,546 | 32,882 | 12,632,962 | 1.242 s |
| 13 published | Learned | 394,733 | 11,045 | 3,947,521 | 0.898 s |
| All 16 | Size | 6,648,483 | 108,710 | 62,964,599 | 3.915 s |
| All 16 | Learned | 2,797,918 | 45,552 | 54,279,165 | 2.235 s |

On the 13 published tasks the learned order examined **75.6% fewer
candidates**. It used more work on `distance`, `ratio`, `remainder`,
`carry` and `minimum`. The other three teachers exhausted both budgets,
including the size retry in learned mode. The previous compiler took
1.226 s on the 13 successes and 3.696 s on all 16. These times measure
the learning command. They say nothing about the runtime speed of the
resulting code.

The other learners provide coverage comparisons on these expressions.
They have different search and query limits. Discovery lacked parent
assignment coverage on 14 cases. Representation and memory rejected
12 and 15 respectively during fitting or emission. Native proof search
left open obligations for twelve bit-tree candidates. Two others failed
validation. The initial
five-second process limit expired for ten bit-tree and two memory runs.
All twelve finished with the reported rejections when rerun with 30 seconds.

## Reproduction

Run the [standalone check](../toolchain/learn/induction/check.sh) with the
[bootstrapped seed](../toolchain/README.md#start-without-rust). It runs
the module tests and compares all twelve deterministic CSV columns with
the [reference rows](../toolchain/learn/induction/expected.csv).
The last column measures the median of three rotated fits in nanoseconds.
The historical timings above belong to the earlier build.

```sh
sh toolchain/learn/induction/check.sh target/toolchain/makoto-seed > search.csv
```

For the separate CLI comparison, point `bin` at the directory containing
the release builds of Kamotsu and Makotoc. Use Python 3 and Clang.
The optional `--baseline` argument takes a separate Kamotsu binary built
before this change. Omit it to run the comparison with the current binary
alone. The measured previous build had fingerprint prefix `b87f111b`,
and the ranked build had prefix `57cee1c8`.

```sh
python3 -B examples/learn-general/induction_ranking.py \
  --kamotsu "$bin/kamotsu" --makotoc "$bin/makotoc" \
  --trials 3 --timeout 30 --report ranking.json
```

For a contract that specifies the answer for all inputs, the
[photometry package](../examples/learn-general/src/contrast.spec.mkt)
defines both branches of absolute difference. Size order selected checked
subtractions. Learned order selected wrapping subtractions under the same
guard. Both passed independent verification in an unreviewed local
rehearsal with Lean outside the tool path. The packages replayed 110 and
108 obligations respectively with zero assumptions, and locked rebuilds
reproduced each artifact, Ofuda and lock byte for byte. From the repository
root, use the same executable throughout.

```sh
out="$(mktemp -d)"
bin="${CARGO_TARGET_DIR:-target}/release"
for order in size learned; do
  pkg="$out/$order"
  "$bin/kamotsu" --package examples/learn-general learn \
    --item contrast::distance --as contrast::preview \
    --induce --ranking "$order" --samples 128 --max-error 0 --out "$pkg"
  "$bin/kamotsu" --package "$pkg" build --release --unreviewed
  artifact="$pkg/target/release/photometry"
  "$bin/kamotsu" --package "$pkg" verify "$artifact.ofuda" "$artifact" --unreviewed
  "$bin/kamotsu" --package "$pkg" build --release --locked --unreviewed
done
```
