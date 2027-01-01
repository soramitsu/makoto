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

The [Makoto training corpus](../toolchain/learn/induction/corpus.mkt)
uses pairs of observations and answers for single operations at widths
8, 16, 32 and 64. It includes wrapping addition, subtraction and
multiplication, AND, OR, XOR, complement, two shifts with u32 counts,
selection by a Boolean and six casts between adjacent widths. The original
size search solves all 46 tasks when building the table.
Only live instructions from the resulting programs count.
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
and constants always cost one. To train a different table in Makoto,
call [`costs::record`](../toolchain/learn/induction/costs.mkt) once per
program and `costs::finish` once for the entire corpus. The
[retry test](../toolchain/learn/induction/retry_tests.mkt) trains on
products and exclusive OR, then fits a sum. It checks the expression,
every teacher request and the work charged to both attempts, including
an eight-unit run that exhausts the budget. Pass an empty byte vector to
`costs::canonical` to write the `induction-costs/1` table in numeric width
order and then operator spelling order. The [ranking check](../toolchain/learn/induction/study.mkt)
compares its SHA-256 digest with the published value
`sha256:e832640874d64468d890f18cde9ee2488f242d021b48c94bd3de46a38c955bec`.

The [enumerator](../toolchain/learn/induction/search.mkt) visits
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

## Supplying teacher answers

Use [`interventions::resume_size`](../toolchain/learn/induction/interventions.mkt)
for syntax-size order. Start with empty answer, query and program vectors.
On `bank::OPEN`, answer just the last row appended to the query vector.
Pass the entire query and answer history back on the next call.
The learner checks the order of the earlier requests before asking for
another label. Only `bank::FOUND` supplies a fitted program.

Use `interventions::resume_ranked` to set a work budget from 1 through
16,777,216. Mode 0 orders candidates by syntax size. Modes 1 and 2
require a trained cost table and select learned or adaptive order,
respectively. The [pilot test](../toolchain/learn/induction/pilot_tests.mkt)
gives each order 2,048 units and checks all four teacher requests.
Learned order runs out of work. The adaptive pilot chooses size order
and fits the minimum of two bytes.

All three orders in `resume_ranked` support up to 256 training rows.
Adaptive order accepts up to three fields. Size and learned orders accept up to
four fields and fit up to three with observed effects. If all four
matter, the learner returns `bank::SPACE`.
The [four-field case](../toolchain/learn/induction/field_tests.mkt)
checks that the retained fields still refer to their original positions.
The [expression writer](../toolchain/learn/induction/patches.mkt) takes
the caller's checked field expressions concatenated in that same order,
with offsets marking their boundaries. It rejects missing fields and
charges every intermediate expression against the 262,144-byte budget.
The fixed-panel [label audit](../toolchain/learn/induction/labels.mkt)
uses `interventions::resume`, which retains the original limits of 64
training rows and three fields. The [operand test](../toolchain/learn/induction/join_tests.mkt)
fits the wrapping sum of two Gray codes from 72 and 256 examples, checks
both fits over every byte pair and rejects a 257th training row.

## Checking a fit with an external teacher

Start a [checked session](../toolchain/learn/induction/checked.mkt) with
`checked::start(widths, rows, labels, output, ranking, budget, table, policy, options)`.
Supply flattened rows in training order and one label per row. Each pair
of option indices identifies the Boolean tag and the exclusive end of
its payload. An absent training payload must contain only zeroes.

Call `checked::next` with a buffer for one row. On `bank::OPEN`, pass
the teacher's label to `checked::answer` or its error to `checked::reject`.
The [record cache](../toolchain/learn/induction/ledger.mkt) normalizes
absent payloads before lookup and asks for each new record once.
Only `bank::FOUND` allows `checked::publish` to copy the checked program
into an empty instruction vector. A failed teacher call, a label outside
the output type or an unanswered request leaves the program unavailable.

| Policy | Additional checks |
| --- | --- |
| `checked::EXHAUSTIVE` | Enumerate up to 16 input bits. Reject wider inputs before asking for labels. |
| `checked::BOUNDARY` | Try up to 4,096 boundary proposals and stop. |
| `checked::AUTO` | Enumerate up to 16 bits. For wider inputs, check boundaries and relationships, then try a grid of small values if both passes agree. |
| `checked::GUIDED` | Use `checked::guided` with a checked Core image and function index. On wide inputs, cross comparison values and check the neighbors of discrepancies. |
| `checked::OPAQUE` | Use `checked::opaque` with a vocabulary and a call limit. On wide inputs, try the supplied values, shifted copies and samples across each word before filling the grid. |
| `checked::FEEDBACK` | Use `checked::feedback` with a comparison teacher. On wide inputs, sweep each word for changes in comparison order before trying opaque probes. |
| `checked::BIT` | Use `checked::bit` with a teacher that supplies a single bit on request. Search for changes in that bit and check the ordinary labels at the proposed inputs. |

The specialized constructors take the same first seven arguments
as `checked::start`, followed by `options`. For `checked::guided`, append
`image, root`. For `checked::opaque`, append `values, limit`. The vocabulary
can contain up to 64 distinct unsigned values. Each field receives only
values that fit its type. For `checked::feedback` and `checked::bit`, append just `limit`.
Interventions and checks share a default limit of 65,536 new teacher
calls. The opaque, feedback and bit limits can range from 65,536 to
131,072 inclusive. All four policies enumerate domains of up to 16 bits.

In a bit session, check `checked::requested(&session)` after each
`bank::OPEN`. When true, call
`checked::answer_bit(&mut session, label, Some(bit))`. Otherwise pass
`None` or use `checked::answer`. A missing or unsolicited bit invalidates
the session. A cached `Some(false)` still counts as an observation.
The learner never asks again for a bit on a row seen with a label alone.

To exercise the [probe](../toolchain/learn/induction/bit_probe.mkt) independently,
call `bit_probe::start(&widths, limit, early_hit)`. Use `bit_probe::next`
with one output slot per field. Each `bank::OPEN` consumes an attempt,
including repeats. Supply the available bit and whether this row exposed
a new label discrepancy to `bit_probe::answer`. The probe can sweep up
to six unsigned fields of 8, 16, 32 or 64 bits. The checked learner
accepts up to four fields, with at most three for adaptive ranking or a
refit. See the [request tests](../toolchain/learn/induction/bit_probe_tests.mkt)
for mixed widths and cached rows.

In a feedback session, answer every new request with
`checked::answer_orders(&mut session, label, &orders)`. Use a byte for each
comparison in execution order, with 1 for less, 2 for equal and 3 for
greater. An empty slice means the teacher has no comparison information.
The cache keeps the first 32 orderings with the label. Training records
have no trace and a cache hit never makes a new teacher call.
The [sweep](../toolchain/learn/induction/ordered.mkt) holds a discovered
equality fixed while searching the other fields. It tries up to 4,096
proposals, including repeats. Only an incorrect prediction counts as a
discrepancy.

An opaque [interval](../toolchain/learn/induction/intervals.mkt) must
pass checks at both ends and in other input contexts. A
[shift guard](../toolchain/learn/induction/shifted.mkt) needs at least
three distinct source values. Both must reproduce every cached label.
The [refinement step](../toolchain/learn/induction/refinement.mkt) can
correct up to four points on domains of at least eight bits. Each point
requires exhaustive coverage or a complete neighborhood with no other
discrepancy, checked directly or inside the grid. If a later probe
reveals another miss, checking a subset cannot authorize a repair.
Unresolved discrepancies reopen all fields for a refit within the remaining
search budget. Repaired and refitted programs must agree with every cached
observation.

## Reading comparison values from stored Core

The [operand collector](../toolchain/learn/induction/operands.mkt)
reads a previously checked, canonical Core image of up to 16 MiB.
Pass the zero-based index of a function with a body. For example,
function 30 in the stored Norito image is `simdutf8::valid_utf8`.

```sh
work=$(mktemp -d)
sh toolchain/learn/hidden-build.sh target/toolchain/makoto-seed \
    induction_ranking "$work/ranking"
"$work/ranking" --comparison-values 30 < crates/makoto-core/tests/golden/norito.core.json
```

The result is `128 15 194 244 224 240 160 237 144 191`. The collector
follows statement order, including the loop head before its body and
the then branch before the else branch. It keeps up to 32 distinct
unsigned values, visits up to 4,096 statements and switch arms, and
stops descending after 64 levels. Immutable constants expire at the
end of the block that defined them. A missing body is an error.

These values suggest inputs for a teacher. The caller still validates
the program and obtains the labels from the teacher. The command
performs no source checking or proof verification.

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
[bootstrapped seed](../toolchain/README.md#start-without-rust). The
script builds the Makoto front end unless you supply a self-hosted
`makotoc` as its second argument. It checks the
[suggestions package](../toolchain/learn/induction/suggestions/src/main.mkt)
and passes the resulting Core to `--check-guidance`. At the one exceptional
input the source returns 111 and the external teacher answers 222.
The learned program must return 222 and preserve XOR at all eight neighbors.
The script also runs the module tests and compares the twelve deterministic CSV columns with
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
reproduced each artifact, Ofuda and lock byte for byte. Run from the
repository root with the same `bin` directory as above. Use one Kamotsu
executable that supports `learn --induce`, release builds and verification.

```sh
out="$(mktemp -d)"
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
