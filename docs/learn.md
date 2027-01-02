# Learning a Makoto function

| You want to | Start here |
| --- | --- |
| Try it for the first time | [Guided walkthrough](https://makoto-lang.org/makoto-learn/) |
| Fit a table of examples | [Learn from input and output examples](#learn-from-input-and-output-examples) |
| Fit counts over many empty bins | [Poisson mixtures with exposure totals](learn-poisson.md) |
| Learn rare events and limit false positives | [Grouped rates, cutoffs and abstention](learn-poisson.md#rare-events-in-groups) |
| Measure short bursts against local activity | [Conditional count features](learn-poisson.md#measure-concentration-in-nested-windows) |
| Compare a sensor with its recent history | [Timed series and missing records](learn-poisson.md#compare-a-timed-series-with-its-history) |
| Replace a function you already have | [Learn from a function](#learn-from-a-function-without-writing-a-wrapper) |
| Work with `BigInt` or integers beyond 32 bits | [Learn with integers of any size](#learn-with-integers-of-any-size) |
| Compare a learned function with the original | [Evaluate and compare](#evaluate-and-compare-saved-functions) |
| Find an input with a low output | [Search for an input](learn-minimize.md) |
| Speed up a search loop with a target known at call time | [Learn a starting point](#learn-a-starting-point) |
| Learn over graphs, trees or sequences | [Variable-sized arguments](#train-on-variable-sized-arguments), [graphs](#learn-a-multi-hop-graph-network), [trees](#learn-a-recursive-tree-function), [sequences](#generate-a-sequence) |
| Find a loop invariant | [Discover a loop invariant](#discover-a-loop-invariant) |
| Prove that two functions agree | [Compare existing functions](#compare-existing-functions), [prove equivalence](#prove-equivalence-to-a-teacher) |
| Understand the report | [What is measured and what is proved](#what-is-measured-and-what-is-proved), [selection report](#read-the-selection-report) |
| Compare learning algorithms | [Adaptive search and counterexamples](learn-adaptive.md), [expression ranking](learn-ranking.md), [boosted trees](learn-boosted.md), [sequence folds and error-bounded trees](learn-ordered-trees.md), [research survey](learn-algorithms.md) |

To find an input with a sufficiently low measured output, use
[`kamotsu learn --minimize`](../examples/learn-minimize/README.md).
It can search the full `u128` range, hold selected fields fixed or choose
among supplied data. The [literature review and measurements](learn-minimize.md)
explain when a small evaluation budget works.

For sensor recordings, the [extrema modules](learn-extrema.md) can search
under a read budget, learn a stopping threshold, or scan for sustained
peaks and dips. Try the [Kepler, Parkfield and EEG benchmarks](learn-extrema-open.md),
compare [learned search on unseen recordings](learn-extrema-transfer.md),
test [multiscale search across earthquakes](learn-extrema-earthquakes.md)
or explore [synthetic recordings](learn-extrema.md#synthetic-recordings).

A learner can fit a function from **labeled examples** or by **running
a checked Makoto function**. Both produce a separate source package with a
public function, a sealed specification and a `learn.json` report. The
generated code runs without the learner or the training file.

There are two programs. The [Makoto learner](../toolchain/learn/general/learn.sh)
fits functions of up to 16 booleans and integers of at most 32 bits.
It can also [evaluate saved functions](#evaluate-and-compare-saved-functions)
with wider integers. It needs the [self-hosted tools](../toolchain/README.md)
and a C11 compiler.
`kamotsu learn` handles larger integers, sequences, graphs, trees and
starting points, and it can prove equivalence.

## Learn from input and output examples

Run this from the repository root with the [five calibration pairs](../examples/learn-general/calibration.json).
The last value in each row is the answer. The learner reads only this
table and creates a new library without loading the photometry package.

```sh
sh toolchain/bootstrap.sh --snapshot
out="$(mktemp -d)"
sh toolchain/learn/general/learn.sh \
    --examples examples/learn-general/calibration.json --max-error 1 \
    --as model::predict --out "$out/fit"
cat "$out/fit/src/model.mkt" "$out/fit/src/model.spec.mkt"
```

Set `MAKOTO_TOOLS` to use tools from another directory. The affine fit computes
`10 + x0 * 2`. Three answers are exact and two differ by one. The command
checks every supplied answer by running the generated code.
**Agreement on a table gives no guarantee on unseen rows.**

The `makoto-general/1` report in `learn.json` records `rows_digest` for
the input rows in observation order. For labeled data it also records
`labels_digest` for the corresponding outputs and `examples_digest` for
the original file bytes. The first two hash compact matrices of integers
with booleans encoded as 0 or 1. Changing only JSON whitespace changes
the file digest but leaves the two matrices unchanged. All three use
SHA-256 with the prefix `makoto.source.v1` followed by a zero byte.

Use `--examples` for labeled data and `--inputs` for inputs whose answers
should come from a teacher. A table accepts 1 to 65,536 distinct inputs,
up to 16 MiB. Use JSON integers or booleans. Each row must have the same
number of inputs (1–16) and outputs (1–8). Duplicate inputs, conflicting
answers, fractional numbers and out-of-range values are errors.

| Row | Meaning |
| --- | --- |
| `[3, 7]` | One input, answer 7 |
| `[3, 4, 7]` or `[[3, 4], 7]` | Two inputs, answer 7 |
| `{"inputs":[3,4],"output":[7,12]}` | Two inputs, two outputs |
| `[true, false]` | Boolean input and answer |

The generated function takes scalar arguments `x0`, `x1`, … in column
order. Multiple answers form one fixed array. The learner infers the
smallest supported integer type covering each input column and a single
type covering all output values. Nonnegative columns use unsigned types.
Use [exact learning](#learn-with-integers-of-any-size) for larger or quoted
values. To define a wider domain, wrap the rows in an object and specify types.

```json
{
  "input_types": ["u8", "u16"],
  "output_type": "u16",
  "examples": [
    [[0,0], [0,0]], [[1,0], [0,1]],
    [[0,1], [1,0]], [[1,1], [1,1]]
  ]
}
```

Each type field is optional. Use `bool`, `u8`, `u16`, `u32`, `i8`, `i16`
or `i32`. Boolean outputs require exact matches. The default error budget
is zero. Use `--architecture` and `--optimize` to [guide the
search](#choose-an-architecture).

The finished function runs on every input of its types with contract checks
before the package appears. Together the types may therefore have at most
4,294,967,296 different inputs. For a larger domain, declare narrower types
or use [exact learning](#learn-with-integers-of-any-size). Several outputs
form an array, which the self-hosted compiler accepts only for unsigned types.

The default name is `model::predict`, and the result is a new library with
one function. Name a package first to work on a copy of it instead.

```sh
printf '%s\n' '[[0,10],[1,12],[2,14]]' > "$out/levels.json"
sh toolchain/learn/general/learn.sh examples/learn-general \
    --examples "$out/levels.json" --as calibration::preview --out "$out/levels"
```

If the package declares the function, its types and contract stay as they
are. The table must match the types, and the learned function must keep the
contract on every input. Otherwise the function is added to its module.
Its contract includes as many examples as `Kotowari.toml` requires.

## Learn from a function without writing a wrapper

With the same shell variables, run the calibration function
on all 256 byte values and add `calibration::corrected_learned` to a copy.

```sh
sh toolchain/learn/general/learn.sh examples/learn-general \
    --item calibration::corrected --max-error 1 --out "$out/calibration"
cat "$out/calibration/src/calibration.mkt" "$out/calibration/learn.json"
```

Use `--samples 32` for a repeatable subset or `--probes 32` for adaptive
queries. Omit `--as` for the suffix `_learned`, or choose a different
function in the same module with `--as calibration::fast`. If the default name is
taken, provide `--as` explicitly. The input files stay unchanged. Add
`--compare` to call the original on every input as well and measure the
errors there.

Parameters can be booleans and integers of at most 32 bits, arrays and
records from the same module, also nested ones. The function needs an
`ensures` clause and must accept every input. Functions with effects or
`partial` are refused, and so are packages with dependencies. The self-hosted
compiler does not accept `i8` or `i16` in records, signed or boolean arrays,
or arrays of records yet.

By default the learner measures every input, up to 65,536 of them. For a
larger domain choose `--samples N` or `--inputs FILE`. The file holds a JSON
array of rows such as `[[200, 5], [150, 8]]`.

### What the generated specification covers

`specification` in `learn.json` describes what the new function promises.

| Value | Contract |
| --- | --- |
| `existing` | The one that `--as` already had |
| `teacher` | The original contract and its examples, copied to the new name for zero error |
| `bounded-formula` | For a teacher with a single postcondition of the form `ensures result == expression`, the result stays within the requested positive error of that expression |
| `observations` | For labeled data and other approximations with positive error, the specified result bounds at up to four evenly spaced rows in observation order |

The last kind includes the selected input values and result bounds in
the public source. When the budget allows every value of the first output for a
negative example, the specification fixes one prediction there so the
compiler can check a forbidden outcome. In each case the generated code also
runs on **every** observation. Supply a predeclared target
when callers need a specific contract.

The learner compiles the new package with contract checks and runs the
function on every possible input. It also runs the package tests and
checks the companion examples, including `admits` and `forbids` proposals.
For some Boolean inputs and array results it builds a
[private example checker](../toolchain/maintainer/learner-examples/README.md).
If a test fails, the learner tries the next candidate when available.
It publishes only after rechecking the locked source, manifest and policy.
If no candidate passes, the output directory stays absent.

Choose a new directory under an existing parent for `--out`. A sibling
of `src` inside the package is fine. The [publisher](../toolchain/learn/plane/publish.mkt)
resolves the parent and protects `src`, `proofs`, the manifest, policy and
lock files, including paths through symbolic links. An exclusive rename
refuses the output if another process created it during the fit.

These are execution checks. The self-hosted source prover cannot yet
translate the generated signed 64-bit bodies into proof obligations.
The separate `kamotsu learn` command supports proof replay.

## Learn a starting point

If `x::y(input, target)` searches until `objective(input, candidate) <= target`
and returns the candidate, use the [warm-start example](../examples/learn-warm-start/README.md).
With the [self-hosted Kamotsu](../README.md#trying-it) on your path, run this
from your package directory.

```sh
kamotsu learn --item x::y --warm-start --out learned
```

Kamotsu runs the original search on up to 256 distinct inputs by default.
The target is an ordinary argument and can vary on every call. Use
`--samples N` for a different count or `--inputs calls.json` for representative
argument rows such as `[[200,30],[200,5],[150,8],[120,40]]`. Use `--probes N`
to query an adaptive subset of that pool. The budget applies to acquiring
labels. Proof checks and native timing need additional work.

The output package keeps `x::y` and adds `x::y_learned` with the same signature,
sealed contract and examples. Use `--as x::fast` to choose another fresh name.
The generated search calls a private predictor with the original arguments.
It still tests the real guard. A loose contract can allow the two searches to
return different satisfactory candidates. State any required bounds or
tie-breaking rules in the contract. The optional `--max-error N` limits the
predictor's absolute error against the training answers only.

Use a public, total, pure function without preconditions. Pass integer
parameters by value and return an integer. The recognizer
accepts immutable setup followed by a mutable candidate declaration, a
`while` loop and the returned candidate. The guard compares a scalar expression
that reads the candidate with a parameter, using `>` or `<` in either order.
Checked casts around the target are allowed. Early exits, compound stopping
conditions and returning a separate score are unsupported.

### Wide integers

The [wide search examples](../examples/learn-warm-start-wide/README.md)
use `u64`, `u128`, `BigInt` and `BigUint`. Makoto spells the 256-bit
unsigned type [`uint::U256`](../examples/learn-warm-start-u256/src/x.mkt).
Import it with `use std::uint;` in both files. For a search that stops when
the score is at most the target, use `while uint::lt(target, score(input, candidate))`.
The guard can also compare the candidate directly with the target.
Automatic clamping from simple loop invariants applies to built-in
ordered integers. A `U256` loop must admit a proposed seed or a checked
fallback without that clamping.

Use Makoto 0.2 for the full range of models. The wide learner supports
`--architecture auto`, `affine` and `constant`. It fits with exact integer
arithmetic, including rational slopes. In a 0.1 package, `u64` predictions
use simple expressions that can run without `BigInt`. Automatic sampling
includes type boundaries and values at multiple scales. If the cold search
would take too long at those extremes, supply realistic calls with
`--inputs calls.json`. Each argument takes **one** decimal coordinate,
including a whole `U256`. Quote large numbers to keep JSON tools from
rounding them. For example, two calls with different targets can be written as

```json
[["18446744073709551615", "18446744073709551000"],
 ["18446744073709551615", "18446744073709551123"]]
```

Wide input values, returned candidates and seed errors in `learn.json`
are decimal strings. The optional `--max-error` accepts a nonnegative
decimal integer of any width. Without that option the seed error is
unrestricted. All candidates must satisfy the original search contract.

### Comparing complete searches

The learner reserves one fifth of the observations, rounded up and capped
at 256, for choosing among up to 16 rewrites. Every contender must pass
ordinary proof replay and tests. The default native selection times each
reserved input separately with Clang on macOS or Linux. It minimizes the
mean of the per-input median times for the entire search, including the
predictor. `--selection static` minimizes the total Core interpreter steps
on the same inputs. A candidate must improve on the original under the
selected metric. If none does, the command leaves the output path untouched.
The improvement is measured on the selection set. Individual calls can
still take longer. See `validation.selection_rows` in `learn.json` for each
input, both returned candidates, step counts and any native measurements.

## Learn with integers of any size

The Makoto [interval selector](../toolchain/learn/exact/interval.mkt)
finds a fraction with the smallest denominator inside a closed interval.
The [sampler](../toolchain/learn/exact/sampler.mkt) draws seeded rows
on axes with either, both or neither endpoint. The
[minimax fitter](../toolchain/learn/exact/minimax.mkt) computes the
smallest possible maximum error for a fixed set of independent features.
If it reaches the pivot limit, the reported level is a lower bound
and the fit makes no claim of optimality. The
[fitter](../toolchain/learn/exact/fitting.mkt) checks every training row
after interpolation. For approximate fits it uses minimax on up to twelve
independent columns and least squares on larger systems. It also tries
shorter coefficients and division truncated toward zero.

The fitter stores signed integers in a [workspace of 64-bit words](../toolchain/learn/exact/linear.mkt).
It sizes the simplex registers from the input magnitudes and the number
of independent columns. Each pivot reuses those registers. Wider inputs,
larger tables and additional fits can still increase memory use.
The [BigInt refusal check](../toolchain/learn/exact_command/no_budget_check.sh)
runs the noisy example without `--max-error` and checks the suggested
budget, exit status and absence of an output package under a 1 GiB
memory limit and a 120-second CPU limit.

The Makoto [search](../toolchain/learn/exact/search.mkt) compares errors
after clamping each prediction to the result type. It tries polynomials
and piecewise models automatically. A table must be requested explicitly.
The [boundary search](../toolchain/learn/exact/refine.mkt) asks the teacher
for pairs of observations near a split and reports when it runs out of
queries. Run the library checks from the repository root.

```sh
sh toolchain/learn/exact/check.sh target/toolchain/makoto-seed
SANITIZE=1 sh toolchain/learn/exact/check.sh target/toolchain/makoto-checked
sh toolchain/learn/exact/command-check.sh target/toolchain/makoto-seed /path/to/kamotsu
sh toolchain/learn/exact/teacher-check.sh target/toolchain/makoto-seed
sh toolchain/learn/exact/examples-check.sh target/toolchain/makoto-seed /path/to/kamotsu
sh toolchain/learn/exact/report-check.sh target/toolchain/makoto-seed
sh toolchain/learn/exact/publish-check.sh target/toolchain/makoto-seed /path/to/kamotsu
sh toolchain/learn/exact/standalone-check.sh target/toolchain/makoto-seed /path/to/kamotsu
```

The [command check](../toolchain/learn/exact/command-check.sh) compiles
and runs two generated functions. It compares a fitted polynomial with
its teacher on all 257 integers from −128 through 128. On each input it
also checks both branches of a signed division against the quotient
clamped to `i8`. The optional second argument names a complete Makoto
Kamotsu executable. It replays the native proofs and runs the same
program from a temporary package with a private cache.

The [teacher check](../toolchain/learn/exact/teacher-check.sh) samples
functions in the package interpreter. It covers bounded enumeration,
supplied rows and fresh validation inputs. The [sampler](../toolchain/learn/exact/lex_collect.mkt)
keeps one answer per distinct input. A failed entry precondition skips
the input. A failed check in a callee stops sampling. The tests compare
the training and holdout digests with recorded fits and check that
moving a held row into training excludes it from the next validation.

The [examples check](../toolchain/learn/exact/examples-check.sh) fits
typed tables. On eight or more rows it reserves one fifth, rounded down,
unless the architecture is `table`. Each failed holdout row joins the
next training round. A row counts as exact only if every output agrees.
The fitter tests a larger error budget before suggesting it and always
requires exact Boolean answers.

With the optional Makoto Kamotsu executable, the check generates a
standalone two-output library. The [selector](../toolchain/learn/exact/lex_probe.mkt)
tries both an `admits` and a `forbids` example for each candidate input.
It uses the native proof results for that source tree and requires
both goals for each line. It keeps two positive examples and one
negative example for this fixture, then proves the reduced library again.

The check runs the library on the ten original rows and two unseen
301-bit inputs. It compares the released Core with the fitted predictions
on every row, checks native execution against the interpreter and verifies
an unreviewed local release. The locked rebuild must reproduce the release
byte for byte. Verification must fail after a coefficient changes.

The [report check](../toolchain/learn/exact/report-check.sh) compares
`learn.json` and the terminal output with a recorded fit. It checks the
training and holdout digests separately. A proof of the generated formula
leaves the error bound against an unknown teacher unproved, even if every
observed value matches.

The [publication check](../toolchain/learn/exact/publish-check.sh) uses
a private directory and a complete Makoto Kamotsu installation. It checks
the proposed examples, verifies a local unreviewed release of the selected
library and runs every input through its Core. The saved report must match
the JSON command record. Publishing uses the checked source bytes, so
temporary locks and release artifacts stay out of the new library.
The check also retries a noisy table with the suggested budget and
requires a stale review pin to stop publication.

The [standalone command check](../toolchain/learn/exact/standalone-check.sh)
uses the installed driver with `--examples` and `--evaluate`. It checks both
spellings of an integer above `2^5000`, clamping at the ends of `u64` and
unchanged source files when fitting a new library inside an existing package.
Run it with the same two arguments as the publication check.

Outside a package, a table creates a standalone Makoto 0.2 library.
Inside a package without a `model` module, omitting `--as` also creates
a separate library with `model::predict`. An explicit `--as` must name
a module in the current package when there is one. The [training dispatcher](../toolchain/learn/training/ltrain_dispatch.mkt)
handles both existing modules and `--item` teachers.

Both workflows accept `BigInt`, `BigUint` and every machine integer.
The package of an `--item` function must select Makoto 0.2. These
examples omit an error budget and input bounds.

```sh
kamotsu learn --examples data.json --out learned
kamotsu learn --item cost::calculate --out learned
```

The function in `--item` must be total and pure. It needs no contract, no
specification file and no `pub`. This is enough:

```makoto
// src/cost.mkt
fn calculate(x: BigInt) -> BigInt {
    let d = x - 1267650600228229401496703205393;
    d * d - 5
}
```

Package policy still requires a declaration with a contract and examples in
`src/cost.spec.mkt` for a `pub` function. An `ensures` clause that states the
result is also what makes a proved error bound possible. A `requires` clause
limits the sampled inputs, and the learned function repeats it.

Observations, coefficients, thresholds, predictions and errors stay exact
integers from the JSON file to the generated source. `kamotsu learn --examples`
uses this exact path for every table, including small integers. To infer
small machine types or fit Boolean data, use
[`sh toolchain/learn/general/learn.sh --examples`](#learn-from-input-and-output-examples).
For `--item`, Kamotsu uses exact learning when the function in a Makoto 0.2
package has an integer wider than 32 bits. Byte selectors that
[`bit-tree`](#learn-binary-decisions-on-wide-records) supports keep their own path.

Write large values as decimal strings. Bare JSON integers of any length
are also read exactly. Fractions and exponents are errors. An integer column
without a declared type becomes `BigInt`, because the largest observed
value says little about the next one. `input_types` and `output_type`
also accept `u64`, `i64`, `u128`, `i128`, `usize`, `BigInt` and `BigUint`.

### How a model is chosen

| `--architecture` | Candidate calculation |
| --- | --- |
| `constant` | Midpoint of the observed outputs |
| `affine` | Weighted sum plus a constant, divided by a positive integer. The quotient rounds toward zero |
| `polynomial` | The same with products of inputs, up to total degree 6 for one input, 4 for two, 3 for three and 2 for four to eight |
| `piecewise` | A tree of exact linear thresholds with one of the formulas above at each leaf |
| `table` | One leaf for each of at most 64 observations |

Automatic selection tries these families in order. It takes the first one
whose maximum error is within `--max-error` and then the shortest formula.
`--optimize accuracy` compares all families and prefers a smaller error.
A table is automatic only when it covers the whole domain.

A function is sampled without any bounds. By default 256 repeatable rows
cover zero, small values, powers of two, constants from the source and
random values of many lengths. Up to 4,096 more calls locate thresholds
by bisection. The model is then compared on 64 new rows. A mismatch becomes
training data for the next round. Use `--samples N`, `--probes N`,
`--inputs FILE` or `--bounds '[["0", null]]'` to choose the inputs, where
`null` is an open end. Rows outside a `requires` clause are skipped and
counted. Any other failure of the function stops the command. With labeled
data, one fifth of at least eight rows is set aside for comparison.

The error budget is zero unless you raise it. When no model meets it, the
command writes nothing and reports the smallest budget that it reached.

```text
no model reproduces every observation exactly. The best one found is an affine
model with maximum error 9 on 48 inputs. To accept that error, rerun with
--max-error 9.
```

### What is measured and what is proved

`learn.json` uses the schema `makoto.learn.exact.v1` and keeps the two apart.
All large numbers are decimal strings.

- `empirical` holds the exact count, maximum error and total error on the
  training and holdout rows, with the numbers of calls and skipped rows.
- `formally_established` describes the sealed contract. The result equals
  the generated formula on **every** input of the declared types that
  satisfies `requires`. Results outside a `BigUint` or machine type are
  clamped, and the contract states the clamp. A predeclared `--as` target
  keeps its own contract, reported as `declared`, which need not mention
  the formula.
- `error_bound` is a proved bound on the difference from the original
  function. The package then contains a private function that compares both,
  named in `error_bound_item`. Otherwise `error_bound` is `null` and its
  status is `not established`. That is always the case when the original
  function has no postcondition. Agreement on samples does not change it.
- `examples` counts the candidate contract examples and those that were
  kept, and lists the obligations that did not prove. If the package policy
  needs more examples than the checker accepts, the command names the open
  obligations and writes nothing. This mostly affects functions that return
  arrays or records with constants beyond 128 bits.
- `attempts` lists each tried interface and why it was rejected.

## Evaluate and compare saved functions

The output directory is an ordinary library. Run a saved function in
a new process by giving the [evaluator](../toolchain/learn/evaluate/README.md)
its package, name and inputs. The first command uses the table fit from
[the first example](#learn-from-input-and-output-examples). The second
calls a private function with two arbitrary-precision arguments.

```sh
sh toolchain/learn/general/learn.sh "$out/fit" --evaluate --item model::predict --input 200
sh toolchain/learn/general/learn.sh examples/learn-bigint --evaluate \
    --item cost::calculate --input '["340282366920938463463374607431768211456","-5"]'
```

`--input` takes one JSON row. `--inputs` reads a regular file containing
1 to 65,536 distinct rows, up to 16 MiB. Give array elements in index
order and record fields in declaration order. Quote large integers if
your JSON tool would round them. Each side of the signature can have
up to 256 Boolean or integer coordinates, including `BigInt` and `BigUint`.

Add `--as` to compare two functions with matching coordinate types. By
default both come from the same package. With `--model` the second one
comes from another directory.

```sh
sh toolchain/learn/general/learn.sh examples/learn-general \
    --item calibration::corrected --as calibration::preview \
    --max-error 1 --compare --out "$out/sensor"
printf '%s\n' '[[0],[100],[255]]' > "$out/rows.json"
sh toolchain/learn/general/learn.sh examples/learn-general --evaluate \
    --item calibration::corrected --as calibration::preview \
    --model "$out/sensor" --inputs "$out/rows.json" --max-error 1
```

Here the signed errors (learned minus original) are 0, 1 and 0. The
summary counts exact rows and gives the maximum and sum of absolute
errors over all output coordinates. A missed `--max-error` prints the
full comparison and exits with status 1. A rejected row or failed
contract produces no report.

The [execution meter](../toolchain/learn/evaluate/meter/README.md)
allows 10,000,000 steps and 2,000 active calls per function and input
row. It counts only the path taken. Saved functions can use dynamic
exclusive ranges, `while` with a decreasing measure and direct integer
recursion on a decreasing unsigned argument. If either function exceeds
a limit, the evaluator reports the failing input and withholds the
entire comparison. Each contract clause has a separate limit of
2,000,000 specification steps and 1,000 nested specification calls.
An unknown operand can still lead to a definite answer. For example,
a later witness settles an existential quantifier. The evaluator
withholds results if any check remains undecidable.

Add `--message-format json` for `makoto-evaluate/1` with source lock
digests. With [`--package-review`](../toolchain/learn/review/README.md),
each item also carries the package's source inventory digest (`sources`)
and candidate specification digest (`review_digest`). In this example,
training changes the body of `preview` and keeps its specification.
The source digests differ and the review digests match. A package with
an unsealed public function gets a null review digest.

The evaluator checks contracts on the supplied calls. It issues no proof
or approval. For a checked package, use
`kamotsu --message-format json learn --evaluate` to get the
`makoto.learn.evaluate.v1` format. The [package evaluator](../toolchain/learn/evaluate_command/leval_command.mkt)
checks the original package and any separate package given by `--model`.
An open proof obligation in a dependency prevents it from reporting results.
The [linked evaluation check](../toolchain/learn/evaluate_command/linked-check.sh)
exercises both paths with a dependency that imports the standard library.

## Try an example

Run this from the repository root with the `out` directory from above.

```sh
sh toolchain/learn/general/learn.sh examples/learn-general \
    --item contrast::distance --as contrast::preview --compare \
    --out "$out/contrast"
cat "$out/contrast/src/contrast.mkt" "$out/contrast/learn.json"
```

The two arguments of `distance` are bytes. The learner queries all 65,536
pairs. The result first falls, then rises as one argument crosses the other.
One rectified linear unit (ReLU) and a linear term are enough to capture this
turn. You can force an affine model by passing `--architecture affine` and
a fresh output path. No single affine model can meet the zero-error budget.

Build Kamotsu, Makotoc and their helper programs together in a fresh
directory. The [Makoto package driver](../toolchain/driver/dr_main.mkt)
dispatches the Learn commands used by the benchmarks below. To check
individual modes, see the [Learn test runner](../toolchain/learn/commands-check.sh).

```sh
sh toolchain/driver/build.sh target/toolchain/makoto-seed target/makoto
tools="$PWD/target/makoto/bin"
```

The [photometry examples](../examples/learn-general/README.md) also cover
thresholds, a record and approximate sensor calibration. The
[channel and index examples](../examples/learn/README.md) show a power-of-two
divisor and a guarded lookup over a variable-length slice. Try the
[structured examples](../examples/learn-shapes/README.md) for sequences,
directed graphs, linked records, binary trees and a two-layer network.
Try the [two-hop network](../examples/learn-graph/README.md),
[four-hop relay](../examples/learn-relay/README.md) and
[eight-hop walk counter](../examples/learn-deep-graph/README.md) to see
how the distance to the root affects a prediction. The
[attributed graph](../examples/learn-features/README.md) uses two readings
per vertex and two per edge. The [eight-hop relay with features](../examples/learn-deep-features/README.md)
combines all four channels over eight rounds. The
[supply example](../examples/learn-hidden/README.md) keeps two hidden
values per vertex and learns when to subtract them. The
[graph outputs example](../examples/learn-outputs/README.md) returns both
values at a root or at every vertex.
The [recursive tree sum](../examples/learn-fold/README.md)
learns one rule that applies at every depth. The
[vector tree fold](../examples/learn-hidden-fold/README.md) learns to carry
two totals through the tree in a single traversal.
Use the [variable-length graph](../examples/learn-variable-graph/README.md)
and [tree output](../examples/learn-tree-outputs/README.md) packages to
learn one result row per node without padding. To infer how many rows
to return, try [filtering graph vertices](../examples/learn-length-graph/README.md)
or [expanding tree nodes](../examples/learn-length-tree/README.md).
Both examples demonstrate [equivalence checks](#prove-equivalence-to-a-teacher)
that cover inputs outside the training file. To learn a sequence with
different successive rows, try the [graph countdown](../examples/learn-sequence-graph/README.md),
[tree sequence](../examples/learn-sequence-tree/README.md) or
[three-channel handoff](../examples/learn-sequence-switch/README.md).
For [longer outputs](#generate-longer-sequences), try a
[graph signal](../examples/learn-stream-graph/README.md) or
[tree exchange](../examples/learn-stream-tree/README.md).
To [learn a stopping condition](#learn-when-to-stop), try the
[graph threshold](../examples/learn-stop-graph/README.md) or
[tree crossing](../examples/learn-stop-tree/README.md). For compound
conditions, see [learning and supplying predicates](#learn-or-supply-a-stopping-predicate).
For full-width positions and arbitrary finite decision tables, see
[learning stopping functions](#learn-a-stopping-function) and
[checking them on unseen states](#learn-a-stop-rule-for-unseen-states). The
[fusion example](../examples/learn-fusion/README.md) checks two adjacent
reductions. You can also [compare existing functions](#compare-existing-functions)
with nested loops, [producer and consumer passes](../examples/learn-dependent-fusion/README.md)
or allocation retries.

## Run the native benchmarks

With the same shell variables as above, run the suites one at a time.
The [shared Makoto tools](../tools/bench/src/main.mkt) check model selection
and summarize the paired samples. The workloads and reference answers run
in Makoto. The launchers use a POSIX shell, jq, Clang and the tools built
from this checkout. Suites with vectorized or specialized calling conventions
link C batch loops to the generated library. The graph stopping suites
[link the fitted package directly](../examples/learn-function-table/bench/src/main.mkt).
The timing reports include raw pairs for independent checks.
See the [driver guide](../tools/bench/README.md) for the fixture checks and
the dependencies of the separate scaling and release suites.

```sh
for suite in learn learn-graph learn-features learn-deep-graph learn-deep-features learn-hidden learn-outputs learn-variable-graph learn-fold learn-hidden-fold learn-tree-outputs learn-sequence-switch learn-length-graph learn-length-tree learn-sequence-graph learn-sequence-tree learn-stream-graph learn-stream-tree learn-stream-count learn-stop-graph learn-stop-tree learn-predicate-graph learn-predicate-tree learn-custom-stop learn-fusion learn-function-graph learn-function-tree learn-function-table learn-nested-fusion learn-allocations learn-generalize-graph learn-generalize-tree learn-dependent-fusion; do
    "examples/$suite/benchmark.sh" \
        --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" \
        --report "$out/$suite.json" || break
done
sh examples/learn-general/benchmark.sh --report "$out/learn-general.json"
for suite in learn-length-graph learn-length-tree learn-sequence-graph learn-sequence-tree learn-stream-graph learn-stream-tree learn-stop-graph learn-stop-tree learn-custom-stop learn-function-graph learn-function-tree learn-generalize-graph learn-generalize-tree; do
    "examples/$suite/benchmark.sh" --all-inputs \
        --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" \
        --report "$out/$suite-all.json" || break
done
for suite in learn-predicate-graph learn-predicate-tree learn-fusion; do
    "examples/$suite/benchmark.sh" --all-success \
        --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" \
        --report "$out/$suite-success.json" || break
done
examples/learn-fusion/benchmark.sh --finite \
    --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" \
    --report "$out/learn-fusion-finite.json"
examples/learn-predicate-tree/benchmark.sh --stop-predicate \
    --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" \
    --report "$out/tree-function.json"
examples/learn-predicate-tree/benchmark.sh --stop-predicate --all-success \
    --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" \
    --report "$out/tree-function-success.json"
for suite in learn-function-graph learn-function-tree learn-nested-fusion learn-dependent-fusion; do
    "examples/$suite/benchmark.sh" --failures \
        --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" \
        --report "$out/$suite-failures.json" || break
done
for mode in perfect reserve-only; do
    examples/learn-nested-fusion/benchmark.sh "--$mode" \
        --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" \
        --report "$out/learn-nested-fusion-$mode.json" || break
done
examples/learn-nested-fusion/benchmark.sh --perfect --failures \
    --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" \
    --report "$out/perfect-failures.json"
examples/learn-generalize-tree/benchmark.sh --isolate-fold \
    --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" \
    --report "$out/isolated-fold.json"
examples/learn-dependent-fusion/benchmark.sh --flat \
    --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" \
    --report "$out/flat.json"
examples/learn-dependent-fusion/benchmark.sh --flat --failures \
    --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" \
    --report "$out/flat-failures.json"
for suite in learn-shapes learn-relay; do
    "examples/$suite/benchmark.sh" \
        --kamotsu "$tools/kamotsu" --makotoc "$tools/makotoc" \
        --report "$out/$suite.json" || break
done
```

The learners written in Makoto need only the
[self-hosted tools](../toolchain/README.md) and a C11 compiler. Their
[shared launcher](../toolchain/learn/plane/compare.sh) compares each original
and learned function with a separate formula on every byte pair.

```sh
for suite in learn-geometry learn-conic learn-radial; do
    "examples/$suite/benchmark.sh" --report "$out/$suite.json" || break
done
```

The graph and fold drivers also check unseen workloads with an independent
calculation. The graph benchmark varies size and root degree. The fold
benchmark checks balanced trees and alternating chains up to 262,144 levels.
It also runs a worker with a 64 KiB stack and a nonzero reading only at
the deepest node.
The relay driver checks unseen examples separately from the timing batch.

To measure graph and tree fitting separately from compilation and proof
replay, run the [self-hosted benchmarks](../toolchain/learn/hidden-check.sh)
with a [bootstrapped seed](../toolchain/README.md#start-without-rust).
After a warm-up, four studies report the median of nine runs. The
[learned length study](../toolchain/learn/length/study.mkt) uses eleven
runs and times fitting, filtering, repetition and empty results separately.

```sh
sh toolchain/learn/hidden-check.sh target/toolchain/makoto-seed
```

The [structured benchmark](../toolchain/learn/structured/study.mkt)
fits 48 graphs with 9, 1,024 or 4,096 vertices. Only nine vertices can
reach the root in eight hops. A second fit combines eight hops with two
node and two edge features and checks 80 unseen chains. The last measurement
times iterative prediction over 262,144 linked tree nodes.
The [tree output benchmark](../toolchain/learn/hidden_fold/study.mkt)
checks up to eight outputs per node on balanced trees and deep chains.
The [hidden state benchmark](../toolchain/learn/hidden_graph/study.mkt)
tests widths two through four, including signed readouts, an update
that mixes channels before clipping and large disconnected graphs.
The [structured outputs benchmark](../toolchain/learn/structured_outputs.mkt)
measures fitting and predicting three graph outputs at the root and at
every vertex, then tests two to four hidden channels on a deep tree.

The [sequence benchmark](../toolchain/learn/sequence/study.mkt)
checks the optimized decoder against a [dense implementation](../toolchain/learn/sequence/dense.mkt)
of the same model and [independent teacher formulas](../toolchain/learn/sequence/fixtures.mkt).
It times 16 batches per case and alternates which decoder runs first.
The JSON Lines report always lists the dense time first in each pair.
Run the checks or build a new executable to save the raw samples.

```sh
sh toolchain/learn/sequence/check.sh target/toolchain/makoto-seed
sh toolchain/learn/hidden-build.sh target/toolchain/makoto-seed sequence target/sequence
target/sequence --jsonl
```

The [stream benchmark](../toolchain/learn/stream/study.mkt) fits counts
from a supplied horizon, raw feature sums or the size of a tree. Each
timed prediction includes encoding the input and collecting the result.
The first time in a pair measures reading one row at a time. The second
measures bulk collection. Both must match the [teacher bytes](../toolchain/learn/stream/cases.mkt)
before and after timing.

```sh
sh toolchain/learn/stream/check.sh target/toolchain/makoto-seed
sh toolchain/learn/hidden-build.sh target/toolchain/makoto-seed stream target/stream
target/stream --jsonl
```

The [stopping benchmark](../toolchain/learn/stop/study.mkt) compares
checking the rule before each row with computing the crossing directly
when the two values approach each other by unit steps. It also measures
an unseen input that would repeat indefinitely without a limit.

```sh
sh toolchain/learn/stop/check.sh target/toolchain/makoto-seed
sh toolchain/learn/hidden-build.sh target/toolchain/makoto-seed stop target/stop
target/stop --jsonl
```

The [predicate](../toolchain/learn/predicate/study.mkt),
[full-position](../toolchain/learn/function/study.mkt) and
[generalization](../toolchain/learn/function/generalize.mkt) studies
compare collecting individual rows with bulk prediction. The checks
run the module tests and validate both report formats. Use new output
paths for the executables that produce raw timing samples.

```sh
sh toolchain/learn/predicate/check.sh target/toolchain/makoto-seed
sh toolchain/learn/function/check.sh target/toolchain/makoto-seed
sh toolchain/learn/function/generalize-check.sh target/toolchain/makoto-seed
for study in predicate function generalize; do
    sh toolchain/learn/hidden-build.sh target/toolchain/makoto-seed "$study" "target/$study" || exit 1
    "target/$study" --jsonl || exit 1
done
```

The native example drivers compare the generated source to each teacher.
They include compilation checks and proof replay before timing inference.
The [interpreter benchmark](../examples/learn-fold/README.md#benchmark-the-interpreter)
runs learned Makoto code on a small worker stack with contracts enabled.

Run these focused checks for learning, code generation and proofs
without the full benchmark sweep. Use the `tools` directory from above.

```sh
seed="$PWD/target/toolchain/makoto-seed"
front=$(mktemp -d)
KEEP="$front" sh toolchain/front/check.sh "$seed" makotoc
sh toolchain/learn/check.sh "$seed"
sh toolchain/learn/exact/check.sh "$seed"
sh toolchain/learn/induction/check.sh "$seed" "$front/makotoc"
sh toolchain/learn/proof_command/claims-check.sh "$seed" "$front/makotoc"
sh toolchain/learn/proof_command/loops-check.sh "$seed" "$front/makotoc"
sh toolchain/learn/proof_command/schedules-check.sh "$seed" "$front/makotoc"
sh toolchain/learn/structured_command/check.sh "$seed" "$tools/makotoc"
```

## Define what a replacement may do

For a teacher or an existing target, start with an editable standalone
package without dependencies, a source pin or a generator. The teacher
must be a checked, public, total function with sealed postconditions.
Kamotsu can [generate a new target](#learn-from-a-function-without-writing-a-wrapper).
To control its contract, declare a second public, total function in the same
module with a matching signature and sealed postconditions. Both functions
and their positive and negative contract examples must already pass the
compiler. The `--as` function can initially call the `--item` function.

For ordinary return types the entire call graph must be pure. For owned
node results, Makoto 0.2 code may also allocate and build local vectors.
Declare `uses alloc` and enable `alloc = true` under `[capabilities]` in
the manifest. Kamotsu checks the teacher's executable identity before and
after editing, including vector intrinsics and their effects. Host I/O,
concurrency and scratch arguments remain ineligible.

For example, the [calibration specification](../examples/learn-general/src/calibration.spec.mkt)
defines the ideal response in mathematical integers. The teacher promises
exact equality. The preview explicitly permits a one-level error.

```makoto
pub fn preview(level: u8) -> u16
    ensures result <= response(level as int) + 1
    ensures response(level as int) <= result + 1;
```

Run with `--max-error 1`. A larger command-line budget cannot weaken either
postcondition. A contract example that admits a value says the value is
allowed. The teacher's actual execution supplies the training label.

## Describe the input domain

For `--item`, choose how to query the teacher. For labeled data, see
[learning from examples](#learn-from-input-and-output-examples).
Numeric learning accepts values and shared references with no preconditions.
For `&mut` arguments, see [mutable synthesis](#synthesize-a-mutable-transition).
It handles `bool`, signed and unsigned integers of 8, 16 and 32 bits, nonempty
fixed arrays and named, nonempty Copy records, including nested records.
The ordinary numeric search accepts 1–16 input coordinates, 1–8 output coordinates
and up to 32 levels of nesting. It flattens arguments in declaration order,
record fields in field order and arrays in index order. Each output coordinate
gets its own model. The emitter reassembles the declared result type.
Booleans use 0 and 1 and require exact agreement on observed rows.

| Choice | Inputs used to enforce `--max-error` |
| --- | --- |
| Default | Every combination of the declared input values, up to 65,536 rows |
| `--samples N` | A repeatable set of N distinct rows, including boundary cases, or the entire domain if smaller |
| `--inputs FILE` | A JSON array of distinct rows of integer coordinates in the order above, up to 16 MiB |

For larger domains specify one of the last two options. Both take 2–65,536
rows. The teacher still supplies every label. For example, a two-field
`Pixel` input can use `[[0,0],[0,255],[255,0],[255,255],[80,120]]`.
Include likely inputs as well as rare boundaries. A sample can miss a change
in behavior. **A sampled error bound applies only to the observed rows.**
The separately checked postconditions apply to all legal inputs.

## Learn a memory of whole responses

Use `--learn-memory --samples N --max-error 0` with the unsigned wide
record layout below. This mode fits a table of responses with shared
storage. It excludes explicit architecture and optimization flags,
other discovery modes, native timing, probes and structured options.
The teacher must accept complete records including the zero record.
The initial N records are followed by up to 65,536 additional calls.

The standalone [Makoto learner](../toolchain/learn/memory/memory.mkt)
takes row-major unsigned observations, column widths, labels and the
output width. Check each row's length before flattening it. Supply a
module named `oracle` with a `Teacher` and a fallible
`query(&mut Teacher, &[u64]) -> Option<u64>`. Pass a mutable teacher
and a fresh `memory::report()` after the four data arguments to
`memory::learn`. The report counts attempted calls. When a query returns
`None`, the status is `cache::TEACHER`. Keep any detailed diagnostic
in the [teacher](../toolchain/learn/memory/oracle.mkt).
On success, `model::predict` needs only the frozen model and the input
row. Run the standalone
client with `sh toolchain/learn/memory/check.sh target/toolchain/makoto-seed`.
Kamotsu’s [wide record adapter](../toolchain/learn/wide_command/lwide_fit.mkt)
passes the checked teacher to the [memory learner](../toolchain/learn/memory/memory.mkt).

The fitter isolates fields with observed effects by changing groups
of fields. The [region builder](../toolchain/learn/memory/regions.mkt)
views those scalars as the axes of an array. It records every entry in
regions of up to 256 points. In a larger region it samples six contexts,
including opposite corners. It compares how much the whole result
changes when each field moves between its endpoints. A large change
suggests an axis to divide. It searches for a crossing halfway through
the observed output change. This can place the cut anywhere in the
input range.

Two regions with the same shape and matching sampled differences from
their starting answers can share the same block. A constant region can
omit all entries. These are assumptions about unmeasured values. The
frozen [predictor](../toolchain/learn/memory/model.mkt) must reproduce
all initial rows, field probes and block queries before code generation.
Rare effects, nonmonotone changes and accidental sample matches can
defeat the search. The implementation limits query count, storage,
subdivision depth and generated source size.

In `learn.json`, `training_rows` counts initial rows and
`additional_queries` counts actual extra calls, including repeats.
The `memory` object is sufficient for prediction. Start at `root` with
answer `base` and the ranges given by the scalar widths in `axes`.
Each cut is relative to the current origin along its axis. Below the
cut, follow `low` and shrink the upper bound. Otherwise follow `high`,
advance the lower bound and add `delta` to the answer. At a flat block
return that answer. At a table add the selected entry in row-major order,
last axis fastest. Signed offsets are stored as decimal strings.

The renderer can emit the table and range tests directly. An optional
[packing pass](../toolchain/learn/memory/pack.mkt) can replace
them with word operations only after checking equivalence over the entire
stored partition. Packing has no role in learning or prediction.
Kamotsu compares the memory, generated code and teacher on the initial
observations and two held-out panels. Proof replay separately checks
the generated code against the declared contract.

### Fit a memory in a library

The [self-hosted command](../toolchain/learn/memory/learn.sh) works on a
standalone library with no dependencies or `src/main.mkt`. Choose two
distinct public functions in the same module. Both need matching input
and output types, sealed postconditions and no preconditions or effects.
The teacher must be independent of the target. Parameter names may differ.
Use trusted sources since fitting runs the teacher and the library's tests.

For ordinary unsigned records, run the command with the checked compiler
in `target/toolchain`. The [Reading example](../toolchain/learn/memory/wide/cases/src/tone.spec.mkt)
has an optional array field that needs a [private compiler build](../toolchain/maintainer/array-options/README.md).
From the repository root after bootstrapping, run

```sh
work=$(mktemp -d)
sh toolchain/maintainer/array-options/build.sh target/toolchain/makoto-seed "$work/dev" check
MAKOTO_MEMORY_CHECKED="$work/dev/checked" sh toolchain/learn/memory/learn.sh \
    toolchain/learn/memory/wide/cases --item tone::exact --as tone::preview \
    --samples 512 --max-error 0 --out "$work/fitted"
```

The command accepts 2 through 65,536 initial samples within the training
budget. It locks the input, replaces only the target body in a copy and
repeats the fit. The teacher, stored model and generated function must
agree on every training row, 4,096 random rows and 512 boundary rows.
The candidate must also pass its own tests and companion examples.
Use a new output directory. It receives `Kamotsu.toml`, `src` and
`learn.json`. In this example `tone::preview` returns `r.signal.level`.

The `makoto-memory/1` report contains the fitted model and sampled
validation results. Each panel records its seed and a SHA-256 digest
of the input rows serialized as little-endian 64-bit words. Add
[`--measure-core`](#measure-a-record-reader) to include the teacher
identity and interpreter step totals for supported record readers.
The command does not issue a proof or a release.

## Induce an expression from whole values

Use `--induce --samples N --max-error 0` with the unsigned wide record
layout below. This mode excludes architecture and optimization flags, the
other discovery modes, native timing and structured options. It
uses the checked teacher to label N complete records and up to 65,536
additional queries, which may include repeats and the all-zero record.
Every call must succeed.

The [learner](../toolchain/learn/wide_command/lwide_induce.mkt) first isolates
fields with an observed effect by changing groups of fields in complete
records. Its inputs are anonymous numbers, widths, whole answers and a
teacher callback. Field paths are resolved when emitting the result.
Only `--counterexamples guided` lets the probe generator inspect the
checked teacher to choose further queries.
It treats each scalar as a single value, with no digit expansion, learned
coefficients or separate predictors for individual output positions.

The [search](../toolchain/learn/induction/search.mkt) begins with
one training record. Two expressions of the same type belong to one
class when they have the same result or fault on every current witness.
Keep one representative of each class and compose representatives in
order of increasing expression size by default. A conditional can also finish a
program as soon as both arms match on the subsets selected by its guard.
Check the resulting program against all training records and additional
answers. On a mismatch, add that witness and rebuild the classes. This
allows previously indistinguishable expressions to separate.

Add `--ranking learned` to prioritize operators used in previously solved
tasks. Use `--ranking size` for the original order, or `--ranking adaptive`
to compare the two orders during fitting. All require `--induce`.
For example, to learn absolute difference from channel readings,
run the following from the repository root.

```sh
out="$(mktemp -d)"
kamotsu --package examples/learn-general learn \
  --item contrast::distance --as contrast::preview \
  --induce --ranking adaptive --counterexamples auto \
  --samples 128 --max-error 0 --out "$out/fit"
```

The [cost model](../toolchain/learn/induction/costs.mkt) learns
from 46 separate single-operator tasks. The cost of a compound expression
is the operator cost plus the costs of its operands. Fields and constants
cost one. The table favors wrapping arithmetic and bit operations.
Checked operations and comparisons remain available. In the
[benchmark](learn-ranking.md), guarded expressions such as the example
above generally required less work with size ordering.

All three policies have 16,777,216 units of search work across all rounds.
Learned ranking reserves one quarter for a retry. If the first search
runs out of work or class storage, it discards the current classes and
continues in size order from the same witnesses with all remaining work.
The observations and teacher answers are reused.

The [adaptive scheduler](../toolchain/learn/induction/schedule.mkt)
tries learned ranking for up to 65,536 work units or one eighth of the
remaining budget, whichever is smaller. If needed, it tries size order
with the same allowance. Each order keeps its own separating witnesses.
If neither trial finishes, the order whose best candidate matched more
of the first 256 observations gets the remaining work. Ties favor less
work to reach that score, then more completed refinements, then less work
to finish those refinements, then size order. A restarted round consumes
work again. Both trials share the same answers.

When both trials stall, adaptive search also looks up matching operands
for a final wrapping sum, wrapping difference or XOR. For instance, if
the result must be `t` and a term produces `x`, the other operand of a
wrapping sum must produce `t -% x` on every current witness. The lookup
uses the result type and all those values. Each lookup costs one work
unit per witness. A match goes through ordinary instruction evaluation
and checking against all observations. Fixed rankings keep their original
traversals.

### Ask the teacher for counterexamples

The default is `--counterexamples off`. Turn it on independently of the
ranking to look for exceptions after a candidate fits the supplied
observations and interventions.

| Mode | Additional inputs tested |
| --- | --- |
| `auto` | Exhaustive up to 16 flattened input bits. On wider records try boundaries, related fields and a grid of small values |
| `opaque` | Exhaustive up to 16 bits. On wider records add shifts, samples across the word range, structured pairs and follow-up probes before the small-value grid |
| `bit` | As for `opaque`, with an extra search for changes in one boolean returned on selected probes |
| `feedback` | As for `opaque`, with bisection using runtime integer comparison orderings before broad exploration |
| `guided` | As for `auto`, with an extra pass over comparison values from the checked teacher before the small-value grid |
| `exhaustive` | All inputs up to 16 bits. Wider layouts are rejected |
| `boundary` | Up to 4,096 generated records including extrema, pairs of word boundaries, powers of two, shift counts and neighbors of training rows |

The [standalone Makoto session](learn-ranking.md#checking-a-fit-with-an-external-teacher)
supports `auto`, `exhaustive`, `boundary`, `guided`, `opaque`, `bit` and `feedback`.
The guided session reads comparison values from checked Core. The opaque
session accepts up to 64 distinct probe values. The bit session requests
a single bit on fresh sweep records. The feedback session
caches the teacher’s first 32 comparison orderings with each new label.
Kamotsu uses the same [checked session](../toolchain/learn/induction/checked.mkt)
for all modes. Each session reuses answers for duplicate rows, including training rows. Absent
optional payloads use zero padding. Interventions and probes together
can make at most 65,536 new teacher calls by default. The `opaque`, `bit`
and `feedback` modes can raise this limit explicitly. All modes cache at most 16,777,216
additional scalar coordinates. The boundary generator can produce fewer distinct
rows than its limit. Use `boundary` to keep costs low on large domains.

On wider records `auto` follows the boundary pass with up to 1,024
records relating one field to another. It tries copies, neighbors,
complements, wrapping negation, a low-bit flip and shifts by powers of
two. When a shift exposes a mismatch, adaptive search can reuse that
distance as a u32 literal after both trials stall.

If those probes all agree, `auto` spends the remaining query allowance
on a complete grid starting at zero. Each word ranges from zero to
`grid_side - 1` and each boolean takes both values. The largest side that
fits the remaining budget is used, capped at 256 if a byte is present.
The learner skips the grid if even two values per field would exceed
the budget. This can cost close to 65,536 calls on an ordinary pair of
words. A single exceptional pair outside the grid can still escape.

Use `--induce --ranking adaptive --counterexamples opaque` when you can
query a teacher but cannot inspect its implementation. In Makoto, start a
`checked::opaque` session and answer requests with labels. Both interfaces
choose inputs from observations alone. Prefer
`auto` if rare exceptions are concentrated at pairs of small integers.

After the same boundary and relationship checks, the
[black-box generator](../toolchain/learn/induction/explore.mkt)
tries other shift counts in both directions, takes one sample in each
of 4,096 equal bins per wide field, then pairs values near the word
maximum and powers of two. When a pair sweep finds a discrepancy,
it continues within that family to find other exceptions. It stops
after five hits or when that sweep ends. Shift and stratified probes
still stop for follow-up at the first hit. Exploration is capped at
46,000 proposals. For two words wider than a byte, exploration initially
reserves two fifths of the remaining calls for small inputs. A pair hit
releases that reserve for the current sweep, still within the cap, since
the small-value grid only runs if all probes agree. High powers come
first, so an isolated low-power pair can remain outside the initial sweep.

Two independent options for `--induce --counterexamples opaque` address
different kinds of missed inputs.

* `--probe-limit 131072` raises the total allowance for interventions
  and probes. The accepted range is 65,536 through 131,072. A larger
  allowance can cover the full byte-pair grid on two wide fields after
  broad probes. Check `grid_side` for the actual extent. Expression
  search still uses the same work limit.
* `--probe-values ids.json` supplies an unlabelled list of possible
  field values. For example, a deployment might have a list of valid
  account IDs but no record of which pair triggered an exception.
  Use a JSON array such as `[7000123, 9500017, 4000000001]` with 1–64
  distinct unsigned 64-bit integers in at most 4 KiB. The numbers are
  independent values, with no field assignments, input rows or outputs.
  Keep validation and test data out of this list.

When the initial boundary and relationship checks find at most four
disagreements, the learner crosses compatible values in file order
on layouts with at most six fields. It adds zero when an axis has room and tries both values for a
boolean. It tests up to 4,096 combinations before broad exploration.
Each answer comes from the teacher or the shared cache. A two-word
layout can test all 64 × 64 combinations. For more fields the product
can be truncated. Neighborhood checks also count toward the call limit.
An irrelevant list can reduce small-value coverage at a fixed limit.

The last two arguments of `checked::opaque` are the optional values
(`&[u64]`) and the call limit (`usize`). Use an empty slice for label-only
exploration.
A hidden exception at a single arbitrary pair has no observable effect
until that pair is queried. The list helps only if its contents supply
useful information.

Use `--induce --ranking adaptive --counterexamples bit` when the teacher
can return one extra boolean on request. For the first 32 executed
integer `==` and `!=` tests, count how often the left operand was less
than the right. Return true for an odd count, false for an even count
or no tests. The CLI computes this [parity bit](../toolchain/learn/wide_command/lwide_program.mkt)
inside the teacher callback. The Makoto studies use the
[same reduction](../toolchain/learn/induction/comparisons.mkt) on a
packed trace. The learner receives no operands, comparison
positions or trace length. It rejects `--probe-values`. Repeated queries
can still reveal hidden constants.

For two to six fields, all at least 16 bits wide, bit mode starts
with the first training row for both boundary and relationship
probes. With more than one training row, the first boundary pass
tries up to 24 times the square of the field count in proposals.
This covers word edges, shift counts and pairs of edges. It defers
some powers of two and later training contexts. If an ordinary check
finds a disagreement, the learner completes these checks before
asking for bits. Otherwise it finishes after the parity sweep. It
skips them only when parity alone fills all four repair slots
and there are no other known misses. If a deferred check reveals a
disagreement and no earlier ordinary probe found one, the learner
can revisit a lone parity change once. This requires room for two
more points and enough ordinary attempts left. Skipping later checks
once all four slots are full can miss a fifth defect.

The learner varies one field at a time and bisects intervals where the bit
changes. It tries both sides of a transition when probing the next field
so it can reach a second test behind a short-circuit guard. On words
of at least 16 bits it starts with eight intervals and samples offsets
0, 1 and 63 from either end. A change inside one end triggers checks at
offsets 15, 31 and 47 there. With one or two changes, it refines to
16, 32, 64 and then 128 intervals. If a midpoint reveals an extra
pair on a field that already showed a change, the learner stops
that pass and bisects the visible changes. If a change lies entirely
within one end, it fills that end first after the 32-way check. It fills the
other end if fewer than three changes remain visible. If a change only
touches an edge, it fills both ends after the 128-way check. Once
three changes are visible it skips further filling and bisects.
If every field looks flat and the sweep finds no new label
disagreement, it tries the 16-way check on all wide fields. If they
remain flat, it repeats at 32 intervals before filling the edges.
A pair can cancel between samples on a field
that stays coarse because a different field showed a change.

With two fields, no earlier disagreement and the full 4,096 ordinary
attempts available, the learner can postpone part of the outer sweep.
If just one interior interval changes at 32 intervals, it samples the
three quarter points there first. If one change remains, it bisects
and probes the inner field. Three fresh label disagreements leave
room for at most one more point, so it can skip the other 93 outer
cuts under the four-point repair limit. A lone inner change sends it
back to the outer grid before finer inner probes. It also returns if
the inner search finishes with fewer than three new disagreements.
It reuses the completed interval and any saved inner samples.

When a fixed wide field is within 65 positions of a word boundary,
the next field may have a guard close to an edge too. If a changing
interval crosses 65 or the maximum minus 65, the learner tries that
split first. This leaves just 64 positions between the split and the
sample at 1 or the maximum minus 1. If the split was previously
queried for a label alone, bisection still searches the full interval.

If the initial 128-way sweeps show no changes, the learner adds
midpoints on each word of at least 16 bits.
It reuses earlier answers through a 2,048-way grid. If all fields still
look flat, it probes 5/16 and 11/16 of the way across each interval.
Within each block of eight intervals, the higher cut moves to 15/16
in the first interval and the lower cut to 1/16 in the last. In the
second interval the higher cut moves to 25/32 and in the seventh the
lower cut moves to 7/32. In each group of four blocks, the first
block uses 3/32 for its lower edge
cut and the last block uses 29/32 for its higher edge cut.
In each group of eight blocks, the last block uses 21/32 in its
second interval in place of 25/32. The first block mirrors this
choice at 11/32 in its seventh interval. These cuts can separate
pairs that agree at every midpoint.
During a retry, an opposite bit inside an interval with matching
endpoints reveals at least two changes. Once this happens in two
distinct intervals on the same field, the learner stops adding cuts
and bisects. Two probes inside the same interval count only once.
After four changes appear on a retry, the learner follows the guards
it found and skips the remaining flat fields. Unrelated comparisons
can trigger this shortcut even if another field still hides a pair.
If a flat sweep finds a new label disagreement, the learner
stops retrying and checks for a range or isolated point. A disagreement
found before the sweep does not suppress the retries. If that earlier
hit leaves one visible change through all 2,048 intervals, the learner
tries one more midpoint in each interval whose endpoint bits agree.

When a field shows exactly two changes, the learner looks for another
pair between matching bits. One opposite bit starts two more bisections.
If both changes appear on the initial 128-way sweep, the learner
samples near the quarters in each interval. Number the intervals
in each block of sixteen from 0 to 15. Intervals 1, 7 and 9 shift
the first quarter to 9/32. Their reflections in 14, 8 and 6 shift
the last quarter to 23/32. Intervals 2 and 4 omit the probe at
3/4 because the nearest planned probes on either side are at
most 1/8 apart. Intervals 13 and 11 omit its reflection at 1/4.

The next pass adds 608 ordinary probes. Each group of eight
intervals has 28 fixed probes, for 448 across the grid. Another
160 vary with the group's position. Every 64 intervals, the
groups use columns 0, 1, 2, 3, 3, 2, 1 and 0 of the
[staggered probe table](../toolchain/learn/induction/bit_spacing.mkt).
The second half of each block of sixteen reflects the offsets.

For example, interval 3 uses 13/16 in the outer two blocks of
four and 7/8 in the middle two. Interval 12 reflects these at
3/16 and 1/8. In the middle blocks interval 5 keeps a 31/32 probe
and interval 10 keeps its reflection at 1/32. Column 2 adds a
15/32 probe in interval 4. Its optional probes at 7/8 in interval
0 and 1/8 in interval 4 replace 57/64 and 1/16 respectively.
The optional allowance covers 44 probes per block of sixteen
and up to 160 splits across all eight blocks.

The learner puts a gap with matching endpoint bits into a priority
queue when it exceeds the local spacing limit. In each group of
eight intervals the limits are 1/8, 5/32, 1/8 and 9/64 of an
interval, then the same four in reverse order. The learner splits
the widest eligible gap first. Within a block of sixteen, interval
2 splits gaps wider than 5/32 at roughly 7/16 of the gap. For
smaller eligible gaps it alternates between two rules. In each group
of four blocks the first and last use a quarter split and the middle
two use the midpoint. Interval 3 splits at a third. Interval 4
splits one quarter of the way from the low end in columns 0 and
2 and from the high end in columns 1 and 3. The learner rounds
the quarter down before reflecting the integer position. The
other intervals in the first half use the midpoint. The second
half reflects the split positions. If the proposed cut has a
cached label alone, the learner tries the two neighbors in turn,
charging each attempt. A matching bit splits the
gap into two smaller candidates. An opposite bit ends the search for
a pair. Bisection can reuse all the sampled bits, including those that
agreed. For example, in interval 82 of 128 the midpoint between
410/512 and 476/512 is 443/512. If the second probe lacks a bit
and the next usable one is at 488/512, the split moves to 449/512.
In interval 114 the same two gaps split at 853/1024 and 859/1024
respectively, rounding the offset down to a whole input.

If a pair first appears during a retry, the learner can spend up to
15 finer probes per interval of the 2,048-way grid. On the first
retry it tests 11/64 and 53/64 in the middle two intervals of each
four-interval block. In the second interval it moves a probe from
1/16 to 3/40, with a reflected probe at 37/40 in the third. The
two lower positions round to the same input at width 16. It also
tests 5/32 in the fifth interval of each group of eight and 27/32
in the fourth. The fourth interval retains a cut at 1/32 and the
eighth uses 3/112. The first interval gets its reflection at
109/112. The last two passes inspect gaps around the thirds.
In the two middle intervals the learner splits a gap
with matching endpoints three eighths of the way in from the side
nearer the interval boundary. The other two intervals keep the
rounded thirds.

On the second retry the cuts near the lower endpoint are 5/64,
1/16, 3/64 and 3/64 in successive intervals. The reflected pass
approaches the upper endpoint. The third interval of each block
gets a probe at 31/64, between 11/25 and the midpoint. Its reflection
gets 33/64. With 16-bit inputs each interval has only 32 values, so
these probes use the two neighbors of the midpoint. At larger
widths, in the second of every eight intervals the search probes
91/256, halfway between 43/128 and 3/8. The seventh interval uses
165/256. At width 16 the lower position would round to a previous
probe, so the original 3/16 and 13/16 remain.

On the third retry the last interval in each group of four gets
a probe at 3/16, halfway between 1/8 and 1/4. The first gets its
reflection at 13/16. The second interval of eight probes at 2/5.
Its reflection at 3/5 complements the 2/5 cut in the seventh.
When the first pair appears on the second through fourth binary
retries, the learner uses at most 14 finer passes. The final pass
alternates 2/7 and 5/7 between adjacent intervals.

If the first pair appears only on the last, nonbinary retry, each
interval already has two extra samples. The learner uses at most
seven further passes. At widths above 16 bits it replaces the 3/8
cut with 21/64 in the first interval of each group of eight and
35/128 in the last. The reflected pass uses 93/128 and 43/64,
respectively. At width 16 the learner keeps 3/8 and 5/8 to avoid
repeating a sample after rounding.

One outer equality can hide several inner comparisons. The learner
starts with eight intervals on each side of a lone outer change.
With several outer changes it normally starts with four intervals.
There is a shortcut for two fields when one shows exactly four
changes and the other stays flat. The learner assumes one point per
guard, matching the four-point repair limit. For a fixed value away
from the edges and a remaining field of at least 16 bits, it tests
the endpoints and bisects if the bits differ. For a cached endpoint
without a bit it tries the adjacent value. This can miss a pair if
some of the four changes came from unrelated comparisons.

If a single inner change persists behind a lone outer guard, the
learner refines to 128 intervals. It first tries a cut near 3/5
across every even interval and near 2/5 across every odd one,
counting from zero. It then tries other cuts near fifths,
quarters, edges and tenths. Most cuts repeat every eight
intervals. For example, the first interval
uses 7/12 instead of 3/5 and brackets three quarters with 23/32
and 25/32. The last interval reflects these positions. The middle
two intervals include cuts at 51/256 and 205/256 respectively.
They also probe opposite sides of the midpoint at 13/24 and 11/24.
Across a block of sixteen intervals the two end intervals probe
the midpoint. The left of the two central intervals probes 53/64,
13/18 and 47/60. The right interval reflects these positions at
11/64, 5/18 and 13/60. Their neighbors probe 1/3 and 2/3.
The seventh checks
1/16 and 31/64. The second checks their reflections, 15/16 and
33/64. The third and sixth intervals include both quarters and
a cut at 9/16 and 7/16 respectively. If the pair is still hidden,
the last pass adds one probe per group of eight. In each block
of 32 intervals, counting from zero, it probes 39/64 in interval 5
and 1/16 in interval 13. It reflects those probes at 25/64 in
interval 26 and 15/16 in interval 18. The middle two intervals of
each group of eight can still subdivide a gap around a third,
using the same three-eighths split as the first outer retry.
An opposite bit between matching endpoints lets the learner stop
the pass and bisect.

The search reserves up to 4,096 attempts for ordinary sweeps, bisection
and follow-up. It allows up to 512 extra attempts on the short path.
After cancellation the last flat retries and the finer search share
up to 30,720 extra attempts. All draw from the same teacher call limit.
The search supports up to six non-boolean fields and can still miss
closely spaced changes. Only disagreements in the ordinary labels can
trigger corrections. See the [parity benchmarks](learn-adaptive.md#fewer-probes-after-two-visible-changes).

In a [Makoto bit session](learn-ranking.md#checking-a-fit-with-an-external-teacher),
check `checked::requested(&session)` before answering each new request.
Pass `Some(bit)` to `checked::answer_bit` when asked and `None` otherwise.
The learner rejects a missing or unsolicited bit. Training, interventions,
ordinary probes and neighbor checks need only labels. A cached row is
never queried again to obtain a bit. The paired study’s
[comparison teacher](../toolchain/learn/induction/comparisons.mkt)
computes parity over the less-than results among the first 32 comparisons.
Kamotsu starts a `checked::bit` session. When `checked::requested` is true,
it passes the label and `Some(bit)` to `checked::answer_bit`. Otherwise
it requests the label alone.

Use `--induce --ranking adaptive --counterexamples feedback` if the
teacher can report comparison orderings. This is a stronger interface
than a label-only callback. The [teacher adapter](../toolchain/learn/wide_command/lwide_teacher.mkt)
returns the result plus the left-to-right ordering (less, equal or
greater) at the first 32 executed `==` or `!=` tests on machine integers
up to 64 bits. The learner receives no operands, field names, comparison
locations, teacher source or candidate values. Repeated queries can
reveal guard constants, so enable this only when that disclosure is
acceptable. The CLI rejects `--probe-values` in this mode.

The [search](../toolchain/learn/induction/feedback.mkt) sweeps
one word at a time. When corresponding comparisons at opposite ends
of a field have different orderings, it bisects the field to seek
equality. Holding a match fixed can expose the next comparison behind
a short-circuit guard. It keeps up to 32 starting records and tries up
to 4,096 probes, including repeats, on layouts of up to six words
without boolean fields. A match on one field can expose several
different guards on another. If an earlier equality changes at a
midpoint, the learner tries adjacent inputs before discarding either
half of the search interval.

Comparison search continues past a boundary hit or a newly discovered
exception while there are at most four distinct disagreements. A fifth
ends the pass. If all predictions agree, ordinary opaque exploration
continues with the remaining allowance. See the [multiple-exception
benchmark](learn-adaptive.md#multiple-isolated-exceptions).

For a `checked::feedback` session, pass the label and ordering codes to
`checked::answer_orders`. The [command](../toolchain/learn/wide_command/lwide_program.mkt)
encodes less, equal and greater as 1, 2 and 3. It queries each input at
most once. Cached training rows have labels alone. Trace
positions follow execution order and can refer to different comparisons
when control flow changes. Missing observations, nonmonotone operands
or comparisons outside the recorded prefix can hide a guard. The
[benchmark](learn-adaptive.md#runtime-comparison-feedback) compares
the two interfaces on identical cases.

On a disagreement the learner can try a
[conditional expression](../toolchain/learn/induction/opaque.mkt)
for up to six fields without boolean axes. It varies the other inputs
and bisects both sides of a hit to locate a constant answer on a single
field's interval. It checks both edges, the middle and the immediately
adjacent values in up to eight contexts. A shift hit prompts more
queries with fresh source values. A conditional copy or constant guarded
by a shift comparison needs at least three distinct source values.
These proposals must agree with every cached observation. They can
change predictions on unseen inputs. Neither the probes nor the
bisection establish that a range is free of holes.

Use `--induce --ranking adaptive --counterexamples guided` for a Makoto
teacher with branches that compare inputs against large constants.
For instance, if the teacher compares one field to 4,000,000,001 and a
second field to 800,000,003, the learner tries those values on compatible
axes, including both orders. The teacher supplies the actual result of
each query. The expression search has no access to its implementation.

When the boundary and relationship passes find at most four distinct
disagreements, the [comparison collector](../toolchain/learn/induction/operands.mkt)
reads at most 32 distinct unsigned values from executable comparisons
and integer match patterns. It can follow immutable local constants,
simple constant arithmetic and casts. It stays within the selected
function and skips contracts and examples. Its limits are 4,096
statements and switch arms combined and 64 levels of nesting.

On layouts with at most six fields, guidance tries up to 4,096 combinations
of those values and zero, respecting the shared query cap. If it sees no
disagreement, the small-value grid uses the remaining budget. Indirect
conditions, comparisons in callees and opaque teachers can still hide
exceptions. Pass the checked Core bytes and teacher index as the final two
arguments to `checked::guided`.

If no correction fits, the learner reopens all fields and fits the combined
observations using the remaining work. For up to four exceptional rows
it can instead emit equality guards for complete records and recheck
every known prediction. This applies after complete coverage of an
8–16 bit layout. On a wider layout every immediate neighbor, including
diagonals, must agree and the layout must have no boolean axes. The
small-value grid checks this for interior points. Guided, opaque and
feedback probes can check the in-range neighbors of up to four distinct
disagreements, including earlier boundary hits. New mismatches during
these checks prevent a partial repair. If the checks run out of queries,
the learner must refit or fail. A full-record equality guard changes only the
observed record.
See the [counterexample benchmark](learn-adaptive.md) for examples and
teacher costs.

The search uses the executable unary and binary operators declared in
Makoto Core where their types allow, integer casts between observed word
types and the required u32 shift count type, conditionals, field reads
and the literals zero and one. A constant function can use its observed
result directly. A guarded correction can use the exceptional input
coordinates and result as literals. The interpreter supplies
the word operations. For example, a checked sum and a wrapping sum agree
until an overflow reveals the distinction. An untaken branch can contain
a fault without affecting the result.

### Reading an induction report

The `program` in `learn.json` lists instructions in evaluation order.
Each `args` entry indexes an earlier instruction. The last instruction
produces the answer. The `refinement` array records the witnesses, terms
examined, distinct classes and selected instruction count per completed
round. Under `model`, `ranking` names the requested order and
`cost_table_digest` identifies the learned table by SHA-256 or is null for
size ordering. The `search` counters include unsuccessful attempts.
`rounds` counts all attempts, `fallbacks` counts retries on exhaustion,
and `peak_classes` is the most representatives retained in any one attempt.
Adaptive reports split work into `size_work` and `learned_work` and record
the final order in `selected`. The refinement array describes only the
winning search in the last fit. Adaptive trials that lost are included
only in the aggregate counters. With probes enabled, `counterexamples`
reports distinct records checked, new probe queries, mismatches found,
exhaustive coverage, individual corrections and refits. A completed
small-value grid adds `grid_side` while `exhaustive` stays false on the
larger domain. Exhaustive coverage describes the fitted expression on
the entire input domain. Guided reports also give the number of distinct
comparison values in `guidance_values`. The `guided_queries` and
`guided_found` counters are the shares of `queries` and `found` attributable
to the comparison pass and its neighborhood checks. The `opaque`, `bit`
and `feedback` reports give `opaque_queries` and `opaque_found` for new calls
during exploration and follow-up, excluding the shared initial passes and the small-value grid.
`range_guards` and `shift_guards` count accepted conditional expressions
separately from the full-record `corrections`. A raised allowance adds
`query_limit`. With a vocabulary, `probe_values` gives its length and
`probe_values_digest` hashes the ordered little-endian u64 values with
SHA-256. The `value_queries` and `value_found` counters cover only new
calls during the product and neighborhood checks. Those calls are
included in the totals and excluded from `opaque_queries`.
In `bit` and `feedback` modes, `feedback_queries` and `feedback_found` count
new calls and disagreements during comparison search only. In `bit` mode,
`feedback_bits` counts the extra booleans received and equals
`feedback_queries`. In `feedback` mode, all new calls can return orderings,
including those made before the comparison pass.
`observations` includes `training_rows` and `additional_queries`.
The random and boundary validation streams run only after fitting.
Their inputs may overlap the probes, particularly after enumeration. The emitted
function still has to pass proof replay against its sealed contract.

The prior here is a short, typed, loop-free expression in this language.
Rare effects can evade the field probes. Search can grow exponentially.
The implementation bounds search work, class storage and source size.
No global minimality or completeness is guaranteed.

## Learn numeric coordinates from teacher queries

Use the [numeric representation command](../toolchain/learn/representation/learn.sh)
for a deterministic teacher that accepts the wide record layout below and
returns one unsigned integer. This example uses a Boolean flag and two
byte inputs, one of them in a borrowed array.

```sh
work=$(mktemp -d)
cases=toolchain/learn/memory/wide/cases
mkdir -p "$work/input/src"
cp "$cases/Kamotsu.toml" "$work/input/"
cp "$cases/controls.mkt" "$work/input/src/tone.mkt"
cp "$cases/controls.spec.mkt" "$work/input/src/tone.spec.mkt"
sh toolchain/learn/representation/learn.sh "$work/input" \
    --item tone::combine --as tone::alternate --samples 512 --max-error 0 \
    --out "$work/fitted"
cat "$work/fitted/src/tone.mkt" "$work/fitted/learn.json"
```

Supply 2 through 65,536 initial records with `--samples`. The learner may
make **up to 65,536 additional calls** on modified records, including the
all-zero input. Every call must run cleanly. For the nested optional
array fixture, set `MAKOTO_REPRESENTATION_CHECKED` to the private checked
compiler described under [bit trees](#fit-bit-trees-in-a-library).

The [learner](../toolchain/learn/representation/expansion.mkt) receives
anonymous scalar rows, widths and whole answers. It keeps fields whose
effects can be isolated by bisecting differences between records.
Starting at scale one, it varies a field across up to 32 training
contexts. A departure from a constant slope suggests a new place value.
For example, the scales `[1, 10]` give the units digit and the quotient
by ten. A copied integer can stay whole with scales `[1]`.

The learner predicts the entire answer as a signed sum of products of
these coordinates. It removes factors while a prediction error persists,
then queries the remaining factors at unit values to learn a coefficient.
There is no per-output-bit fit or fixed interaction order. The model must
reproduce the intervention trace before emission. The [emitter](../toolchain/learn/representation/render.mkt)
can pack a repeated binary pattern into word operations after establishing
that each normalized place gives zero or one. Other expressions use typed
arithmetic when interval bounds establish safety.

In `learn.json`, `training_rows` counts the initial records,
`additional_queries` counts calls including repeats and `observations`
is their sum. The model records axes by column, their scales and each
term's coefficient and pairs of zero-based axis and place indices.
The `makoto-representation/1` report compares the teacher, predictor and
emitted function on the initial records and separate random and boundary
panels. The example takes 1,366 additional calls to fit 16 terms, then
checks 5,120 rows. For proof replay run `kamotsu learn` with
`--learn-representation --samples N --max-error 0`. It uses static selection
and excludes `--discover`, `--architecture`, `--optimize`, native timing,
probes and structured options.

This search assumes a sparse multilinear expression in positional
coordinates. Finite probes can miss relevant fields and changes in slope.
Checked integer arithmetic, layout, query and source budgets can also
prevent a fit. Use an exact contract when correctness beyond the sampled
inputs matters.

## Discover a computation graph

Run the [Makoto discovery command](../toolchain/learn/discover/learn.sh)
to construct a network from observations. Supply an unrestricted teacher
and an existing target with the same type in one standalone library.
This example learns when to clear bits using a mask from a borrowed array.

```sh
work=$(mktemp -d)
cases=toolchain/learn/memory/wide/cases
mkdir -p "$work/input/src"
cp "$cases/Kamotsu.toml" "$work/input/"
cp "$cases/controls.mkt" "$work/input/src/tone.mkt"
cp "$cases/controls.spec.mkt" "$work/input/src/tone.spec.mkt"
sh toolchain/learn/discover/learn.sh "$work/input" \
    --item tone::combine --as tone::alternate --samples 512 --max-error 0 \
    --out "$work/fitted"
cat "$work/fitted/src/tone.mkt" "$work/fitted/learn.json"
```

The [fitter](../toolchain/learn/discover/graph.mkt) receives unsigned
rows and whole answers. It finds two tables shared across 16 nodes.
The emitted body is `if keep { (index & (!values[1])) } else { index }`.
The `makoto-discover/1` report includes the training rows, 4,096 random
checks and 512 boundary checks as separate counts and input digests.
The launcher also runs the package tests and examples. It preserves the
policy and proof scripts, leaving the previous proof lock behind.

Use 2 through 65,536 samples and zero maximum error. For the
[optional array example](#fit-bit-trees-in-a-library), set
`MAKOTO_DISCOVER_CHECKED` to the private checked compiler.
For proof results, run `kamotsu learn` with
`--discover --samples N --max-error 0`. That flag bypasses architecture
selection and excludes `--architecture`, `--optimize`, native timing,
probes and structured options.

For each output position, start with an empty set of dependencies.
Add the input bit that most reduces weighted Gini impurity across the
remaining ambiguous groups. Every bit of every column is eligible.
Prune redundant inputs. For the retained inputs, every combination
must have an observed, unambiguous answer. This produces a local truth
table whose contents come entirely from examples.

The learner tries dividing a table's inputs into two groups. Each
assignment to the first group gives a row of answers indexed by the
second group. If there are just two distinct rows, one hidden bit can
encode which row to use. The learner recursively decomposes both new
tables, preferring the smallest combined table size at each step. It
retains an indivisible table as one node. Equal maps can share their
definition. Identically wired nodes share a single result across the
graph. Constants and direct copies require no nodes.

In `learn.json`, `model.graph` lists the tables, nodes in evaluation order
and output wires, all indexed from zero. Pin zero is the least significant
bit of the table address. Output wire zero is the low bit of the answer.
`parent_counts` records the input counts before decomposition. The
[emitter](../toolchain/learn/discover/render.mkt) packs lanes only
when the finished graph shows matching wiring. The [runner](../toolchain/learn/memory/wide/driver.mkt) compares
the graph, emitted function and teacher on every training and holdout row.

The representation is a finite Boolean graph. Discovery is greedy and
bounded to ten original dependencies per output position, 2^29 scans
of packed words and 256 KiB of emitted expression text. Rare branches
or interactions can defeat dependency discovery. Failure to fit, emit,
verify or reproduce an answer stops publication without a fallback search.

## Choose a model on wide records

Use `--samples N --max-error 0` and omit `--architecture` to run
[automatic wide-record search](../toolchain/learn/wide/selection.mkt).
Explicit `--architecture auto` does the same. Kamotsu uses this search
when the fixed signature is outside the ordinary numeric layout and
the unsigned layout below applies. Existing numeric, sequence, graph
and recursive encoders keep their own paths.

The learner splits up to 4,096 shuffled observations into training and
validation rows, reserving one fifth for validation. It ranks scalar
coordinates up to 32 bits wide by absolute correlation on the training
rows alone. The usual automatic numeric search gets up to 16 of those
coordinates. The binary trees get every bit, including bits of 64-bit
inputs. Only binary trees support a 64-bit result or a layout with
no numeric coordinates of at most 32 bits.

Each family predicts whole answers on the same validation rows before
refitting. Bit trees and error-bounded trees refit on all observations.
Other numeric refits here use up to 4,096 observations. A refit must
match every supplied answer.
Among eligible models, more exact validation answers win, then lower
worst validation error. Static cost breaks ties, or source length first
for `--optimize size`. The tree cost counts splits before word packing.
These estimates do not measure runtime. The report records numeric
column indices, trial scores, rejection reasons and the winner.
This mode uses static selection and rejects explicit native timing.
Two additional panels check the selected model only after selection.
Weak individual correlations can hide useful features from the numeric
models. The binary trees have their own limits below.

To exercise the [Makoto selector](../toolchain/learn/wide/selection.mkt)
directly, run `sh toolchain/learn/wide/check.sh target/toolchain/makoto-seed`
from the repository root. The [checks](../toolchain/learn/wide/selection_tests.mkt)
keep the same 24 input columns while changing the labels from a constant
to a copy and then a bit reversal. They check the winning model against
all 256 rows. The [command adapter](../toolchain/learn/wide_command/lwide_fit.mkt)
uses this selector and [validates the result on two fresh panels](../toolchain/learn/wide_command/lwide_validate.mkt).

## Learn binary decisions on wide records

Use `--architecture bit-tree --samples N --max-error 0` for exact unsigned
results from wide records. Inputs can be booleans, unsigned integers through
64 bits, `usize`, nonempty fixed arrays, nested Copy records and options.
Each optional value has a presence bit and a payload, zeroed when absent.
The result must be `u8`, `u16`, `u32` or `u64`. This mode uses static selection.
It fits a binary decision tree for each result bit. Every input bit is eligible
at each split, including bits at other positions in other fields. For
example, a high bit in one input can determine the low bit of a result.
The [fitter](../toolchain/learn/bit_tree/forest.mkt) sees integer rows,
field widths and numerical answers. It scores decisions by the reduction
in Gini impurity. It receives no source expressions or field names.

The [emitter](../toolchain/learn/bit_tree/render.mkt) turns aligned
decisions into parallel word operations when all the learned tests agree
on the correspondence of input and output positions. Other trees keep
their individual decisions. Kamotsu rechecks the emitted source against the
original contract. It compares the learned predictions, emitted code and
teacher on training observations and on two separately generated validation
sets of 4,096 random and 512 boundary inputs. On small domains these draws
can repeat earlier inputs. Any mismatch prevents publication.

The fit is bounded by 131,072 input bits, 64 MiB of packed bit columns,
32 levels per tree and 4,096 splits across the result. Rare outcomes can
escape the sample. A greedy split can miss a compact tree. Use the sealed
postcondition to specify any required behavior beyond the observations.

### Fit bit trees in a library

The [self-hosted command](../toolchain/learn/bit_tree/learn.sh) fits a
standalone library with two existing functions in one module. Supply
an unrestricted teacher and a separate target of the same type. They
can use different parameter names. After bootstrapping, try the
[wide record example](#fit-a-memory-in-a-library) with the same private
compiler for optional arrays.

```sh
work=$(mktemp -d)
sh toolchain/maintainer/array-options/build.sh target/toolchain/makoto-seed "$work/dev" check
MAKOTO_BIT_TREE_CHECKED="$work/dev/checked" sh toolchain/learn/bit_tree/learn.sh \
    toolchain/learn/memory/wide/cases --item tone::exact --as tone::preview \
    --samples 512 --max-error 0 --measure-core --out "$work/fitted"
```

The [Makoto fitter](../toolchain/learn/bit_tree/forest.mkt) chooses 32
bits in column 29. The [renderer](../toolchain/learn/bit_tree/render.mkt)
reduces them to `r.signal.level`. For libraries supported by the pinned
compiler, omit the compiler override. Allow 2 through 65,536 training
rows within the limits above. Generated bodies are limited to 262,144 bytes.

The command repeats the fit in a copy of the package, checks the
three panels and runs the library tests and examples. It writes the
changed library and `learn.json` to a new directory. The
`makoto-bit-tree/1` report records the trees in low-to-high bit order,
active columns, panel seeds and row digests. These are runtime checks.
Proof replay and automatic model selection still require the Kamotsu command.

### Measure a record reader

The memory, bit-tree, discovery and numeric representation commands accept `--measure-core`.
The [reader](../toolchain/learn/identity/lower/main.mkt)
uses the locked input accepted by the checked compiler. It supports
one Copy record passed by value or shared reference, a field projection
returning a word, and forwarding calls by shared reference in the same
module. Both the teacher and the emitted function must be supported.
If a requested measurement fails, the command leaves the output directory
absent. Omit the flag for other bodies, including conditional expressions.

In the example above, `learn.json` includes the following fields.

| Field | Value |
| --- | --- |
| `teacher_model` | `sha256:93c6c8fc34b62baa39d7354d73043154a93a806e75bdfcbe4934483ba9ad9313` |
| `validation.teacher_steps` | 10,240 |
| `validation.candidate_steps` | 10,240 |

The digest covers the teacher's executable Core and reachable layouts.
The command checks that rewriting the target preserved the teacher.
The [counter](../toolchain/learn/identity/src/steps.mkt) charges one step
per reached statement, including statements in callees at each call.
Both functions load a field and return it on all 5,120 rows. The original
`tone::preview` forwarded to the teacher and would cost four steps per
row. The totals exclude fitting, extra queries and package tests.

## Learn one discrete action

Use the standalone [action module](../toolchain/learn/action/action.mkt)
to choose a single byte-valued action from an unsigned record. The caller
defines the action IDs and implements any effects. See the
[client and tests](../toolchain/learn/action/study.mkt) for examples.

Pass `action::fit(&rows, &widths, &labels, &mut info)` a row-major
`u64` array, a `usize` width per column, one `u64` label in 0 through
255 per row and a report from `action::report()`. Check individual row
lengths before flattening. On failure the result is `None` and
`info.status` identifies the refusal. On success,
`action::predict(&model, &row)` reads only fields on the selected path.
It returns `None` if a required field is missing.

The fitter accepts 1 to 65,536 rows and widths from 1 to 64. For each
64-bit field it tries comparisons against powers of two before single
bits. These extra tests and any word padding count toward the limits of
131,072 input bits and 64 MiB of packed columns. Each output bit needs
observations covering every combination of its selected inputs. Together
the output bits can select at most 16 tests. Greedy fits sample up to
4,096 distinct projections. The bounded fit uses every projection.
The selected tree has depth at most eight and must reproduce every
original label. Check unseen records separately.

## Choose inputs adaptively

Use `--probes N` when the teacher is expensive and nearby inputs may have
similar responses. The learner prepares the input pool as above and fits the
model using only the measured responses. It queries N distinct row indices.
Both the Makoto learner and `kamotsu learn` have this option.
The learners for [sums and differences](#learn-coordinates-for-generated-code),
[curved boundaries](#learn-a-curved-boundary) and
[rings](#learn-rings-and-nested-boundaries) have their own commands and can
stop early.

```sh
sh toolchain/learn/general/learn.sh examples/learn-general \
    --item exposure::band --as exposure::preview \
    --architecture tree --probes 32 --out "$out/bands"
cat "$out/bands/src/exposure.mkt" "$out/bands/learn.json"
```

This example starts with all 256 possible byte values and follows changes
in the exposure band. The tree must still satisfy every band in the sealed
specification. Two probes leave too little information and the final check
rejects every candidate. For a larger example, `--samples 2048 --probes 32`
uses 32 responses from a generated pool of up to 2,048 rows. With
`--inputs FILE` the pool is the entire file in its original order.

* N must fit in the pool. The range is 2–256. Each probe returns **all** output
  coordinates. Every pool row is type checked and encoded. This can cost
  more than evaluating a cheap teacher directly.
* In `kamotsu learn` probes also support the [fixed feature encoders](#train-on-variable-sized-arguments)
  below. There, `auto` searches numeric models on those features.
  With probes, explicit `gnn`, `fold`, `--hops`, `--hidden-width` and `--keys` are
  incompatible. The ordinary input limits apply before selection.
* The budget covers training queries. Contract checks and `--compare` execute
  the teacher separately, and so do package tests and native timing in
  `kamotsu learn`. Use `--selection static` there to skip timing. The pre-refit split is drawn from adaptively selected
  rows and cannot measure accuracy on an independent population.

The [default sampler](../toolchain/learn/geometry/views.mkt) scales each feature
to its observed range in the pool. It begins near the low corner, then
visits the farthest row. For multiple varying features it compares three
ways to predict the next response, initially giving each a third of the weight.

1. Use the two nearest measured inputs in the full space, weighted by
   inverse squared distance.
2. Interpolate between measured neighbors along each varying coordinate.
   These coordinates share one third of the initial weight.
3. Learn a projection from the input and output covariances and interpolate
   along it. With several outputs the strongest covariance vector defines
   the shared direction. A zero direction uses the full space.

With one varying coordinate, interpolation along that axis suffices. Each
new label reduces the relative weight of poor predictions. The next probe
maximizes the variance of the resulting mixture of neighboring responses,
with a small bonus for distance to the nearest measured input. Every eighth
probe goes to a farthest remaining row. Equal scores prefer earlier rows.
This strategy can miss a narrow spike entirely. The weights describe
predictive performance within this search and carry no coverage guarantee.

You can also call the sampler from your own Makoto code. Use `views::start(&pool, features, budget)`
with 2–65,536 rows of 1–16 features in a flat row-major array. For signed
cells, apply `views::ordered` to each input and label. An invalid shape
or budget returns `None`. Otherwise, read `row = state.next` and stop at
`forms::NONE`. Measure only that row and pass the whole label to
`views::observe(&mut state, row, &label)`. A wrong row or a change in
output width returns false and leaves the request outstanding.
The [geometry learner](../toolchain/learn/geometry/learn.mkt)
uses the scalar interface when it resumes a cut search. The [numeric adapter](../toolchain/learn/numeric_command/lnum_measure.mkt)
uses the same sampler to gather typed arguments and step counts for
`kamotsu learn`.

Inspect `observations.probes` in `learn.json` for the ordered zero-based
`indices`, original pool size, sampling method and final `views`. In the
report of `kamotsu learn` they are under `validation.probes`, with a digest of
the feature matrix.
Axis numbers and projection coefficients use normalized feature order.
`validation.rows_digest` covers the selected rows in measurement order.
For variable inputs `validation.inputs_digest` identifies the original
JSON pool. `validation.exhaustive` is true only if every input in the
finite domain was observed. [Compare equal budgets](../examples/learn-general/README.md#compare-probe-budgets).

## Learn coordinates for generated code

Use the [geometry learner](../toolchain/learn/geometry/learn.sh) for
thresholds on combinations of readings. It is a separate program written in
Makoto. The following command learns a tolerance band from byte pairs. The
generated function takes the absolute value of `5*a - 3*b` and compares it
to 70. The slopes, choice of coordinates and thresholds come from the
observations. The contract is checked separately before publication.

```sh
sh toolchain/learn/geometry/learn.sh examples/learn-geometry \
    --item band::classify --as band::preview --probes 24 --out "$out/band"
cat "$out/band/src/band.mkt" "$out/band/learn.json"
```

Both functions must be in one module and take the same 1 to 16 features, as
separate values, one array or one record from that module. A feature is a
`bool`, `u8`, `i8`, `u16` or `i16`, and together they may have at most
65,536 different inputs. The self-hosted compiler does not accept `bool` in
arrays, or `i8` and `i16` in arrays and records, yet. The output is a `bool`
or an integer of at most 32 bits. The rules for contracts, effects and packages
are those of the [conic learner](#learn-a-curved-boundary). So are the run
over every possible input, `--compare` and `--examples`. A table may have
types with up to 16,777,216 different inputs. The learned function always
matches every observation, so there is no `--max-error`.

The [fitter](../toolchain/learn/geometry/tree.mkt) builds a tree of depth at
most eight on integer [coordinates](../toolchain/learn/geometry/forms.mkt).
It considers individual readings, weighted sums and differences
of pairs, their absolute values and pairwise maxima or minima. With two
features, two distinct labels and up to 256 observations it also infers a
separating direction. For a straight cut, every pair from opposite classes
must be ordered by the same projection. The learner intersects these
constraints for integer coefficients up to 64 in magnitude. For a band
through the origin it tests whether the absolute projections of the two
classes have disjoint ranges, with coefficients up to 16 in magnitude.
Different branches can use different coordinates. Only the coordinates
needed by the selected tree appear in the generated source.

`--probes N` is a cap from 2 to 256 and defaults to 64. The
[sampler](../toolchain/learn/geometry/cuts.mkt) starts at the
lexicographically smallest row and looks for a second response.
It then queries rows where competing cuts disagree, favoring roughly even
splits. Before stopping in two dimensions it also checks other directions
consistent with the observed labels. A third response or a lack of viable
cuts switches to [interpolation](../toolchain/learn/geometry/views.mkt), the
method of the [default sampler](#choose-inputs-adaptively), keeping all
previous observations. `--probes all` calls the original on every input.
The extra work scales with the size of the pool and the number of directions.

In `learn.json`, tree feature indices refer to `model.coordinates`. Each
entry is one linear form (`first`) or the maximum of `first` and `second`.
`probes` records the budget, indices, stopping reason
(`agreement`, `budget`, `interpolation` or `complete`) and number of extra
queries for inferred directions (`refinements`). The `remaining` counts track
the initial set of oriented cuts only. A zero can still leave other directions
to test. Agreement covers the surviving cuts on the pool. An isolated
exception can still be missed. Use a sufficiently strong contract or
`--compare`. See the [examples and exhaustive checks](../examples/learn-geometry/README.md).

## Learn a curved boundary

Use the [conic learner](../toolchain/learn/conic/learn.sh) when two sensor
readings jointly determine a binary decision. It is written in Makoto and
runs separately from `kamotsu learn`. The
[examples](../examples/learn-conic/README.md) include a disk, two ellipses
and a saddle. Each run infers the center, orientation, curvature and cutoff
from observed values. It receives no shape name.

```sh
sh toolchain/bootstrap.sh --snapshot
sh toolchain/learn/conic/learn.sh examples/learn-conic \
    --item rotated::classify --as rotated::preview --probes 48 --out "$out/rotated"
cat "$out/rotated/src/rotated.mkt" "$out/rotated/learn.json"
```

For the rotated ellipse the generated function subtracts 101 and 146 from
the readings, then compares `2*u*u + u*v + v*v` with 6,241. The cross term
tilts the ellipse. The output on the lower side, including equality, is
`model.below`. The other output is `model.above`.

Both functions must be in one module and take the same two features: two
values, a `[u8; 2]` array or a record from that module. A feature is a `u8`,
an `i8` or a `bool`. The self-hosted compiler does not accept `i8` in arrays
and records yet. The output is a `bool` or an integer of at most 32 bits.
Functions with a `requires` clause, effects or `partial` are refused, and so
are packages with dependencies. The target needs an `ensures` clause.
`--probes` allows 2 to 256 calls and defaults to 64.

The learner replaces the body of the `--as` function in a copy of the
package. It compiles the copy with contract checks and runs the function on
every possible input. A broken contract leaves no package. A clause that the
compiler cannot evaluate, such as a quantifier over all integers, is refused.
`--compare` also calls the original on every input. These runs cover the
whole contract but produce no proof certificate. The source prover does not
translate signed 64-bit bodies like the generated one yet.

To learn from labels alone, pass a [table of examples](#learn-from-input-and-output-examples)
with two inputs and one output per row.

```sh
sh toolchain/learn/conic/learn.sh --examples "$out/labels.json" \
    --as gate::open --out "$out/gate"
```

This creates a new library, by default with the function `model::predict`.
It must reproduce every row. Up to four rows become its contract. Outputs
for other inputs are a guess.

The [fitter](../toolchain/learn/conic/curve.mkt) needs at most two observed
responses. One response yields a constant fit. It searches for an integer
center inside the box of possible inputs. For centered readings `u` and `v`
the score is `a*u*u + b*u*v + c*v*v`. The weights are coprime integers with
sum of absolute values at most six. The search excludes singular forms with
`4*a*c == b*b`. The score difference for two observations is linear in the
center coordinates. Opposite labels therefore restrict the possible centers
without testing every threshold at each center. The fitter favors circles,
simple coefficients and the midpoint of the box when several coordinates
fit. It uses the largest observed score on the lower side as the threshold.

The sampler starts near the midpoint and spreads out until it observes a
second response. It tries radial symmetry around the midpoint first, then
probes where feasible curves disagree. On large sets it samples candidate
curves and inputs to choose the next query. Early `agreement` requires
checking every remaining curve and threshold over the complete pool. A third
response or an inconsistent set of measurements rejects the conic search.

The report records `model.center`, `model.weights` in square, product,
square order and `model.threshold`. `probes.remaining` counts feasible
signed weight triples and centers after each observation. One remaining
center can still allow several cutoffs. `budget` means the probe limit was
reached without establishing agreement.

Agreement is conditional on this family. A ring needs two cutoffs. A
fourth-power boundary can match every query and still differ between
queries. Use a strong contract or check unseen inputs independently.
Fitting saves teacher evaluations only when the input processing, search
and separate verification costs are acceptable.

## Learn rings and nested boundaries

Use the [radial learner](../toolchain/learn/radial/learn.sh) when the output
can change several times as two readings move away from an unknown center.
It is written in Makoto and runs separately from `kamotsu learn`. You supply
a probe limit and leave both the polynomial degree and the number of
thresholds open. For example, [this package](../examples/learn-radial/README.md)
includes a frame with two fourth-power boundaries.

```sh
sh toolchain/learn/radial/learn.sh examples/learn-radial \
    --item frame::classify --as frame::preview --probes 48 --out "$out/frame"
cat "$out/frame/src/frame.mkt" "$out/frame/learn.json"
```

The functions, tables, `--compare` and the final check on every input work as
for [curved boundaries](#learn-a-curved-boundary). `--probes` defaults to 96
here, and `--probes all` measures every input. The function can have up to
seven different outputs.

The [fitter](../toolchain/learn/radial/rings.mkt) considers integer centers
`(h,k)` in the box of possible inputs and scores `(x-h)^p + (y-k)^p` for `p`
in 2, 4 and 6. Order the observations by score. Equal scores must have equal
responses. Each response change requires exactly one threshold, up to six.
The same output can appear in several intervals. A single observed response
gives a constant.

The fitter prefers the fewest changes, then a center at the box midpoint
rounded down, then lower degree and smaller squared distance to that
midpoint. Each inclusive cutoff is the last measured score of its interval.
The generated function uses integer products and comparisons. See
`model.center`, `model.degree`, `model.thresholds` and `model.values`.

The [sampler](../toolchain/learn/radial/probe.mkt) tries opposite
points on a line through the midpoint, then asks where plausible models
disagree. If a new measurement forces another threshold, it reconsiders
all centers and powers. With one coordinate left it favors integer radii,
checks adjacent attainable scores and bisects unresolved gaps.

On a complete 256 by 256 grid the radial-v3 sampler starts with the
midpoint and four opposite pairs. If all nine labels agree, it uses
[a learned sequence](../toolchain/learn/radial/plan.mkt)
to look for a thin band. At training time, each new point maximizes the
number of remaining synthetic bands on which it would change the answer.
An unchanged answer removes those bands. The [trainer](../toolchain/learn/radial/cover.mkt)
also accounts for the initial probes falling inside a band. All equal
histories follow the same sequence, so training runs offline. The first
different answer immediately returns control to the usual fitting rules.
Other grid sizes retain the general line and distance sampler.

A `cover` check predicts the first label. Its `alternatives` value counts
synthetic training examples still consistent before that probe, including
any repetitions. These counts guide placement only. They do not restrict
the centers, powers or cutoffs used for fitting. Constant observations
consume the budget and never establish absence of a hidden band.

The [boundary checks](../toolchain/learn/radial/audit.mkt)
also ask which unmeasured points might expose a missing boundary.
The sampler tries other centers and powers that fit the labels with one or two extra
thresholds, up to the six-cut limit. It gives more weight to explanations
with wider ranges of possible radii. When only one coordinate remains,
and again at agreement, it can ask for a point where those alternatives
most strongly dispute a settled prediction. A contradiction raises the
minimum and reopens the search. The sampler also checks the inferred
center and looks for an unobserved ring inside an apparent disk.

`probes.checks` records each such query. `query` counts measurements from
one, `index` counts input pairs from zero with `x` changing fastest and `kind`
is `cover`, `challenge`, `center` or `interior`. Compare `predicted` with
`observed` to see which measurements ruled out the current fit.
`alternatives` counts the competing center and power pairs considered
for a challenge. Every check consumes one probe from the same budget.

`probes.minimum_cuts` and `probes.remaining` record the minimum
number of thresholds and the number of center and degree pairs achieving
it after each measurement. `minimal-agreement` means that all models
with that minimum give the same output on every input pair. A more complex
model can still hide a narrow band or an isolated exception. `budget`
means that acquisition reached its cap. Always use a suitable contract
or independent checks. For a rotated ellipse, use the
[conic learner](#learn-a-curved-boundary) for its cross term.

### Learn a subunit band

Add `--probe-prior subunit --probes 4096` for a function with at most two
different outputs on a complete 256 by 256 grid. Smaller grids are rejected.
Other radial jobs keep the default sampler and 256-probe limit.

The [sampler](../toolchain/learn/radial/band.mkt) uses an
offline sequence until it observes a response different from the first one.
It then tracks bands consistent with the readings, considering both label
orientations, integer centers, powers 2, 4 and 6, widths of one quarter or
one half, and outer radii through 128. It uses quarter steps in radius,
trying sixteenths if no quarter-step candidate remains. Each new measurement
separates the surviving candidates as evenly as possible. When they agree,
the sampler checks the nearest attainable scores on both sides of each
edge. It returns to the ordinary radial search for any remaining differences.
Only observed examples train the emitted function. The usual contract
checks apply. A constant sequence can exhaust the budget and miss a band.

In `probes`, `policy` is `radial-subunit-v1` and `first_difference`
is a one-based query number or null. Each entry in `steps` records the
choice before the answer. The kind is `cover`, `split`, `boundary` or `fit`.
For a split or boundary query, `candidates` counts the remaining bands,
`votes` counts those predicting the second response and `scale` gives
radius steps per unit. These fields are zero for other steps.

The optional `--probe-shift X,Y` adds two offsets in 0 through 255 to the
discovery order, wrapping each coordinate separately. Fitted distances
stay unchanged. Leave this at its default of `0,0` unless you have separate
calibration data. A shift selected on a few functions can miss new bands.

Rebuild the sequence from synthetic examples and compare it with the
checked-in table from the workspace root.

```sh
work="$(mktemp -d)"
sh toolchain/learn/radial/build.sh target/toolchain/makoto-seed "$work/cover" cover
"$work/cover" --subunit | cmp - toolchain/learn/radial/order.mkt
```

### Search for clipped or intact thin bands

Use `--probe-prior clipped --probes 4096` on the same
complete grid for a mix of intact rings and rings crossing one edge.
The [trainer](../toolchain/learn/radial/first.mkt) samples
integer radius parts from 32 through 119 and a mix of quarter and odd
sixteenth phases. It adds fresh simulated rings consistent with the
constant readings after probes 1,024, 2,048 and 3,072. The search uses
the [learned order](../toolchain/learn/radial/clipped.mkt)
until a different reading arrives, then follows the usual subunit rules.
This specialized order can be slower on a wider range of radii and centers.

Budgets above 4,096 continue with quarter turns of that order, skipping
repeats, then an odd stride up to 16,384 probes in total. This fallback
still cannot exclude all hidden bands. The policy in `probes`
is `radial-clipped-v1`. The shift is null and `--probe-shift` is unavailable.

```sh
sh toolchain/learn/radial/build.sh target/toolchain/makoto-seed "$work/first" first
"$work/first" 1572864 97073 0 50 table refresh | cmp - toolchain/learn/radial/clipped.mkt
```

## Train on variable-sized arguments

For ordinary regression the learner runs the teacher on each complete
typed value and fits a model to a fixed list of features. Here `T` is a
boolean or an 8-, 16- or 32-bit integer.

The [self-hosted learner](../toolchain/learn/general/learn.sh) fits a
single scalar result for slices, vectors, rooted graphs and recursive
records with one or two links. Give it two
distinct public functions in the same module. Both must be total, have
matching types, have no effects and declare postconditions in the module's
specification file. Name the existing replacement with `--as`. For example,
after [bootstrapping](../toolchain/README.md), run

```sh
out=$(mktemp -d)
sh toolchain/learn/general/learn.sh examples/learn-shapes \
  --item samples::energy --as samples::preview --architecture affine \
  --inputs examples/learn-shapes/sequences.json --max-error 0 \
  --selection static --out "$out/energy"
cat "$out/energy/learn.json"
```

Choose `auto`, `affine` or, for a sequence, `fold`. This path uses static
selection for latency. The teacher must be independent of the target.
The learner checks every reachable function, including calls in branches
the supplied inputs never visit. It rejects a teacher that calls the
target through a helper. The candidate may call the teacher as a fallback.

The `makoto-dynamic/1` report records the [executable model digests](../toolchain/learn/identity/README.md)
in `teacher_model` and `candidate_model`. The teacher digest must match
before and after fitting. The report includes the selected model's
parameters. For an affine fit, `model.linear.weights` follows
`model.features` in order, including zeroes for unused columns.
The energy example gives length a weight of 2 and sum a weight of 3,
with `model.linear.bias` equal to 0 and `model.divisor` equal to 1.
`model.active_features` lists just the inputs the model reads.

The report also records the digest of the original arguments in
`validation.inputs_digest` and the error measured by running the emitted
function. Before publication
the interpreter reruns the teacher, compares every answer with the original
batch, checks the target on the same arguments and runs the package tests
and examples. The specification stays unchanged. These observations cover
the given inputs only. Native timing and proof qualification remain separate.

The [structured learner](../toolchain/learn/structured_command/lstr_package.mkt)
prepares the training rows, validates each candidate and supplies native timing cases.

| Input signature | Example JSON row | Features |
| --- | --- | --- |
| `&[T]` or Makoto 0.2 `&Vec<T>` | `[7,0,3]` | Length, first, last, minimum, maximum, nonzero count, optional sum and [nine order-sensitive counts](#learn-an-order-sensitive-fold). Empty sequences use zero for each. |
| `&[T], &[u32], &[u32], u32` | `{"nodes":[7,3],"edges":[[0,1],[1,0]],"root":1}` | Node and edge counts, root value, outgoing and incoming degrees, self-loop count, outgoing and incoming neighbor sums |
| Makoto 0.2 `&Node`, `&Box<Node>` or `&Option<Box<Node>>` | `{"value":7,"tail":{"value":3,"tail":null}}` | Scalar fields and presence bits along each observed path through one or two direct `Option<Box<Node>>` links |

Supply an array of 2–4,096 rows using `--inputs FILE`. Repeated dynamic
observations are allowed. The 16 MiB limit applies. Sequences and graphs
also support `--samples N` for repeatable generated workloads. Use your own
rows to cover realistic lengths, neighborhoods and edge cases. A sequence
can have up to 4,096 elements. A graph can have up to 4,096 nodes and 4,096
edges. A data set may contain up to 262,144 sequence elements or graph
values and endpoints in total. Sums are omitted for 32-bit elements so the
running totals fit in a signed 32-bit accumulator.

Graphs use zero-based vertex indices. The runtime arguments are node
values, source indices, destination indices and a root index. A repeated
edge contributes once per occurrence. A self-loop counts in both directions.
Only immediate neighbors contribute to the sums in this table. Two different
graphs can have identical features. Use a [multi-hop network](#learn-a-multi-hop-graph-network)
when those graphs need different answers.

The [linked history](../examples/learn-recursive/README.md) and
[binary tree](../examples/learn-tree/README.md) examples use explicit JSON
objects for nodes and `null` for missing links. Only `--inputs` is supported
for these records. The union of paths across all rows must fit 16 columns,
including one presence bit per optional node. The guarded version delegates
to the teacher for unobserved paths, oversized sequences or graphs, mismatched
endpoint lengths and invalid graph indices. Malformed or oversized training
inputs are rejected. Inspect `model.encoder`, `model.features` and
`model.active_features` in the report. For example, a nullable root gets
its own `root?` column. This lets the model distinguish a missing history
from a present record whose readings are all zero.

For functions with matching exact result contracts, Kamotsu can also try
reading fields or sequence endpoints directly. Proof replay checks the
result on the full contract domain, including deeper nodes or longer inputs.
For some graph scores the generator can combine degree and neighbor sums
in one accumulator. In native mode the guarded version competes with these
variants. See `attempts[].optimization` and the
[comparison driver](../examples/learn-shapes/benchmark.sh).

### Learn an order-sensitive fold

The sequences `[1,2,3,4]` and `[1,3,2,4]` agree on their endpoints, sum,
extrema and nonzero count. Only the second has a drop. For a single shared
slice or vector, `auto` makes the following additional columns available to
numeric models. Use `--architecture fold` to restrict the readout to an
integer affine expression, including simply returning one count.

| Columns in `model.features` | What they count |
| --- | --- |
| `rises`, `drops`, `changes`, `equal_pairs` | Adjacent pairs where the previous value is smaller, larger, unequal or equal to the current value |
| `nondecreasing_pairs`, `nonincreasing_pairs` | Adjacent pairs satisfying ≤ or ≥, respectively |
| `nonzero_runs` | Contiguous blocks of nonzero elements. A nonzero first element starts a block |
| `longest_nonzero`, `longest_equal` | Maximum length of a nonzero block or a block of identical elements, respectively. A block of zeros counts for `longest_equal` |

The [encoder](../toolchain/learn/general/ordered.mkt) counts overlapping
pairs, so a singleton has no pairs. The emitted loop keeps only the state
needed by `model.active_features` and shares a single pass across outputs.
The guarded implementation calls the teacher above 4,096 elements.
Include permutations and several distinct nonzero values when training.
For example, `[0,0,1,0]` and `[0,1,0,0]` still agree on every column.
A rule that reads just the second element cannot fit both exactly.
See the [comparison on longer inputs](learn-ordered-trees.md#sequences).

### Inspect sequence and graph features in Makoto

The [feature reader](../toolchain/learn/dynamic/inputs.mkt) keeps the
original arguments alongside the reductions. To see what the fitter
receives for the two [example tables](../examples/learn-shapes), run

```sh
out=$(mktemp -d)
seed=target/toolchain/makoto-seed
sh toolchain/learn/dynamic/build.sh "$seed" "$out/features"
"$out/features" --rows slice u8 examples/learn-shapes/sequences.json
"$out/features" --rows graph u8 examples/learn-shapes/graphs.json
```

Each result includes the input digest, column names, bounds and one
row per observation in the original order. The digest covers the inputs,
so distinct sequences can share all their features and still have
different identities. The reader accepts `slice`, `vector` and `graph`
with Boolean (`bool`) or signed or unsigned 8-, 16- or 32-bit elements.
The 32-bit types omit sums because the accumulator must fit every prefix
of up to 4,096 elements. Use `--examples` in place of `--rows` and omit the
file to print the generated test inputs.

For a sequence, [ordered search](../toolchain/learn/general/general_search.mkt)
tries a column that matches every label, alongside the usual automatic or
affine proposals. It picks the first match on the training rows and
repeats the choice independently on refit. Minimization keeps its original
feature distances without the nine extra columns.

Run `sh toolchain/learn/dynamic/check.sh "$seed"` to compile and replay
the [emitted loops](../toolchain/learn/dynamic/columns.mkt). The check
compiles `--source` as a fixture with a zero-valued fallback and uses
`--check` to compare each result with the reader's row. Run
`sh toolchain/learn/dynamic/package-check.sh` for complete package fits
and [independent checks at the length boundary](../toolchain/learn/dynamic/fixtures/boundary.mkt).

## Learn a multi-hop graph network

For `fn(&[u8], &[u32], &[u32], u32) -> u8`, use `--architecture gnn`.
The [two-hop example](../examples/learn-graph/README.md) contains a pair of
graphs with identical immediate neighborhoods and different answers. In the
[four-hop relay](../examples/learn-relay/README.md) changing one reading
four edges away changes the answer at the root.

Each vertex starts with its input byte. Every layer simultaneously updates
all vertices using the previous layer's states. Parallel edges contribute
separately and a self-loop uses the old state.

```text
next(v) = clamp(own × state(v) + incoming × sum(state(u) for u → v) + bias, 0, 255)
```

A learned affine readout can combine the initial root value and all its
subsequent states. The fitter observes only the teacher's root outputs.
A deterministic beam search tries integer weights from −2 to 2 and bounded
biases. `--hops N` sets the maximum depth from 1 to 8, defaulting to 3.
The search uses up to 512 stratified rows and stops at the first exact
fit on those rows. Every proposal must meet the error budget on **all**
observed graphs. Automatic selection also considers the one-hop features
above. Inspect `model.layers`, `model.hops` and `model.readout` for a
scalar GNN. For example, the [walk counter](../examples/learn-deep-graph/README.md)
adds the contributions of walks of lengths seven and eight. Seven layers
cannot see a change in a reading eight edges away. Fitting first finds
the vertices that can reach each root within the requested depth.

Generated code uses separate workspaces for graphs with up to 64 and
4,096 vertices. It computes the final update only at the requested root.
The same graph limits and fallback rules apply as in the table.

The [Makoto scalar fitter](../toolchain/learn/structured/scalar.mkt)
also takes [packed graphs](../toolchain/learn/hidden_graph/data.mkt).
Use `fit` for byte labels in the graph headers. The
[two-hop check](../toolchain/learn/structured/scalar_checks.mkt) trains
on chains carrying 0, 36 and 255. The first exact model passes the
unseen value 78 through both edges.

For signed or wider outputs, pass one `i64` label per graph in input
order to `fit_bounded`. Leave the header label at zero. Use the same
[`Bounds`](../toolchain/learn/structured/affine.mkt) with `predict_bounded`.
The lower bound must be at least `i32::MIN` and the upper bound at most
`u32::MAX`. Only the readout uses these bounds. For example, the signed
fit learns `4 + 2*a - b + 3*c` from 16 graphs. Root readings of 10,
202 and 3 give −169 with signed 16-bit bounds.

### Multiple node and edge channels

For node feature vectors of width 1–8 and edge vectors of width 0–8,
give the function one shared `&[u8]` per node channel, then `&[u32]`
sources and destinations and one `&[u8]` per edge channel. For a single
`u8` result, finish with a `u32` root. For other signatures, see
[multiple and per-node outputs](#predict-multiple-values-or-every-vertex).
The two endpoint slices delimit the channel groups.
The original one-channel, no-edge-feature signature keeps its scalar
input format. Otherwise each JSON row contains matrices.

```json
{"nodes":[[12,4],[1,3],[0,0]], "edges":[[0,1],[1,2]],
 "edge_features":[[5,3],[7,9]], "root":2}
```

Each row of `edge_features` belongs to the edge at the same position,
including parallel edges. Omit that key for zero edge channels. The input
budget counts every feature and endpoint. All channel lengths are checked
even if a fitted weight is zero. The [feature example](../examples/learn-features/README.md)
shows the Makoto arguments corresponding to this JSON row.

The fitter learns signed projections for the two feature matrices.
At width one, each vertex keeps one byte of state. Each edge adds a learned offset
to the sender's previous state before clipping the individual message.

```text
state₀(v) = clamp(dot(node_weights, nodes[v]), 0, 255)
message(e) = clamp(state(source(e)) + dot(edge_weights, edge_features[e]), 0, 255)
next(v) = clamp(own × state(v) + incoming × sum(messages into v) + bias, 0, 255)
```

The feature network returns the last root state. The projections are
shared across rounds. Each round learns its own update. Use either
`--architecture gnn` or `auto` with `--inputs FILE` or `--samples N`.
The bounded search uses up to 128 graphs sampled across the answer range
to fit projections and hidden layers. It refits the last update on all
rows and checks all final predictions. The bounded search can miss valid models.
See `model.node_weights`, `model.edge_weights` and `model.layers`.

In the [Makoto example](../toolchain/learn/structured/attribute_checks.mkt),
the sender projects `[4, 1]` to 6 and the edge projects `[3, 8]` to −2.
The root receives 4 and adds its own 2. Run
`sh toolchain/learn/hidden-check.sh target/toolchain/makoto-seed` for
the scalar and attributed checks.

For two-hop models returning only the final incoming update, native
selection also times a version that gathers the required neighborhoods
directly on graphs of at most 16 edges. The `small-graph-gather` attempt
and the standard version must each pass the same checks before timing.

For networks with a scalar state and three or more hops, the
`saturating-scatter` variant can skip the update pass over all vertices.
It applies when each intermediate layer is a clipped sum of nonnegative
messages and the network reads the final root state. Clipping after each
addition gives the same result. The code alternates two byte buffers.

### Vector hidden states

The number of input features and the number of hidden values per vertex
can differ. Use either graph input format above with `--architecture gnn`
or `--architecture auto`. The hidden width and the number of output
channels are independent.

| Width option | Search |
| --- | --- |
| Omitted | Try the existing scalar candidates first. If none meet the error budget, try widths 2, 3 and 4 until one succeeds |
| `--hidden-width 1` | Fit the scalar GNN only |
| `--hidden-width 2`, `3` or `4` | Fit vector GNNs of that width only |
| `--hidden-width auto` | Compare all widths using the same teacher observations and selection policy |

Native selection reserves room within its 16 attempts for the proposal
with the lowest maximum observed error at each width and for one ordinary
reducer when applicable. This includes optimized versions when available.
Ties and remaining slots follow the original latency ranking.

For width W, each vertex holds W bytes. In the equations below, clip
acts independently on each component, limiting it to 0–255. N and E
are the learned node and edge projections. A and B are W-by-W matrices
that can change at each layer.

```text
h₀(v) = clip(N × nodes[v])
m(e) = clip(h(source(e)) + E × edge_features[e])
h_next(v) = clip(A × h(v) + B × sum(m(e) for e entering v) + b)
answer = clip(dot(readout, h_final(root)) + bias)
```

A row of B can subtract two large sums. Clipping the sums before
applying that row would lose the difference. The generated code keeps
wide accumulators when signed terms can cancel. Self-loops and parallel
edges use the same prior states as all other edges. For a four-channel
model with three or more hops and wide sums, allow 80 KiB for the full
graph buffers alone (four byte arrays and four `u32` arrays of length
4,096). The small-stack tree benchmark measures a separate code path.

The [Makoto fitter](../toolchain/learn/hidden_graph/search.mkt) tries
propagation, residual updates and a channel that stores another channel's
previous value. It refines projections and layer coefficients using the
observed outputs. Weights range from −2 to 2, biases from −255 to 255.
The search uses up to 128 graphs for the hidden layers, refits the
readout on every observation and checks the error budget on every row.
It can miss valid models. Inspect `model.hidden_width`, `model.layers`,
`model.readout` and the width and hop count on each GNN trial.

The [fit checks](../toolchain/learn/hidden_graph/fit_checks.mkt) compare
the learned coefficients as well as the predictions on unseen graphs.
In the one-hop example, the sender's two features are `(0, 0)`,
`(7, 0)`, `(11, 3)` and `(1, 9)`. The root labels are 0, 7, 8 and 0.
The fitted model returns 33 at a root whose sender has features `(42, 9)`.
The [input checks](../toolchain/learn/hidden_graph/refusals.mkt) exercise
the same malformed graph in training and prediction. Run
`sh toolchain/learn/hidden-check.sh target/toolchain/makoto-seed` to
include both suites. To compile a fitted network into a standalone
function, see [Generate a graph predictor](#generate-a-graph-predictor).

In the [supply example](../examples/learn-hidden/README.md) two hidden
channels keep supply and demand separate until the last step.
In the [walk counter](../examples/learn-deep-graph/README.md), a single
input reading feeds two channels that track different path lengths.

### Predict multiple values or every vertex

The signature determines where the GNN reads its final state. Keep the
node, endpoint and edge feature slices in the order described above.

| Last argument after the slices | Return type | Prediction |
| --- | --- | --- |
| `root: u32` | `u8` | One byte at the root |
| `root: u32` | `[u8; K]` or a record of K bytes | K values at the root |
| None | `[u8; N]` | One value at each vertex |
| None | Record of K fields of type `[u8; N]` | K values at each vertex |
| None | `Vec<u8>` or `Vec<[u8; K]>` | One byte or K bytes per vertex, with exactly as many rows as vertices |

K ranges from 1 to 8. Records must be ordinary, non-generic `Copy`
structs defined in the function's module. Each field names one channel,
in declaration order. N is the capacity, from 1 to 4,096. Graphs may have
different vertex counts in the same file. For per-node results, omit
`root` from each JSON row and leave all array slots beyond the vertex
count zero in the teacher. Kamotsu rejects training graphs larger than
the capacity and teachers with nonzero padding. The emitted code defers
to the teacher for unsupported input shapes or invalid endpoints.

The [graph outputs example](../examples/learn-outputs/README.md) shows
all three new signatures. All channels share a single message-passing
network. Each output has its own row of signed weights and bias applied
to the final state. The learner scores their combined squared error and
checks `--max-error` on every active byte. One graph counts toward
`validation.exact` only when all its predictions match. Inspect
`validation.exact_coordinates` and `validation.coordinates` to count
individual bytes. Padding is excluded from these counts.

In `learn.json`, look for `model.output_scope` (`root` or `nodes`),
`output_channels`, `output_fields`, `node_capacity` and `readout`.
When the last layer sums nonnegative messages and reads those sums
unchanged, native selection can compare writing directly into the
output arrays with a separate final pass. For an edgeless graph the
emitter can skip propagation if it can establish a constant answer.

Pass `false` for a single root or `true` for every active vertex as the
last argument to both [`search::fit_multi`](../toolchain/learn/hidden_graph/search.mkt)
and [`network::predict_multi`](../toolchain/learn/hidden_graph/network.mkt).
Labels are grouped by graph, then by
vertex, then by channel. Use a single row per rooted graph and one
row per active vertex in index order for all-node prediction.

### Return an owned vector

The [variable-length graph example](../examples/learn-variable-graph/README.md)
returns a `Vec<[u8; 2]>` of supply and demand. Inputs may vary in length
from one to 4,096 vertices, with up to 4,096 edges. By default a row is required
for a vertex with no incoming edges. Vertex i always maps to row i. The
input determines the length, so the network learns only the row contents.
There is no array capacity in the signature and no padding in the output.

For graph and tree vector results, Kamotsu checks the length separately
from `--max-error`. A missing or extra row rejects the observation.
An allocation failure returns an empty vector for a plain `Vec` result.
The learner also recognizes `Result<Vec<u8>, AllocError>` and
`Result<Vec<[u8; K]>, AllocError>` and propagates allocation failure as
`Err(AllocError)`. Only successful results can serve as training labels.
Native selection compares lengths and every active byte, then releases
the owned storage. Spare capacity is excluded from scoring.

Look for `model.variable_length` and `model.output_scope` in `learn.json`.
The `compact-node-buffers` candidate uses smaller temporary arrays for
up to 64 vertices. It can also fuse the final sum into byte buffers when
the model reads them unchanged, and copy a scalar prefix in one operation.

## Learn a recursive tree function

Use `--architecture fold --inputs FILE` on a function taking a shared
`&Node`. The scalar rule returns an 8-, 16- or 32-bit integer.
Other supported outputs are described below. The node can contain
integer or boolean payload fields and one or two direct `Option<Box<Node>>`
links. Automatic selection tries this approach when the teacher or a
function it calls declares a decreasing measure.

The [recursive tree example](../examples/learn-fold/README.md) learns a
saturating sum from trees with at most three levels. Kamotsu runs the
teacher on each subtree. A local model learns to combine the payload, the
children's results and a presence bit for each child. A missing child has
result zero. The learner evaluates the entire tree again using its own
child predictions, rejecting rules that exceed the error budget at any
subtree. See `model.rule`, `model.training_nodes` and `model.subtree_max_error`.

### Carry multiple hidden values through a tree

The [two-total example](../examples/learn-hidden-fold/README.md) has
two leaves that return the same score but produce different scores
when put under the same parent. A parent that sees only each child's
score cannot distinguish them. A vector fold can retain the two
quantities needed to compute the parent score.

Use `--architecture fold --hidden-width 2`, `3` or `4` with a `u8`
result and one to sixteen boolean or integer payload fields of up to
32 bits each. Width 1 selects the scalar rule. Omitting the width tries
the scalar rule first and widens as needed. Use `--hidden-width auto`
to compare every eligible width. The tree determines the number of
steps. The graph option `--hops` does not apply.

```text
state(node) = clip(P × payload(node) + sum(C[j] × state(child[j])) + b)
score(node) = clip(dot(readout, state(node)) + bias)
```

An absent child contributes zero. Each child position has its own
matrix. Every node uses the same matrices, with each channel clipped
to a byte. Only the teacher's scalar score on each subtree is observed.
The [bounded search](../toolchain/learn/hidden_fold/train.mkt) can miss
valid models. Check `model.payload_weights`, `child_weights`, `readout`
and `subtree_max_error` in the report. Generated code packs the hidden
bytes into a single `u32` so one call per child supplies every channel.
The [Makoto fitter](../toolchain/learn/hidden_fold/train.mkt) reads nodes
in postorder. Each row contains the signed payload fields as `u64` bit
patterns followed by one or two child indices. A child must precede its
parent. Use `u64::MAX` for an absent child.

### Return multiple tree scores or a row per node

| Return type | Location | Source of training labels |
| --- | --- | --- |
| `[u8; K]` or a local `Copy` record of K byte fields | Root | Invoke the teacher on each subtree |
| `Vec<u8>` | Every node | One scalar per node in postorder |
| `Vec<[u8; K]>` | Every node | One row of K bytes per node in postorder |

K ranges from 1 to 8. For these signatures `--hidden-width` selects
one to four shared state channels. Each output has its own readout and
bias. The [tree-output example](../examples/learn-tree-outputs/README.md)
uses the same two hidden totals to learn either one score or a pair.
The tree teacher can return every node's label in one traversal. Children
are visited in field declaration order, then their parent. Absent links
produce no row. The final row belongs to the root.

The generated helper appends to one shared output vector and returns the
packed state to its parent. A separate failure value above the largest
packed state prevents a partial result from escaping. Both the interpreter
and the C backend can execute these direct child calls with explicit
stacks. The training depth does not constrain inference depth.

Native selection can also time `reserve-tree-output`. This candidate
requests space for the mean number of nodes per training tree, rounded
up and capped at 64 rows. If the request fails, normal growth still
applies. The emitter skips unused hidden channels only after following
dependencies through every child matrix. It also simplifies identity
readouts and positive differences of two byte channels.

In Makoto, pass the packed nodes and one contiguous row of labels per
node to [`train::fit_multi`](../toolchain/learn/hidden_fold/train.mkt).
Use [`forest::predict`](../toolchain/learn/hidden_fold/forest.mkt) for
one independently owned byte vector per node in postorder. Use
`forest::predict_flat` for the same bytes in a contiguous buffer.
Both return an empty vector for an empty forest with a valid model.
Use `forest::predict_root` for the last node alone.
The [worked examples](../toolchain/learn/hidden_fold/study.mkt)
cover one and two child positions and a signed payload.

To generate a standalone predictor for one tree, pass the network to
[`node_rows::write`](../toolchain/learn/writers/node_rows.mkt). A network
from `train::fit_multi` emits one row per node. A model from
[`tree::fit`](../toolchain/learn/length/tree.mkt) chooses zero to four
copies using the original signed payload. A silent node still computes
the hidden state used by its parent. Copies of each row stay together.

Each input record contains the payload words followed by one or two
child indices. Encode a signed payload with `as% u64` and an absent
child with `u64::MAX`. The generated function accepts one nonempty
tree in postorder. It checks the links and the payload range
(`i32::MIN` through `u32::MAX`) even when the model always emits zero
rows. A unary chain uses constant working space. Binary trees reuse
stack slots as soon as a parent consumes its children.

Set `array` for fixed-width rows or clear it for flat bytes. With
`fallible` set, malformed input or failed allocation returns
`Err(AllocError)`. Otherwise the function returns an empty vector on
failure. Set `optimize` to skip hidden channels that cannot affect a
readout through either child matrix.

Root prediction validates every row, including disconnected subtrees.
It returns `None` on an empty forest, a malformed model or an invalid
row. During validation it measures the largest distance between a parent
and its children. The predictor keeps a circular buffer large enough
for that distance and the current row, capped at the forest size.
On a chain it needs only two rows, even when links alternate sides.

### Depth and training limits

The scalar rule's 16-column limit applies to one node, independent of depth. Training
allows up to 8,192 total nodes and 131,072 node visits across the subtree
queries, subject to the input size and JSON nesting limits. Per-node
teachers skip the separate subtree queries. Inference
uses a private recursive helper when the rule depends on child results.
Its decreasing counter starts at `u64::MAX`. There is no training-depth
cutoff. Both checked and release C lower these calls to an explicit stack
of pending work. The first 32 frames use fixed local storage. Additional
frames use heap pages and are released during traversal. Native call stack
usage is independent of depth. The [interpreter](../toolchain/interp/int_run.mkt)
borrows subtrees and saves pending work on the heap for direct child
folds. Its [execution limits](../toolchain/interp/int_state.mkt) retain
the step budget. An explicit depth limit counts every recursive call.
Use the native proof profile for recursive records.
Proof replay establishes the sealed postconditions.
Test deeper trees independently because a rule that fits every training
subtree can still make errors on larger inputs.

## Learn how many rows to return

Add `--output-length learned` to an unrooted graph or tree model returning
an owned byte vector, a vector of byte arrays, or its fallible equivalent.
Provide ordinary inputs. The learner obtains the sequence of output rows
from the teacher. No masks, node labels or lengths need to be supplied.

The [graph example](../examples/learn-length-graph/README.md) has three
vertices with readings 4, 5 and 9. Its edges are 0→1, 0→1 and 2→0. The
learned function returns `[8, 0]`. Vertex 0 sends two messages while
emitting no row. Vertex 2 emits a row even though its incoming total is
zero. If every reading is below five, the result is empty. In the
[tree example](../examples/learn-length-tree/README.md), a node with
enough supply emits two copies of its pair of subtree totals. The result
can therefore be longer than the input tree.

Using the shell variables from [the setup](#try-an-example), run the
following commands to learn the graph filter and replay its proof.

```sh
pkg=examples/learn-length-graph
"$tools/kamotsu" --package "$pkg" learn \
    --item flow::incoming --as flow::amounts --architecture gnn \
    --hops 1 --hidden-width 1 --inputs "$pkg/inputs.json" \
    --output-length learned --max-error 0 --selection native \
    --prove-equivalent "$pkg/domain.json" --out "$out/filter"
"$tools/kamotsu" --package "$out/filter" learn --check-equivalence
```

Read `model.emission` in `learn.json`. The learned rule tests a single
raw input feature at each vertex or tree node. Feature indices start at
zero and exclude tree links and graph edges. A value below `threshold`
emits `below` copies of the readout. Every other value emits `above`
copies. Each count can range from zero to four. All nodes still contribute
to message passing or the recursive state. Rows preserve vertex order or
tree postorder, including repetitions.

For each pair of counts, the learner computes how many features must
fall below the threshold to account for every training length. It
intersects those constraints across inputs, then fits the state and
readout weights to the aligned rows. Every length must match exactly
even if the byte error budget is positive. If several thresholds fit,
an unseen value between observations can expose a wrong choice. An
all-empty training set yields a constant zero count. Check
`validation.exact_lengths`, `output_rows` and `empty_outputs` as well as
the individual byte errors.

This model cannot generate arbitrary sequences. In particular, two
copies at one node contain the same bytes. A length depending only on
an aggregate across distant nodes may require a different model.

In Makoto, [`graph::fit`](../toolchain/learn/length/graph.mkt) and
[`tree::fit`](../toolchain/learn/length/tree.mkt) take the label bytes
and a row count per input. For trees, also pass the final postorder
index of each tree in the forest. Graph fitting returns one model
per depth. Select one `graph::WORDS` slice for prediction.
Both modules provide `predict_rows` for a separate byte vector per
emission and `predict` for contiguous bytes in the same order.
The [study](../toolchain/learn/length/study.mkt) shows the packed inputs
and training calls.

In the [filter example](../toolchain/learn/writers/vertex_cases.mkt), each
graph has a single edge from the first vertex to the second. The
[label reader](../toolchain/learn/writers/labels.mkt) extracts the rows
and their counts from the interpreter's vectors.

| Vertex readings | Teacher bytes |
| --- | --- |
| 1, 4 | `[]` |
| 3, 5 | `[3]` |
| 8, 6 | `[0, 8]` |

The fitted threshold is 5. On the unseen pair `(2, 12)`, the first
vertex sends 2 but emits no row. The second emits `[2]`. The writer
checks this result against the fitted network and both generated functions.

For a checked Core image, [`row_layout::teacher`](../toolchain/learn/writers/row_layout.mkt)
reads the return type by function index. A rooted graph returning
`[u8; 3]` has three channels. An unrooted graph with that return type
has one channel and room for three vertices. Pass the resolved layout
and the live interpreter value to `row_layout::fixed` or `row_layout::rows`.
Nonzero padding and malformed rows leave earlier labels intact.
The [Core fixtures](../toolchain/learn/writers/layout_check.mkt)
exercise the same declarations in both roles.

For a graph, start [`observe::session`](../toolchain/learn/writers/observe.mkt)
once per checked image. Supply `observe::graph` with the validated
arguments as interpreter tag and data pairs on that session's heap.
The first vertex column determines the active row count. The adapter
checks the teacher call before appending labels. Keep each successful
count alongside the bytes so later comparisons preserve input boundaries.

Run `sh toolchain/learn/hidden-check.sh target/toolchain/makoto-seed`
to exercise the graph and tree length tests with the other hidden-state
studies. The [graph tests](../toolchain/learn/length/graph_tests.mkt)
check that a vertex can send a message even when it emits no rows.
The [gate tests](../toolchain/learn/length/gate.mkt) compare admissible
splits against an independent enumeration of 169 target length pairs.

## Generate a sequence

Use `--output-length sequence` to train on complete output sequences
without aligning their rows to input nodes. Each target returns `Vec<u8>`,
`Vec<[u8; K]>` with 1–8 channels, or the corresponding
`Result<_, AllocError>`. The teacher supplies all rows, including the
empty sequences. The learner needs no output file.

The [handoff example](../examples/learn-sequence-switch/README.md)
starts with a vertex reading of 1 and a loop edge carrying 2. It returns
`[[3, 0, 0], [0, 3, 4], [3, 0, 2]]`. The first two channels exchange
values. The third reads the previous first channel and adds the new
position. A single vertex can produce 255 rows.

For an already fitted decoder, use
[`decoder::predict(&decoder,&context)`](../toolchain/learn/sequence/decoder.mkt)
to get flat bytes in row order. The [handoff planner](../toolchain/learn/sequence/handoff.mkt)
recognizes exchanges between channels when exactly one channel adds the
position and no transition reads it. For an accepted `handoff::plan`,
pass the original first row and an index below the predicted length to
`handoff::project`. It selects the even or odd sources and clips the sum
on the position-dependent channel. The [sequence check](../toolchain/learn/sequence/check.sh)
compares this projection against the recurrent decoder.

Using the [setup](#try-an-example), learn this function and replay its proof.

```sh
pkg=examples/learn-sequence-switch
"$tools/kamotsu" --package "$pkg" learn \
    --item handoff::play --as handoff::preview --architecture gnn \
    --hops 1 --hidden-width 1 --inputs "$pkg/inputs.json" \
    --output-length sequence --max-error 0 --selection native \
    --prove-equivalent "$pkg/domain.json" --out "$out/handoff"
"$tools/kamotsu" --package "$out/handoff" learn --check-equivalence
```

Read `model.pooling` and `model.decoder` in `learn.json`. Each head
computes a weighted sum plus a bias and clips it to a byte.

1. A graph encoder sums each channel of the final vertex states, clipping
   at 255. A tree encoder uses the final root state. Both give a context
   of one to four bytes.
2. For short sequences without a step argument, the length head maps
   the context to 0–255 rows. See [longer sequences](#generate-longer-sequences)
   for automatic promotion. Every training length
   must match exactly, including when `--max-error` allows value errors.
   An empty result skips decoding.
3. The initial heads compute row zero from the context. Each transition
   head takes the context, all bytes of the preceding row and the new
   zero-based index, in that order. Every channel reads the same preceding
   row. The fixed count ensures termination even if the state cycles.

Training uses observed previous rows to fit the transitions. Validation
feeds predictions back into the decoder and scores each complete sequence.
The search tries a bounded set of encoders, small signed coefficients
from −2 to 2 and biases from −255 to 255. An unseen structure may reveal
a poor choice even after a perfect training score. This decoder has a
fixed context and one row of memory. Use `--output-length learned` for a
node-local filter or expansion that should scale beyond 255 output rows.

Native selection can combine the last layer of nonnegative incoming
sums with graph pooling, avoiding the final destination buffers. It still
checks every edge endpoint. For independent updates that add constants,
the candidate may calculate a row directly from its index. Each channel
then moves in one direction, so clipping once gives the same result as
clipping every step. More general transitions use simultaneous updates.

In [Makoto](../toolchain/learn/sequence/sequence.mkt), train with
`sequence::fit_graph` or `sequence::fit_tree`. Pass the input and
model to `sequence::predict_rows` for one byte vector per step or to
`sequence::predict` for contiguous bytes. For consecutive postorder
trees use `sequence::predict_forest` with absolute root indices and
child links. Its offsets delimit each tree's output, including empty
sequences. The [leaf example](../toolchain/learn/sequence/training_tests.mkt)
learns from counts of 0, 1, 3 and 6. On an unseen leaf with value 5 it
returns `[5, 4, 3, 2, 1]`.

## Generate longer sequences

Use `--output-length stream` for lengths up to the target's `usize`
range. The graph and tree encoders and row values still use bytes.
Only the row count uses machine-sized arithmetic. There are two ways
to supply the input.

* For a caller-selected length, add a final `usize` argument to the
  teacher and preview. In the training file add `"steps": 1025` to a
  graph, or wrap a tree as `{"tree": {...}, "steps": 1025}`. The name
  in the file is always `steps`, regardless of the parameter name.
  Vary it during training, including for repeated structures.
* For a length inferred from the structure, keep the original signature
  and JSON. A graph can emit one row per edge or as many rows as the
  sum of a raw vertex feature. A tree can use its node count or a sum
  of payloads. These sums are computed before clipping the hidden state.
  The [clock example](../examples/learn-stream-count/README.md) learns
  `2 * sum(weight) + 1` rows with no step argument.

The [graph example](../examples/learn-stream-graph/README.md) generates
an alternating signal. Two messages of value 2 and five requested steps
give `[4, 0, 4, 0, 4]`. The [tree example](../examples/learn-stream-tree/README.md)
exchanges two output channels on each step. Both train on 0–11, 255,
256, 257 and 1,025 steps. To fit the graph and require a proof for
every input, use the [setup](#try-an-example) and run

```sh
pkg=examples/learn-stream-graph
"$tools/kamotsu" --package "$pkg" learn \
    --item flow::incoming --as flow::amounts --architecture gnn \
    --hops 1 --hidden-width 1 --inputs "$pkg/inputs.json" \
    --output-length stream --max-error 0 --selection native \
    --prove-equivalent all --out "$out/stream"
"$tools/kamotsu" --package "$out/stream" learn --check-equivalence
```

The learner fits `max(0, scale * source + bias)` exactly to the observed
lengths. It tries scales 1 through 4. Lower absolute bias and then
smaller scale break ties, with source order `steps`, node count, edge
count, then raw feature sums. Equal lengths throughout training produce
a constant. Inspect `model.count` in `learn.json` for the chosen rule.
An unseen input can distinguish rules that fit the same data. For a
stop test based on current values, use [learned stopping](#learn-when-to-stop).

`--output-length sequence` promotes a fit to `stream` when the signature
has the extra argument or any training result exceeds 255 **rows**.
Choose `stream` explicitly to fit a wide count from short observations.
The decoder uses the low byte of the new zero-based position, so the
position signal repeats every 256 rows. A changing recurrent state can
span many such cycles. The count never wraps with the position.

Generated Makoto reserves space for the entire vector. Arithmetic
overflow, a negative selected feature or failed reservation takes the
failure path (an empty vector or `Err(AllocError)`). The usual graph
input limits and interpreter step budgets still apply. For eligible
period-two transitions the optimizer substitutes the first row through
two updates and checks that no intermediate value needs clipping
anywhere in the byte input range. It can then emit 16 rows at a time
and copy a final partial block. For a row determined by position alone,
both the recurrent and indexed implementations can omit the hidden-state
computation while retaining input checks and the count calculation. Native selection compares
alternatives that pass the requested proof.

For incremental output, [`stream::fit_graph` and `stream::fit_tree`](../toolchain/learn/stream/stream.mkt)
take a slice of training horizons. Pass an empty slice to fit a count
from the inputs alone. For a graph or a single postorder tree,
`stream::open(&input,&model,horizon,&mut state)` returns the exact
row count and initializes a buffer of `rows::STATE` words. Use
[`rows::next`, `rows::nth`, `rows::last` or `rows::rest`](../toolchain/learn/stream/rows.mkt)
to read, skip, take the last row or collect the remaining rows.
`rows::remaining` returns the exact count for these streams.
`rows::last(&mut state,&mut row)` consumes the remaining rows on success.
It returns false on an empty stream or a short output buffer and leaves
the state unchanged in either case. The [alternating leaf
example](../toolchain/learn/stream/stream_tests.mkt) reads row 256
of 70,000 and collects the remaining 69,743 rows. Skips are relative
to the current position. The reader keeps constant space after encoding.

To own every row separately,
call `stream::predict_rows(&input,&model,horizon)`. It reserves the table
before decoding and returns `None` if allocation fails. For a contiguous
buffer, use `stream::predict(&input,&model,horizon,true)`. Only the position
input to the decoder wraps at 256. A forest restarts the count and decoder
at each tree and records the resulting byte offsets.

## Learn when to stop

Use `--output-length stop` when the decision to emit another row depends
on the decoder's current values. For example, the [graph teacher](../examples/learn-stop-graph/README.md)
starts at the clipped sum of incoming messages. Starting at 6, it emits
`[6, 5, 4]` and stops before 3. The [tree teacher](../examples/learn-stop-tree/README.md)
starts from two totals. Starting at `[7, 2]`, it emits
`[[7, 2], [6, 3], [5, 4]]` and stops when the first value drops to or
below the second. Both can stop immediately and return an empty vector.

After the [setup](#try-an-example), train and replay the tree proof.

```sh
pkg=examples/learn-stop-tree
"$tools/kamotsu" --package "$pkg" learn \
    --item tree::labels --as tree::both --architecture fold --hidden-width 2 \
    --inputs "$pkg/inputs.json" --output-length stop --max-error 0 \
    --selection native --prove-equivalent all --out "$out/stopping"
"$tools/kamotsu" --package "$out/stopping" learn --check-equivalence
```

Use the same input shapes as [long sequences](#generate-longer-sequences).
A trailing `usize` supplies a hard upper limit from the `steps` field.
Without this argument the maximum is 4,096 rows. The limit bounds cycles
on unseen inputs, even if the learned condition never becomes true.
A zero limit always returns an empty sequence on valid input.
Choose a budget appropriate for the available time and memory.

The learner sees only the inputs and the teacher's returned rows.
For each proposed encoder and decoder it generates rows using its own
predictions. Every observed row must pass the continuation test. When an
example ends below the limit, the next predicted row must stop, including
the first row for an empty example. Reaching the limit leaves the next
decision unknown. Include at least one example that ends below the limit.
Include examples on both sides of the expected boundary to distinguish
rules that produce identical training sequences.

In `learn.json`, `model.stop` compares one current row channel with a
constant byte, another channel or an encoder context byte using `<=` or
`>=`. Indices start at zero. The test runs before each emission. The
transition then updates all channels together using the previous row,
the context and the low byte of the next position. Lengths must match
exactly even when a nonzero value error is allowed.

The generated loop reserves space one row at a time after the stop
test. For independent byte translations whose compared operands move
toward each other by one or two units in total, an alternative computes
the exact count from the initial gap. It rounds up, applies the limit
and reserves once. This changes the allocation schedule. Use a finite
domain to let native selection compare the two implementations. The
strict all-input check requires matching allocation effects.

The [Makoto fitter](../toolchain/learn/stop/stop.mkt) takes one limit
per example or an empty slice for the default of 4,096 rows. If every
example reaches its limit, the fitter has no evidence of a natural stop
and returns an empty model. For lazy prediction, call `stop::open` with
a buffer of `guard::STATE` words and read with [`guard::next`](../toolchain/learn/stop/guard.mkt).
Use `guard::rest(&mut state,true,0)` after a prefix to collect the remaining
bytes. `guard::remaining` gives an upper bound until the reader stops.
The first row that satisfies the rule is omitted, even if it is the
initial row. To collect all bytes in one buffer, use
`stop::predict(&input,&model,limit,true,0)`. The
[tests](../toolchain/learn/stop/stop_tests.mkt) check the learned
crossing against every input byte pair. A separate leaf example
learns to count down from 7 through 4 and returns only 7 and 6
when the limit is two.

Use `stop::predict_rows(&input,&model,limit)` to collect a byte vector
per accepted row. The [predicate](../toolchain/learn/predicate/predicate.mkt)
and [full-position](../toolchain/learn/function/function.mkt) modules
provide the same `predict_rows` interface with their respective models.
Pass `None` for the default limit or `Some(n)` for at most `n` rows.
The [row collector](../toolchain/learn/emissions.mkt) keeps each row
independent, including repeated values.

## Learn or supply a stopping predicate

Use `--output-length predicate` to infer a Boolean decision from
returned sequences. The [graph countdown](../examples/learn-predicate-graph/README.md)
stops at 7 **or** 3. Starting at 10 gives `[10,9,8]`. Starting at 2
with a four-row budget gives `[2,1,0,0]` because the countdown passes
neither marker. The [tree decoder](../examples/learn-predicate-tree/README.md)
halts when supply falls to 2 or demand reaches 9. Both models check
the current row before adding it to the output.

After the [setup](#try-an-example), run either example below.

```sh
pkg=examples/learn-predicate-tree
"$tools/kamotsu" --package "$pkg" learn \
    --item tree::labels --as tree::both --architecture fold --hidden-width 2 \
    --inputs "$pkg/inputs.json" --output-length predicate --max-error 0 \
    --selection native --prove-equivalent all-success --out "$out/guard"
"$tools/kamotsu" --package "$out/guard" learn --check-equivalence

pkg=examples/learn-custom-stop
"$tools/kamotsu" --package "$pkg" learn \
    --item flow::incoming --as flow::amounts --architecture gnn --hops 1 \
    --inputs "$pkg/inputs.json" --stop-predicate flow::halt --max-error 0 \
    --selection native --prove-equivalent all --out "$out/custom"
"$tools/kamotsu" --package "$out/custom" learn --check-equivalence
```

### What can be learned

The decision tree can compare two features for equality or order, check
a bit and combine conditions through nested branches. Features include
current output bytes, the original pooled graph or root context, byte
constants and the low byte of the zero-based index. A true leaf stops
the decoder. Inspect the tests and both branches in
`learn.json` under `model.predicate.tree`.

The fitting process uses the [same stopping observations](#learn-when-to-stop)
and requires at least one sequence ending below its limit. A training
set with identical features but opposite labels has no deterministic
solution for that rollout. Search is limited to 1,048,576 decisions,
depth 12 and 511 nodes. A fallback using single bits can represent any
consistent table over eight varying bits. Larger problems may exceed
these limits. For instance, the index feature alone cannot distinguish
positions 0 and 256. Agreement on examples does not establish behavior
elsewhere.

For an OR of reachable tests on independent unit steps, the indexed
implementation computes the first hit in each channel and takes the
earliest one within the budget. Equality markers behind the starting
position are ignored. A byte countdown can copy a long saturated zero
suffix in blocks. The finite proof option lets native selection time
these implementations alongside the step-by-step decoder.

### How to supply an arbitrary rule

`--stop-predicate MODULE::FN` implies `--output-length predicate`.
The [custom graph example](../examples/learn-custom-stop/README.md)
repeats a positive signal up to 512 times.

```makoto
fn halt(a: u8, context: u8, k: usize) -> bool {
    k >= (context as usize) + 257usize || a == 0
}
```

Define a pure, total function in the target module without preconditions.
Pass every current row byte in order, then one to four context bytes,
then the full zero-based `usize` position. The function must return
`bool`. Its signature fixes the context width. An explicit
`--hidden-width` must agree. Helpers must also be pure and free of host
operations and allocation. The predicate can use arbitrary Makoto
computations within this interface. It has no implicit access to the
input graph, tree or output history.

The learner fits the encoder and transitions, runs the supplied function
on its own predicted states and rejects any mismatched decision. A cap
provides no evidence about the next step, so all examples may reach their
caps when the rule is supplied. The generated loop calls the same
function, recorded as `model.predicate.function`. In both modes, a
trailing `steps: usize` or the default of 4,096 limits generation.
A true decision never emits the tested row, and exhausting the limit
makes no extra predicate call.

For individual decisions, [`split::fit`](../toolchain/learn/predicate/split.mkt)
reads the row bytes, context bytes, position byte and stop bit for
each sample. Pass the fitted tree to
[`decision::evaluate(&tree,&row,&ctx,index)`](../toolchain/learn/predicate/decision.mkt).
It checks every branch before evaluating the low byte of the position.
The [exclusive OR example](../toolchain/learn/predicate/predicate_tests.mkt)
uses two row bytes and no context. It stops on `[0,1]` and continues
on `[1,1]`.

The [Makoto benchmark](../toolchain/learn/predicate/study.mkt) calls
[`fit_graph` and `fit_tree`](../toolchain/learn/predicate/predicate.mkt)
for sequences. To collect the bytes of one graph or tree, use
`predicate::predict(&input,&model,limit,true,0)`. The
[tree tests](../toolchain/learn/predicate/predicate_tests.mkt) compare
bulk, row-by-row and lazy decoding with an independent stopping rule.
For lazy reads, pass a four-byte context buffer and `decision::STATE`
words to `predicate::open(&input,&model,limit,&mut ctx,&mut state)`.
It returns the context width. Keep `&ctx[0..width]` and the decision
tree `&model[end..model.len()]` unchanged for [`decision::next` and
`decision::rest`](../toolchain/learn/predicate/decision.mkt), with
`end` from `trials::boundary(&model,4)`. Use `decision::remaining(&state)`
for an upper bound on the remaining rows. A predicate can stop earlier.

The functions `fit_graph_until` and `fit_tree_until` select a
[supplied function](../toolchain/learn/predicate/feedback.mkt) by ID.
That function sees the full position even when the learned byte tests
cannot distinguish two positions. It returns `Some(true)` to stop,
`Some(false)` to continue or `None` to reject the candidate.

To inspect the calls made during fitting, use `fit_graph_observed`
or `fit_tree_observed` with the same arguments and a final
`&mut [u64]` trace. One word suffices to count calls. To retain the
first `n` calls, supply `1 + 5*n` words. The first word counts every
call, including rejected proposals. Each complete record holds the
position, row length, context length, packed row and packed context.
The first byte occupies the low eight bits of each packed word.
The [callback tests](../toolchain/learn/predicate/predicate_tests.mkt)
check that a censored prefix stops without probing another row and
that each forest root starts at position zero.

For a caller-defined rule at prediction time, open a reader with
`predicate::open_until(&input,&model,limit)`. Each successful
`predicate::candidate(&mut reader,&mut row)` returns the full index.
Apply your rule to that index, `&row[0..reader.channels]` and
`&reader.ctx[0..reader.width]`. The caller can keep its own history.
Call `predicate::decide(&mut reader,stop)` once per candidate. Emit
the row only on `Some(true)`. A stop discards the row and closes
the reader. A second decision without a candidate returns `None`.

## Learn a stopping function

Use `--output-length function` to infer **when to stop** from complete
or truncated graph and tree sequences. No predicate source or stop
labels are required. The [graph](../examples/learn-function-graph/README.md)
emits a byte repeatedly. At context 1 it continues at position 2 and
stops at 258. The [tree](../examples/learn-function-tree/README.md)
uses the earlier of two independent deadlines.

```sh
pkg=examples/learn-function-graph
"$tools/kamotsu" --package "$pkg" learn \
    --item flow::incoming --as flow::amounts --architecture gnn --hops 1 \
    --inputs "$pkg/inputs.json" --output-length function --selection native \
    --max-error 0 --prove-equivalent all --out "$out/duration"
"$tools/kamotsu" --package "$out/duration" learn --check-equivalence
```

Each emitted row is a decision to continue. When the output is shorter
than the budget, the next proposed row is a stop, including at position
zero for an empty result with a positive budget. A capped prefix gives
no evidence about the next decision. Fitting needs at least one observed
stop. Inference checks the decision **before** emitting and always
respects the `steps` argument, or 4,096 steps if the argument is absent.

The key is the proposed row, encoder context and full zero-based `usize`
position. The recurrence still sees its low byte. The learner first
tries [affine deadlines and modular tests](#learn-a-stop-rule-for-unseen-states),
then byte comparisons, position bits, equality and position thresholds
with a learned offset from a channel or context.
The tree search allows 63 nodes and depth 12. The decision budget is
1,048,576 observations including terminal states.

If compact search fails, the learner can represent any consistent
finite set of decisions within this budget by storing the terminal
keys. An unseen key continues. Conflicting labels at the same key
cannot be fit. This fallback cannot infer an arbitrary unseen rule or
rescue a missing encoder or row transition. The
[table example](../examples/learn-function-table/README.md) shows
the 16 terminal keys of a modular arithmetic rule. Inspect
`model.function.tree` in `learn.json` for the learned branches or the
sorted `stops` and `default`.

For fixed rows, the compiler can take the earliest matching deadline
or look up the first matching terminal position once and copy repeated
rows in blocks. With a supplied `--stop-predicate` and an indexable
decoder it can scan up to 1,024 positions before reserving. If the
length remains unknown it falls back to incremental generation.
Changing the allocation schedule can affect failure behavior. The
chosen equivalence check runs before native selection.

The [Makoto benchmark](../toolchain/learn/function/study.mkt) measures
both inference paths, a full-position bit test and the table fallback.
For labeled decisions, [`rules::fit`](../toolchain/learn/function/rules.mkt)
reads each sample as four words `[index, packed_row, packed_context, stop]`.
Use the full index and a stop bit of zero or one. Pack bytes starting at
bit 56 and zero the unused low bytes. Pass an empty vector for the fitted program.
`Some(true)` means a fit, `Some(false)` means conflicting decisions or
an exhausted symbolic search, and `None` signals invalid input or
allocation failure. Use [`program::evaluate(&tree,&row,&ctx,index)`](../toolchain/learn/function/program.mkt)
with the original byte slices and full index. Both decision evaluators
return `None` for invalid programs.

Use [`function::fit_graph` and `function::fit_tree`](../toolchain/learn/function/function.mkt)
for trajectories. To read a prefix, call
`function::open(&input,&model,limit,&mut ctx,&mut state)` with a
four-byte context buffer and `program::STATE` words. Use the returned
width for `&ctx[0..width]` and take the guard suffix starting at
`trials::boundary(&model,3)`. Pass both unchanged to the
[iterator](../toolchain/learn/function/program.mkt). Use `program::next`
for individual rows and `program::rest` to collect the remaining bytes.
`program::remaining(&state)` gives an upper bound until the first stop.

For a graph or one postorder tree, call
`function::predict(&input,&model,limit,true,0)` for contiguous bytes
or `function::predict_rows(&input,&model,limit)` for owned rows.
The [trajectory tests](../toolchain/learn/function/trajectory_tests.mkt)
also show how to restart at each root with `function::predict_forest`.

### Write and replay a stopping rule in Makoto

The [rule writers](../toolchain/learn/writers/study.mkt) take the output
of `split::fit` for a predicate or `rules::fit` for a full-position
function. Use `full = false` for the four-word predicate nodes and
`full = true` for the five-word nodes or a terminal table. The position
feature in a predicate repeats every 256 rows. A table key keeps the
entire position.

- [`record::rule`](../toolchain/learn/writers/record.mkt) writes the
  predicate or function object in `learn.json`. Set `steps` for an
  explicit step argument. Otherwise the limit is 4,096. Set `symbolic`
  to include the generalization flag on a full-position rule.
- [`source::expression`](../toolchain/learn/writers/source.mkt) writes
  the right side of a Boolean binding. Supply the row identifiers
  followed by the context identifiers and pass the position name
  separately. Test the result before emitting each row.
- [`plan::indexed`](../toolchain/learn/writers/plan.mkt) checks whether
  the decoder and rule determine the first stop in advance. For an
  eligible plan, `source::count` takes initial row names, context names
  and a limit name. Its function body returns the earliest hit capped
  by the limit. Use the ordinary row loop for a valid rule without a
  plan. A writer returning `None` produced no usable source or record.
- [`threshold`](../toolchain/learn/writers/threshold.mkt) handles a
  four-word comparison from the simple stop learner. Its count writer
  accepts converging operands and rounds an odd gap up when both move.

### Generate a sequence function

Pass a validated decoder and a local function name to
[`loops::counted` or `loops::stopped`](../toolchain/learn/writers/loops.mkt).
The emitted function takes the context bytes in order. For `counted`,
set `byte` to predict the length from those bytes. Otherwise the caller
supplies one more argument for the row count. When one channel adds
the position and the other channels swap or stay fixed, the byte
decoder can write pairs directly from the initial row. The
[planner](../toolchain/learn/sequence/handoff.mkt) checks both phases
and rules out feedback from the stamped channel.

A stopping function takes a limit when `steps` is true and otherwise
tests at most 4,096 rows.
Use `SIMPLE`, `PREDICATE` or `LEARNED` with the corresponding rule
and an empty path. For `CALLBACK`, supply an empty rule and a local or
module-qualified name. The package caller must check the callback's
signature, purity and contracts before using it.

With optimization enabled, a known first hit allows one reservation.
An indexable callback probes up to 1,024 rows. If the probe reaches
that boundary with budget remaining, the function starts again and
reserves one row at a time after each negative test. Use `array = true`
for `Vec<[u8; K]>` or false for contiguous bytes in row order. Setting
`fallible` wraps the vector in `Result` and reports allocation failure
as `Err(AllocError)`. The plain vector returns empty on failure.

### Generate a counted stream

Pass the result of `stream::fit_graph` or `stream::fit_tree` to
[`counts::fitted`](../toolchain/learn/writers/counts.mkt). The generated
function takes the encoded context bytes, packed input and an optional
step count. Its count helper checks the framing and computes the selected
statistic. The encoder remains responsible for validating the graph or
tree. An absent required step count or arithmetic overflow returns
`None` from the helper. A negative offset can reduce a valid count to
`Some(0)`. [`length_record::readout`](../toolchain/learn/writers/length_record.mkt)
writes the count and decoder together in the stream record.

For a complete tree use
[`direct::postorder_tree`](../toolchain/learn/writers/direct.mkt).
Each row contains signed payloads stored as `u64` bit patterns, then
one or two child indices. Use `u64::MAX` for a missing child. The
function requires a single tree in postorder. It checks every payload
and child link even when the predicted length is zero. It computes the
hidden channels used by either decoder head, including dependencies
through both children. A chain needs only its previous state. Binary
trees reuse stack slots as subtrees are consumed.

For a graph, `direct::graph` takes the fitted stream model and generates
a function of the raw columns. It sums the final hidden states into the
context bytes. If the last layer simply adds incoming messages,
`optimize = true` can sum them directly across all edges. A decoder
that depends only on position can skip message passing altogether.
Both paths check column lengths, size limits and both endpoints of
every edge before predicting any rows.

Supply a teacher name to pass malformed inputs back to the original
function. For all-input comparisons, use an empty name so each function
handles failure independently. Generate the reference with
`optimize = false` to retain the full graph traversal. Executing the
two functions on examples does not establish package equivalence.

### Generate a graph predictor

Use [`graph_writer::scalar`](../toolchain/learn/writers/graph_writer.mkt)
for one byte at a selected root. The generated arguments are the vertex
columns, source and destination indices, edge columns and a `u32` root.
Supply the fallback function name and set `gather = false` for ordinary
propagation. For a two-layer model whose second layer reads only incoming
messages and bias, `gather = true` also emits a direct scan for graphs
with at most 16 edges. Larger inputs still use the ordinary path.

Use `graph_writer::multi` for a shared graph with several readouts.
Pass a record type and the field names in readout order. With capacity
`None`, the result contains a byte per field at the root. With
`Some(n)`, omit the root argument. Each field then holds an array of
`n` bytes in vertex order with zero padding. The
[record examples](../toolchain/learn/writers/graph_records.mkt) also
show how to request a plain array for a root or a single vertex column.

For a vector result, pass a multi-output network or a single fitted
`graph::WORDS` model to [`vertices::write`](../toolchain/learn/writers/vertices.mkt).
The network emits one row per vertex. The fitted length model selects
zero to four adjacent copies of each row. Set `array = false` for flat
bytes in vertex, copy and channel order, or `array = true` for
`Vec<[u8; K]>`. Set `fallible = true` for a result carrying `AllocError`.

Supply a teacher name to forward malformed inputs. For independent
comparison, leave the name empty on both sides and set `optimize = false`
on the reference. The optimized function uses small buffers through 64
vertices. It accumulates directly into byte columns when the final
layer sums incoming messages and the readout returns them unchanged.
Other layers keep full sums until the signed update.

Run `sh toolchain/learn/writers/check.sh target/toolchain/makoto-seed`
to compile and replay the generated functions. To inspect the samples,
build the driver in a fresh directory.

```sh
out=$(mktemp -d)
sh toolchain/learn/hidden-build.sh target/toolchain/makoto-seed writers "$out/write"
"$out/write" --records
"$out/write" --source > "$out/rules.mkt"
"$out/write" --loops > "$out/loops.mkt"
"$out/write" --counts > "$out/counts.mkt"
"$out/write" --graphs > "$out/graphs.mkt"
"$out/write" --vertices > "$out/vertices.mkt"
cat toolchain/learn/writers/vertex_replay.mkt >> "$out/vertices.mkt"
"$out/write" --postorder > "$out/postorder.mkt"
cat toolchain/learn/writers/tree_replay.mkt >> "$out/postorder.mkt"
"$out/write" --arrays > "$out/arrays.mkt"
```

The seed executes the flat byte form, including the fallible cases,
and graph records with scalar or fixed-size array fields.
The syntax parser checks fixed-width rows from one through eight
channels and recursive `Option<Box<Branch>>` fields. The seed cannot
yet execute these recursive records or `Vec<[u8; K]>` returns.

These checks exercise the Makoto writers directly. A package using
`--prove-equivalent` still goes through Kamotsu's graph, tree or
sequence emitter and requires the separate equivalence replay.

### Read training inputs and replay checked Core

The [writer check](../toolchain/learn/writers/check.sh) also runs a
separate interpreter suite. Its fixtures assemble Core programs directly.
This lets the interpreter exercise boxed trees and vectors of byte arrays
even when the seed cannot compile those types in a standalone example.

Start an [observation session](../toolchain/learn/writers/observe.mkt)
with the checked image. Use the same image throughout the batch.

* For graph records, arrays and vectors, call
  [`graph_args::read`](../toolchain/learn/writers/graph_args.mkt)
  with the teacher's function index. Pass its column layout and the
  `--inputs` bytes to [`graph_rows::read`](../toolchain/learn/writers/graph_rows.mkt).
  `graph_rows::collect` returns the active labels and row count per graph.
  Parallel edges retain their original feature rows.
* For a borrowed recursive record, use
  [`tree_input::collect`](../toolchain/learn/writers/tree_input.mkt).
  It packs children before their parents. A fixed result labels every
  subtree. A vector result labels the whole tree in one call.
* Use `observe::ALIGNED` for one vector row per node, `observe::LEARNED`
  for up to four per node, or `observe::SEQUENCE` for independent lengths.
  A trailing `usize` step count requires sequence mode. A malformed
  observation rejects the entire batch.

For two vector functions in one checked image,
[`finite::replay`](../toolchain/learn/writers/finite.mkt) takes the teacher
and candidate indices and the [finite domain](#prove-equivalence-to-a-teacher)
as JSON bytes. It returns counts only after both functions agree on every
case. `None` includes an invalid domain, a mismatch or an incomplete check.
The [allocation fixtures](../toolchain/learn/writers/allocation_tests.mkt)
exercise retries, asymmetric reservations, failed contracts and differences
between empty results and allocation errors. Package identity checks and
publication still require the Kamotsu command.

To compare functions in an existing canonical Core file, build
[`learn-replay`](../toolchain/learn/writers/compare.mkt) from the seed.
Use the fully qualified names in that file. The example assumes
`program.core.json` contains `model::teacher` and `model::candidate`.

```sh
out=$(mktemp -d)
sh toolchain/learn/writers/check.sh --build-replay target/toolchain/makoto-seed "$out/learn-replay"
printf '%s\n' '{"kind":"graph","max_nodes":2,"max_edges":1,"values":[0,1],"allocation":"all"}' > "$out/domain.json"
"$out/learn-replay" --cases program.core.json model::teacher "$out/domain.json" > "$out/inputs.json"
"$out/learn-replay" program.core.json model::teacher model::candidate "$out/domain.json" > "$out/report.json"
"$out/learn-replay" program.core.json model::teacher model::candidate "$out/domain.json" "$out/report.json"
```

`--cases` lists the inputs as a JSON array in replay order. It uses the
teacher's parameter types and the same 65,536-input limit as the comparison.
If the domain includes `steps`, each graph or tree appears once per step
count in the supplied order. Allocation paths share an input. Listings
over 16 MiB are refused before anything is printed. This byte limit applies
only to the listing. Listing doesn't run either function or produce an
equivalence report.

The [comparison](../toolchain/learn/writers/comparison.mkt) validates the
program without requiring a main function. It records the vector model
digest of each executable closure, the normalized domain and the counts
from both executions. The last command recomputes the comparison and
requires the exact saved bytes, including the final newline. It succeeds
silently. A refusal exits with status 1 and leaves standard output empty.
When outputs differ, standard error identifies the input, the first
differing row and any allocation failures on that path.
The conclusion covers the declared finite domain in that Core file.
It does not establish which source package produced the file.

## Learn a stop rule for unseen states

Choose `--output-length generalize` to require a symbolic stopping rule
for a graph or tree sequence. The training data contains inputs, including
budgets. The teacher supplies the output rows. The learner infers a rule
from those rows and refuses a model that needs a terminal lookup table.
It can still overfit, so hold out **entire encoder states** when checking it.

| Example | Rule recovered from the training sequences | Held-out interpreter cases | Native states outside training |
| --- | --- | ---: | ---: |
| [Graph](../examples/learn-generalize-graph/README.md) | Stop if the current byte modulo 7 is 3, or when the position reaches `257 + 2 * total`. | 352 | 235 of 256 |
| [Tree](../examples/learn-generalize-tree/README.md) | Stop when the position reaches `263 + 3 * supply + 2 * demand`. | 144 | 65,517 of 65,536 |

For example, a graph total of 1 yields 259 copies of 1 if the caller
allows that many rows. A total of 3 stops before the first byte. Neither
total appears in the training data. Run the following after the
[tool setup](#try-an-example).

```sh
pkg=examples/learn-generalize-graph
"$tools/kamotsu" --package "$pkg" learn \
    --item flow::incoming --as flow::amounts --architecture gnn --hops 1 \
    --hidden-width 1 --inputs "$pkg/inputs.json" --output-length generalize \
    --max-error 0 --selection native --prove-equivalent "$pkg/domain.json" \
    --out "$out/period"
"$tools/kamotsu" --package "$out/period" learn --check-equivalence
cat "$out/period/learn.json"
```

Inspect `model.function.tree` for the learned tests. A `modulo` branch
checks a row or context byte. A `deadline` branch compares the full
position with the offset plus a weighted sum of context and current
row bytes. The learner uses checked integer elimination and accepts
nonnegative byte coefficients. It requires more distinct projections
than fitted parameters. A periodic rule needs at least three distinct
terminal byte values in the same residue class and an intervening
continuation. Every proposal must match all observed stops and
continuations, including truncated prefixes. Compact decision trees
remain available. The search is bounded and can miss valid rules.

Both the learner and the emitted function can compute a first stop in advance when
the guard reads only fixed channels, even if another output channel
changes. A changing operand or a test on the wrapping position byte
requires evaluating the rule during generation. For additive tree
models with nonnegative contributions, the fast implementation can skip
remaining subtrees once all hidden channels have saturated. It keeps
traversing when a channel can still change.

The finite proof covers the declared domain with successful allocation.
The native drivers separately compare every byte context with independent
formulas at selected budgets. For an all-input claim, repeat the command
with `--prove-equivalent all` and a fresh output directory. In both
examples this admits the implementation with the teacher's executable
Core and reservation schedule. Kamotsu excludes the faster bulk
implementation from timing when it cannot prove the requested claim.

In Makoto, set `symbolic` to `true` in [`rules::fit`](../toolchain/learn/function/rules.mkt)
or use [`fit_graph_generalizing` and `fit_tree_generalizing`](../toolchain/learn/function/function.mkt)
on trajectories. The [benchmark](../toolchain/learn/function/generalize.mkt)
trains on even values and checks all 128 odd graph inputs and 16,384
odd tree pairs against [independent formulas](../toolchain/learn/function/holdouts.mkt).
It times individual rows and bulk prediction, including a second
channel that changes at each step until saturation. The
[individual decision tests](../toolchain/learn/function/function_tests.mkt)
cover unseen residues, mixed affine deadlines and conflicting examples.

## Verify optimized models in Makoto

There are two ways to check a hand-written optimization in native Makoto.
Choose the claim first.

| Claim | Example | How to check it |
| --- | --- | --- |
| Two complete models return the same owned rows for matching allocation outcomes | [Graph and recursive forest](../examples/learn-verified-fusion/README.md) | `learn --compare --prove-equivalent all` followed by replay |
| A graph or tree model computes the exact state and first stop on every input | [Pooled sequences](../examples/learn-verified/README.md) | Check the contracts of `graph_equal` and `tree_equal` |
| Pruning a child preserves both totals once both bytes have saturated | [Boxed-tree joint traversal](../examples/learn-verified-boxed/README.md) | Check the projections in `paired::visit` |
| Constant-stack traversal with full or pruned schedules preserves both totals | [Owned boxes](../examples/learn-stack-boxed/README.md) and [indexed trees](../examples/learn-stack-visitors/README.md) | Check each visitor against `forest::total` or `walk::value` |
| Cleanup releases only empty boxes, including after a cutoff | [Owned tree with a height witness](../examples/learn-stack-drain/README.md) | Prove both the active subtree and deferred siblings have finite remaining work |
| Stack pointer movement stays bounded across branches, calls and cleanup | [Native frame check](../examples/learn-stack-bound/README.md) | Verify the normalized ARM64 instruction graph of the measured visitor |
| Reversing child order or skipping subtrees preserves both bytes at every depth | [Independent boxed visitors](../examples/learn-boxed-induction/README.md) | Check `forest::equivalent` |
| Pruning agrees with complete traversal for an indexed tree or a bounded graph unfolding | [Indexed visitors](../examples/learn-inductive-visitors/README.md) | Check `walk::equivalent` |
| A stack-safe scan agrees with a recursive traversal on every tree shape in preorder encoding | [Tree traversal](../examples/learn-verified/traversal/README.md) | Check `traversal::equivalent` |
| Fusing a producer and consumer preserves every output cell when the consumer reads its predecessor | [Adjacent cells](../examples/learn-carried-fusion/README.md) | Check `pairs::equivalent` |
| The carry depends on the entire prefix, including when a scan can stop reading its input | [Saturating prefix sum](../examples/learn-prefix-fusion/README.md) | Check `scan::equivalent` |

For example, a graph's readout can sum destination values and count
nonzero destinations in one pass. A forest can apply the same two
reductions to subtree totals. The following comparison covers the
whole result, including the empty result on allocation refusal.

```sh
out="$(mktemp -d)"
for kind in graph tree; do
    "$tools/kamotsu" --package examples/learn-verified-fusion learn --compare \
        --item "model::${kind}_full" --as "model::${kind}_fast" \
        --prove-equivalent all --out "$out/$kind"
    "$tools/kamotsu" --package "$out/$kind" learn --check-equivalence
done
```

The readout loops differ in Core. The graph gather, recursive visitor,
stop rule and reservation schedule are shared within each comparison.
The resulting `learn.json` records one fusion with two accumulators.
The claim is relative to the checked teacher in that package.

Source contracts also work when the automatic comparison cannot match
the loops. For the fixed-row models, prove the row and its repetition
count before allocating. The [shared writer](../examples/learn-verified/src/repeat.mkt)
then gets identical arguments. Its contracts cover every scalar and
packed word. The pair-shaped writer has length and capacity proofs
and [native tests for both bytes](../examples/learn-verified/owned/README.md).
An incremental reservation schedule from another model needs a separate
allocation argument.

For a loop-carried dependency, state what the carry means at iteration
`i`, what each finished cell contains, and which unread cells must still
hold the producer's values. The checked functions quantify over all
cells. They are reusable source examples and do not add a new inference
rule to the automatic Core comparison. Each linked package includes
native tests and a release benchmark with alternating invocation order.

## Discover a loop invariant

The [Makoto source analyzer](../examples/learn-loop-infer/README.md)
reads a supported loop or loop nest and emits annotated source. The
[transition fitter](../examples/learn-invariants/README.md) is also
available as a library for programs that already collect traces.
Both run as native Makoto. The existing Kamotsu checker validates
the annotated program against its own specification.

For example, [this loop](../examples/learn-loop-infer/fixtures/inputs/feedback.mkt.in)
starts at `5*scale + 7` and updates the carry with
`2*value - 3*tick - 5*scale - 4`. Probing the first transition at
two inputs yields the candidate `value == 3*tick + 5*scale + 7`.
The discovery library checks the coefficients of the successor and
replays all observations. Finally, source verification checks the
actual initialization, preservation, termination, arithmetic and
postcondition. A rule matching both probes can still fail induction.

The [quadratic fitter](../examples/learn-quadratic/README.md) also
discovers **nonlinear invariants**. For the [growth example](../examples/learn-loop-infer/polynomial/inputs/growth.mkt.in),
the increment at step `i` is `3*i - 2*x + 5`. The starting value is
`5*x + 7`. Three transitions suffice to propose

```text
2*value == 3*i*(i-1) + 2*(-2*i*x + 5*i + 5*x + 7)
```

The doubled form avoids rounding. `quad::discover` solves for
the differences and initial line, checks every observation and
checks the coefficients against the update. `quad::direct` evaluates
the resulting polynomial in constant time. The source family uses
`u16` for input and count, `i16` for coefficients and `i64` for the
carry. The increment must be affine in the index and input, and
the incoming carry must have unit coefficient.

[Higher-degree discovery](../examples/learn-higher/README.md)
fits cubic or quartic invariants from five consecutive states beginning
at count zero. The supported scalar loops have a `u16` count, an
`i128` carry initialized to a signed `i16` constant and an increment
that is quadratic or cubic in the loop index. The analyzer accepts
repeated terms and signed coefficients. The
[quartic input](../examples/learn-loop-infer/higher/inputs/quartic.mkt.in)
starts at −7 and adds `-i³ + i² + 4*i - 8`. Discovery yields

```text
12*y == -3*i⁴ + 10*i³ + 15*i² - 118*i - 84
```

[The emitted source](../examples/learn-loop-infer/higher/src/quartic.mkt)
writes the polynomial in Horner form and calls `power::advance` to
prove the next step. The evidence includes the starting state, the
forward difference and replay of every observation. The [direct
forms](../examples/learn-loop-infer/higher/src/direct.mkt) prove
equivalence for all counts, with no rounding on accepted rules.
[`short::prepare`](../examples/learn-higher/cache/src/short.mkt)
can cache the first eight answers when short queries recur.

### Fit a polynomial without a fixed degree limit

Use the [Newton library](../examples/learn-newton/README.md) for a
carry whose increment is a polynomial of the step count. Store the
initial value and its successive forward differences in a table. The
entry at position `k` multiplies the binomial coefficient `C(n,k)`.
A table of width `w` represents a polynomial of degree at most `w−1`.
The width is a runtime input. No new proof rule is needed for a new
degree.

For example, `0, 1, 32, 243, 1024, 3125` are six observations of
`n⁵`. The successive differences at zero are `[0, 1, 30, 150, 240, 120]`.
The teacher starts at zero and its increment has coefficients
`[1, 30, 150, 240, 120]`. This gives two different ways to use the data.

- With observations alone, [`trace::infer`](../examples/learn-newton/trace/README.md)
  selects the degree using a training prefix and checks a held-out
  suffix. Append `7776` to the six observations and hold out the final
  entry. The result is `Some(6)`, a width of six and degree five.
  This establishes agreement on those observations.
- With a teacher, `basis::discover` fits the coefficients, compares
  the initial value and the whole increment table, and checks each
  observation. The [induction proof](../examples/learn-newton/src/basis.proof.mkt)
  gives equality at every natural count. `basis::certified` evaluates
  a checked rule. For the example above, the first unseen count, six,
  returns `Some(7776)`.

The executable uses checked `i128` arithmetic. Insufficient storage,
a mismatched teacher or an overflowing intermediate can prevent a
result. To continue stepping from a prediction, use `basis::predict`
for the full table. When only the first value matters, `basis::scalar`
skips differences above the query count and shortens each subsequent
update. This saves the most work when the degree exceeds the query
count. For a single prediction the fixed seventh-degree example was
faster with its own loop. For a run of adjacent predictions, use
[`forecast::fill`](../examples/learn-newton/window/README.md). It advances
one table and drops columns as soon as they can no longer affect the
last requested value. On four consecutive outputs this was 1.83× as
fast as evaluating the generated seventh-degree loop four times.

[Source discovery](../examples/learn-loop-infer/series/README.md)
recognizes a nested update of a runtime table and loops over
`basis::advance` with literal coefficients. The generated invariant
relates every current entry to the corresponding initial differences.
In the inner loop, the processed prefix is at the next count and the
suffix is still at the current count. `reuse::learn` connects a trace
fit to the generated loop. For explicit scalar products of the index,
the earlier grammar still stops at cubic increments.

### Learn multivariate polynomial invariants

When you have observations on a rectangular grid, use the
[multivariate library](../examples/learn-multivariate/README.md).
Each axis starts at zero, and the first axis varies fastest. The
number of axes and their widths are runtime inputs.

For example, a loop starts at `1 + 2*x` and adds `-3 + 4*x` on each
step. With `x` and the step count `t` each ranging over zero and one,
the grid has shape `[2, 2]` and values `[1, 3, -2, 4]`.

1. `grid::infer` takes differences along both axes, replays the
   training data and checks an outside observation such as `[3, 5]`
   with value 52. Here the coefficients `[1, 2, -3, 4]` represent
   `1 + 2*x - 3*t + 4*x*t`. Use `grid::check` for further holdouts.
2. `grid::predict` evaluates the table at nonnegative coordinates.
   It skips irrelevant differences and uses doubling for linear rows.
   For quadratic rows it pairs increments from opposite ends of the
   sum. Both paths take logarithmic time in a large coordinate.
   Storage grows with the product of the widths. The evaluator can
   fail if an intermediate exceeds the `i128` range.
3. For a proof at every count, give `grid::certified` the teacher's
   initial parameter polynomial followed by the coefficients of its
   increment along the final axis. Here those are `[1, 2]` and
   `[-3, 4]`. Equality of the two tables establishes the recurrence
   by induction. The certified prediction at `[4, 8]` is `Some(113)`.
   A fit that passes only the observations gives finite evidence.

When you have the loop source, [`carrycli`](../examples/learn-loop-infer/mixed/README.md)
can recover a seed `A(x,y)` and increment `B(x,y) + i*C(x,y)` from
signed products of two `u16` parameters and an iteration index. Each
parameter polynomial supports `1, x, y, x², xy, y²`. The emitted
invariant is `2*carry == 2*A + 2*i*B + i*(i-1)*C`. The analyzer
annotates the loop. The separate `gain` and `spread` implementations
evaluate the closed form directly, with equivalence proofs for every
triple of `u16` inputs.

### Learn two coupled loop states

Use the [coupled learner](../examples/learn-coupled/README.md) when
both increments depend on the previous pair. For example, initialize
`(x,y) = (1,2)`. At each step add `2*x + 2*y + 1` to x and
`-2*x - 2*y` to y. Both updates read the same old pair. The first
five states are `(1,2), (8,-4), (17,-12), (28,-22), (41,-34)`.

Give `system::discover` both traces and reserve the last two pairs
for validation. It learns Newton tables `[1,7,2]` and `[2,-6,-2]`,
equivalent to `x = 1 + 6*n + n²` and `y = 2 - 5*n - n²`. At count
ten the prediction is `(161,-148)`.

`system::proves` compares both initial values and every coefficient
of the two update laws, including the implied zero beyond the last
column. The laws can use signed `i8` constant rates on both previous
values and polynomial increments in the count. This check establishes
agreement for every nonnegative count. Holdouts alone give finite
evidence. Use `system::certified` to check the rule and get a prediction,
or `system::window` to compute adjacent pairs with one set of difference
tables. Machine operations can fail on `i128` overflow.

For [source discovery](../examples/learn-loop-infer/coupled/README.md),
`carrycli` also supports a first carry that moves by a constant and a
second carry whose increment is quadratic in the first carry and the
index. A temporary captures the first carry when it is read. In the
examples, moving the read across `x = x - 3` changes the second result
at count one from 2 to 8. The annotations prove both outputs, and
the [direct versions](../examples/learn-loop-infer/coupled/src/direct.spec.mkt)
are equivalent for every `u16` count.

### Choose a model for nonlinear feedback

Both assignments must read the old pair. For example, start at
`(0,1)` and set `d = y − x`, `x′ = d²`, `y′ = d²+d+1`. This gives
`x(n) = n²` and `y(n) = n²+n+1`. Computing `y′` with the updated `x`
would describe a different teacher.

| What you have | Native Makoto entry | What you can establish |
| --- | --- | --- |
| A loop with two simultaneous quadratic updates | [`carrycli` family 12](../examples/learn-loop-infer/mutual/README.md) | Discover two quadratic trajectories and replay the emitted invariants on the loop. The supported grammar and coefficient limits are in the guide. |
| Paired observations and two integer polynomial laws in `x,y,n` | [`law::discover`](../examples/learn-nonlinear/README.md) | Fit and certify both polynomial trajectories for all counts, with arbitrary monomial degrees and a user-selected trajectory degree. |
| A repeating trajectory of signed values and two count-independent polynomial laws | [`periodic::discover`](../examples/learn-feedback/periodic/README.md) | Check the prefix and closing edge once. Subsequent forecasts use a single index calculation. |
| Any deterministic rule on a finite pair of carries | [`orbits::learn`](../examples/learn-feedback/README.md) | Learn the complete transition table, check it against the independent teacher and compile a constant-time forecast for a start pair. |
| Any number of polynomial output laws reading the old state and count | [`many::discover`](../examples/learn-many/README.md) | Fit one row per channel and check the initial values and simultaneous transition for the entire vector. |
| A finite set of signed vectors with arbitrary joint updates | [`channels::learn` and `channels::prepare`](../examples/learn-feedback/many/README.md) | Learn transitions between listed vectors, verify all coordinates and compile the orbit without allocating a Cartesian product. |

For `x′ = y` and `y′ = 1 − xy` starting at `(0,0)`, the trace visits
`(0,1)`, `(1,1)` and `(1,0)` before returning to `(0,1)`. Use the
periodic learner on that trace, or the finite learner for all four
Boolean starting pairs. Failure to find a polynomial trajectory
does not rule out these other representations. A finite prefix
alone cannot determine an unrestricted function on unseen states.
The libraries and `carrycli` are native Makoto examples built with
the existing tools. They add no new `kamotsu learn` command flags.

### Learn more than two simultaneous states

For example, use an initial vector `[0,1,2]` and the following teacher.
All three updates read the same previous vector.

```text
x′ = (y − x)²
y′ = (z − y)² + n + 2
z′ = (y − x)² + 2n + 4
```

The [executable example](../examples/learn-many/src/many.mkt) recovers
`n² + j(n+1)` for channel `j`, using three observations to fit each
row and two to check it. The supplied update laws justify the
all-count induction. The law format can address any old coordinate
and form products of arbitrary degree. The number of channels and
the number of polynomial coefficients per channel are separate
runtime parameters. The fit and prediction functions report failure
when their checked arithmetic cannot represent an intermediate value.

If the next vector comes from thresholds, a discontinuous function
or an arbitrary lookup, use the [sparse dictionary](../examples/learn-feedback/many/README.md).
Provide complete examples for the listed states and an independent
teacher row for each. The proof covers every start in that domain,
including components disconnected from the compiled path. After
preparation a single coordinate costs constant time. Reading the
whole output takes time proportional to the number of coordinates.
Keep the checked data unchanged between queries.

### Predict unbounded nonpolynomial sequences

Some loops never revisit the same full state. Choose the learner
according to what the teacher exposes and how the state grows.

* For a fixed two-channel linear update, [`seq::discover`](../examples/learn-recurrence/README.md)
  fits a shared second-order recurrence, checks the remaining trace
  and proves it for the supplied matrix and initial pair. Starting at
  `(0,1)`, the simultaneous update `(x,y) ← (y,x+y)` predicts
  `(55,89)` after ten steps. The jump routine halves the count at each
  stage. Signed exponentials and oscillations use the same interface.
* For a finite controller that adds a signed vector on each transition,
  [`drift`](../examples/learn-drift/README.md) learns and checks each
  transition. A repeated control state can have different accumulated
  values. For example, alternate adding 1 and 3 from zero to generate
  `0, 1, 4, 5, 8, 9, …`. The prepared predictor skips complete periods
  by multiplying their net increments by the number of passes.
* When the growing value itself controls the branch, [`flip::discover`](../examples/learn-switch/README.md)
  fits two positive gaps. Given `1, −3, 6, −8, 11`, the positive
  branch subtracts 2 from the negated value. The nonpositive branch
  adds 3 to it. The proof covers any starting integer, all counts and
  agreement on signed `i128` overflow. The forecast takes constant time.
* For simultaneous nonlinear updates across any number of channels,
  [`dag::learn`](../examples/learn-iterate/README.md) selects one
  expression per channel from a runtime graph. For example, the
  transition `(x,y) ← (x*y,x+y)` can grow without a finite cycle.
  A held-out transition checks the fit. A separate certificate proves
  equality for all starts and counts when the chosen and teacher
  roots coincide or differ by a supported commutative swap. The
  iterative evaluator computes shared expressions once per step.
* For a controller that can write and revisit arbitrarily many cells,
  [`tape::learn`](../examples/learn-tape/README.md) learns a local
  rule for each control and symbol pair. Its binary counter can carry
  into cells never visited during training. `tape::certified` verifies
  the full table against an independent teacher. The proof covers all
  integer tape positions and all finite step counts. If the next move
  would leave the supplied workspace, the runner stops before that
  move and reports the direction.
* With missing ticks or channels, [`sparse::learn`](../examples/learn-iterate/partial/README.md)
  replays candidate programs on the observed cells of each episode.
  Starting at `(2,3)`, measurements `x(1) = 6` and `x(3) = 330`
  identify `(x*y,x+y)` among four candidates. The learner can then
  recover `y(2) = 11`. With fewer observations, `sparse::estimate`
  answers only when at least one program fits and every fitting
  program agrees on the requested cell. Group measurements from the
  same seed by increasing tick to share evaluation. [`dag::resume`](../examples/learn-iterate/README.md)
  advances from the last verified state. A rewind or seed change
  restarts from the appropriate initial state.
* With gaps in the local rule table, [`patch::learn`](../examples/learn-tape/partial/README.md)
  fits the supported tape actions. `patch::run` pauses before an
  unknown action. Read the control from the cursor and the missing
  symbol at `work[cursor.pos]`. Extend the log and resume at that
  cursor. Consistent additions preserve the
  completed prefix. A sparse index speeds up repeated queries on
  longer logs. For very small logs scanning can be faster.
* For noisy, incomplete time series, [`robust::learn`](../examples/learn-iterate/noisy/README.md)
  accepts intervals on any observed ticks and channels. Omit absent
  readings. Set the maximum number of outliers you can tolerate.
  A unique winner minimizes the number of misses within the supplied
  bank of nonlinear updates. `robust::predict` gives the extrema
  over **all** candidates within budget, with a witness for each
  endpoint. Group readings by episode and order them by tick to
  reuse intermediate states.
* For contradictory tape actions, [`votes`](../examples/learn-tape/noisy/README.md)
  requires a strict majority for an entire action at each key and a
  minimum group size. Missing and disputed keys
  pause execution before the next write. Reuse the checked index
  when the same log serves multiple queries.
* For unknown starting vectors, [`infer::learn`](../examples/learn-iterate/latent/README.md)
  fits one shared nonlinear update and one initial state per episode.
  Supply candidate starting vectors and a log of intervals for each
  episode. For each program, the learner minimizes each episode's
  loss independently and adds the minima. The result distinguishes
  a tie between programs from a tie between starting states.
  `infer::forecast` requires a unique best program and a unique best
  initial state in the queried episode.
* With only sparse output bytes, [`latent::learn`](../examples/learn-tape/latent/README.md)
  searches a finite bank of initial tapes, head positions, controls
  and transition tables. Group readings for shared replay. A tie
  keeps both witnesses. Treat an inconclusive result separately
  from a completed search with no fit within budget.
* To infer a start directly from later samples, use
  [`rewind::learn`](../examples/learn-iterate/recover/README.md) for
  `u(t+2) = F(u(t+1)) - u(t)`. Supply candidate expressions for `F`
  and two consecutive trusted readings anywhere in each episode.
  A single episode can instead use `rewind::consensus` with pairs
  of readings at arbitrary ticks and a strict majority of good pairs.
  Both methods recover starting values without a list or search range.
* For quadratic feedback `u(t+2) = u(t+1)² + k - u(t)`,
  [`bridge::learn`](../examples/learn-iterate/gaps/README.md) uses
  trusted observations two ticks apart. For each candidate `k` it
  retains every compatible sign for the missing middle value.
  Additional interval readings can rule out signs with an outlier
  budget. Check for a unique fit before predicting from one sign.
* When **all readings may be far apart**, choose a model appropriate
  to the observations. [`switching::learn`](../examples/learn-iterate/distant/README.md)
  infers both the start and threshold for a process adding one below
  the threshold and two thereafter. It needs no preset candidates.
  For instance, values 5 and 16 at ticks 2 and 9 imply start 3 and
  threshold 8. Every supplied interval must hold.
  [`skip::learn`](../examples/learn-iterate/spaced/README.md)
  supports outliers and any ordering of readings for finite feedback
  graphs. It scores every possible start in those graphs and can
  jump across missing ticks by repeated squaring. `skip::forecast`
  reports a prediction only if all in-budget fits agree.
* For the coupled update `(x*y + k, x+y + l)`,
  [`couple::learn`](../examples/learn-iterate/unordered/README.md)
  infers both offsets and all possible integer starts from complete
  rows at ticks one and two. For example, `(6,5)` then `(30,11)`
  implies `(2,3)` or `(3,2)` at tick zero. Both predict `(330,41)`.
  No later reading can tell the two orders apart.
* For contiguous emissions from a known or learned tape table,
  [`recover::learn`](../examples/learn-tape/recover/README.md)
  returns an initial control, an interval of head positions and
  constraints on cells. The first emission must identify a unique
  row. Each later emission must identify a unique row within the
  current control. Unread cells can still take any initial value.

### Learning feedback without a list of models

For fully observed states there is no need to assume a polynomial,
tree, periodic orbit or particular form of nonlinear update. Keep the
same meaning for a state across observations. The
[worked comparison](../examples/learn-iterate/compare-feedback/README.md)
runs the following three Makoto libraries on one nonlinear process.
Its sparse reports contain one error and no consecutive measurements.

* **Complete, exact one-step observations.**
  [`mapstate::encode` and `mapstate::learn`](../examples/learn-iterate/freeform/README.md)
  build an index for variable-length byte strings. `mapstate::predict`
  can follow an arbitrary number of recorded transitions up to
  `u64::MAX`, skipping cycles. For a valid start and accepted fit, a
  returned state is forced by the observations. The sentinel
  `next.len()` means two deterministic completions can disagree there.
  For example, `A → B` and `B → C` determine the second state from
  `A`. They leave the third state open.
* **Sparse and possibly corrupt endpoints.**
  [`deduce::solve`](../examples/learn-iterate/consensus/README.md)
  accepts complete `i64` state labels, elapsed times and a global
  outlier budget. Supply the prediction horizon as a sequence of
  delays. A successful answer gives a compatible update table and
  proves the same forecast for every deterministic law within the
  budget. The solver is conservative. It can abstain even if a more
  expensive search would succeed.
* **An estimate at an unobserved scalar input.**
  [`slope::infer` and `slope::predict`](../examples/learn-iterate/envelope-fit/README.md)
  need sorted exact transitions. They infer the smallest slope bound
  compatible with the samples, then return an exact interval, midpoint
  and worst-case error. Only use this prediction if the same slope
  bound is a reasonable assumption between and beyond the observed
  inputs. An arbitrary function can change freely there.

These packages expose native Makoto APIs. See the linked examples for
imports, allocation of scratch slices, failure conventions and paired
benchmarks.

#### When elapsed times are unknown

[Compare three experiments on one feedback process](../examples/learn-iterate/compare-time/README.md).
All three assume a stable deterministic update and fully observed
states. Each makes different use of timing information.

| Available evidence | Native Makoto API | Result |
| --- | --- | --- |
| Just the order of exact observations along one trajectory | [`lapse::learn` and `lapse::reach`](../examples/learn-iterate/untimed/README.md) | Forced recurrence, guaranteed eventual reachability and one compatible update with positive delays |
| Independent reports with inclusive delay intervals, a finite domain and a global error budget | [`gap::learn` and `gap::timeline`](../examples/learn-iterate/jitter/README.md) | Forced or ambiguous elapsed time or forecast, with replayable witnesses |
| Complete one-tick training pairs on a finite domain, then a start and end at an unknown positive delay | [`cadence::calibrate` and `cadence::forecast`](../examples/learn-iterate/clockfit/README.md) | No compatible delay, one delay, or every term of an unbounded progression. Forecasts can still agree when several delays fit. |

Order alone never forces a particular positive-tick forecast on an
open state space. Arbitrarily many hidden steps can separate successive
observations. A learned replay supplies a possible schedule. For bounded
uncertainty, `gap::learn` searches every deterministic update on one to
eight states and accounts for every permitted assignment of delays.
The number of maps grows as `d^d` for `d` states. If multiple observations
share a missing delay, `cadence::synchronize` combines learned maps so
the fitted delay must satisfy both observations. Its storage grows
with the product of their sizes.

#### When both the state and elapsed time are hidden

[Run the three experiments together](../examples/learn-iterate/compare-hidden/README.md).
Several states can give the same reading. In the example, states 0
and 1 both emit zero. With uncertain timing and one bad reading,
every compatible update emits zero one tick later. Two different
successor states still fit. Ask for the quantity you need.

| Evidence available | Native Makoto entry point | What can be learned |
| --- | --- | --- |
| Ordered readings only, unknown sensor and any positive gaps | [`veiled::learn`](../examples/learn-iterate/hidden-order/README.md) | Minimum hidden state count, a compatible machine and delays, and when repeated readings can come from different states |
| Known sensor on 1–8 hidden states, independent delay ranges and an error budget | [`latent::learn`](../examples/learn-iterate/hidden-jitter/README.md) | Whether a hidden state or emission at a requested tick is forced across every map, start and timing. Use `latent::trace` to reconstruct a witness. |
| One-step training for each state, then partial readings with one unknown positive sampling interval | [`latentgap::train` and `latentgap::infer`](../examples/learn-iterate/hidden-clock/README.md) | Every compatible initial state and agreement or disagreement about the next sample, with no delay cap |

The interval search uses dynamic programming over one linked trajectory.
It still considers up to `d^d` transition maps for `d` states. A shared
unknown interval is a different constraint. On a known finite machine,
two positive delays that reach the same first sampled state from one
start produce the same sampled trajectory from that start. Checking
the first `d` delays therefore covers all positive delays. The
order-only learner shows why a smallest machine can explain the log
while leaving every positive-tick forecast undetermined.

#### When the sensor map is unknown too

[Run the joint example](../examples/learn-iterate/compare-blind/README.md).
For the noisy readings `4, 9, 4, 99, 4, 9`, allow one substitution.
Any reading that occurs more than once must be emitted by some state.
With two states, the only possible sensor values are 4 and 9. The
learner tries both assignments, possible starting states, transition
tables and elapsed times. It can predict the next reading even when
the name of the next state is ambiguous.

| Observations and constraints | Entry point | Result |
| --- | --- | --- |
| Ordered `u64` readings, substitution budget and unrestricted positive gaps | [`blind::learn`](../examples/learn-iterate/blind-order/README.md) | Minimum state count, learned emissions and an assignment minimizing errors at that count. Positive-tick predictions remain ambiguous without more constraints. |
| Finite candidate values, 1–8 states, independent delay windows and a shared error budget | [`unsensed::learn`](../examples/learn-iterate/blind-jitter/README.md) | Joint search over sensor maps and nonlinear updates. `unsensed::trace` recovers the sensor, transition table, starting state and elapsed times of a witness. |
| Unsymbolized one-tick transitions and interval readings from one unknown periodic clock | [`shutter::train` and `shutter::infer`](../examples/learn-iterate/blind-clock/README.md) | Feasible hidden starts, delay classes and forecasts with a fixed but unknown `i64` value per state. Recover a map with `shutter::recover` and `shutter::assign`. |

Use the minimum-size result as a modeling choice. A larger machine
may fit the same readings and disagree on the next value. For `d`
states and `m` candidate sensor values the independent-window search
can consider `m^d` sensor assignments and `d^d` transition tables per
assignment. Check the [memory requirements](../examples/learn-iterate/blind-jitter/README.md)
before choosing a domain. With a shared clock and known transitions,
the learner intersects constraints on repeated visits instead of
enumerating the sensor's range.

#### When the number of hidden states is unknown

Use [the 65-state comparison](../examples/learn-iterate/compare-wide/README.md)
to see why repeated readings need not mean repeated states. A binary
sensor emits one marker followed by 64 zeros, twice. Even with one zero
masked, fitting a common sampling period requires 65 states. Keeping
the final 64 gaps at one learned tick forces a marker next. Allowing
one or two ticks throughout admits both binary predictions.

The following Makoto packages use caller-sized slices. State counts
are ordinary indices and need no packed encoding. They model autonomous
finite systems, including nonlinear feedback. From one initial state,
a deterministic finite trajectory is a prefix followed by a cycle.
The sampled orbit can have a different size from the physical system.

| Available observations | Entry point | What the learner returns |
| --- | --- | --- |
| Exact `u64` log, one unknown fixed period | [`wide::learn`](../examples/learn-iterate/wide-order/README.md) | A minimum-size sampled orbit in linear time, with queries for alternative cycle entries and forecasts |
| Masked or interval `i64` readings, one unknown fixed period | [`widegap::fit`](../examples/learn-iterate/wide-clock/README.md) | Minimum size, possible next readings per period and realizable sensor maps up to the supplied state cap |
| Interval readings and independent positive delay windows, no transition calibration | [`wander::learn`](../examples/learn-iterate/wide-search/README.md) | A checked orbit, concrete elapsed times and a fixed sensor range at every state, or a separate budget-exhaustion status |
| Calibrated transitions, independent delay windows and a substitution budget | [`spacedstate::learn`](../examples/learn-iterate/wide-jitter/README.md) | Forecast agreement or competing witnesses with replayable trajectories. Unknown sensor values are allowed on transient states with increasing rank |

For example, when both the update and sensor are missing, allocate a
`Visit` per observation and a `Band` per allowed state. Set the first
gap to zero and pass `wander::learn(&log, &mut path, &mut sensor, fuel, true)`.
Only status 2 gives a verified fit. Status 3 means the search ran out
of visits. This joint search can take exponential time. Prefer a
shared-period learner when the clock supports that assumption. Even
a minimum model need not identify a unique sensor, physical clock or
forecast. See the [worked example](../examples/learn-iterate/wide-search/README.md#example).

#### Learn with polynomial running time

For a single autonomous trajectory, start with
[`layer::learn`](../examples/learn-iterate/wide-search/layer/README.md).
Let L be the log length and C the number of sensor slots. Give the
learner L visits and L × C parent indices. Set `fast` to `true`.
The last three arguments are erased proof values for a competing
explanation, as in the [worked example](../examples/learn-iterate/wide-search/layer/README.md#an-example-with-a-hidden-phase).

```makoto
let m = layer::learn(&log, &mut path, &mut sensor, &mut parents, true, [], [], none);
```

| Condition | Method and guarantee |
| --- | --- |
| Every positive window spans at least as many delays as the maximum number of disjoint readings | [`freefit::learn`](../examples/learn-iterate/wide-search/free/README.md) constructs a minimum cycle or excludes the cap in O(L²) time with L scratch indices. |
| Every delay is fixed | The layered pass follows a single path per candidate. There is no ambiguity from merging paths. |
| Mixed windows | The layered pass costs O(L² + L C⁴) word operations. A merge may forget how readings were assigned to states. |
| Ambiguity with a short window | [`split::learn`](../examples/learn-iterate/wide-search/layer/split/README.md) can resolve more cases with another L samples of scratch space and at most O(L²) layered passes. |

For workloads that mix immediate fits and late decisions, use
[`probe::learn`](../examples/learn-iterate/wide-search/layer/split/probe/README.md)
with the same arguments as `split::learn`. It tries at most 2L exact
row attempts before the layered and split passes and up to 32L more
if both passes still leave the log undecided. The overall running
time remains polynomial. On the [five-reading test set](../examples/learn-iterate/wide-search/layer/split/probe/README.md#direct-independent-comparison)
the layered pass decided 57,369 cases, splitting decided 58,941
and the bounded solver decided all 59,049. A 14-reading example in
the same package still exhausts both budgets.

For that example and other very long gaps, use
[`capped::learn`](../examples/learn-iterate/wide-search/layer/split/probe/capped/README.md). A model with at most C states
can reach every possible destination within the first C allowed
delays. The proof accounts for the initial transient and the
cycle. It shortens only the selected arrival and leaves later
observations unchanged. Supply L scratch samples in `copy`.

```makoto
let r = capped::learn(&log, &mut path, &mut sensor, &mut parents, &mut copy, [], [], none);
```

When C disjoint observations force all C states to be used,
[`bands::learn`](../examples/learn-iterate/wide-search/layer/bands/README.md) can instead narrow a noisy reading
by intersecting it with each packed reading. It takes an additional
L scratch indices after `copy`. Both methods cost at most
O((1 + L C)(L² + L C⁴)) word operations for positive L and C.
They resolve more cases in polynomial time. Neither promises to
decide every combination of hidden states, sensors and delays.

The [delay benchmark](../examples/learn-iterate/wide-search/layer/split/probe/capped/bench/README.md)
checks 455,961 log and cap pairs against independent successor
tables. It resolves all 64 previously open cases in that set.
The [band benchmark](../examples/learn-iterate/wide-search/layer/bands/bench/README.md)
checks a different family with signed intervals and point values.
It resolves 588 previously open cases out of 1,024. For a workload
dominated by immediate fits, the cheaper initial search in
`probe::learn` remains useful.

When adjacent readings reveal the order of uncertain positions,
[`blocks::learn`](../examples/learn-iterate/wide-search/layer/blocks/README.md)
tries to arrange a minimum cycle directly. It assigns disjoint
readings to compatible prefix positions, uses unit transitions to
orient pairs and verifies the resulting path. It needs L scratch
indices and costs O(L²) time, even with many ambiguous pairs.

For harder logs [`pairs::learn`](../examples/learn-iterate/wide-search/layer/split/probe/capped/pairs/README.md)
tries this construction and the one-window pass first. If both
leave the log undecided, each representative of the first arrival
can choose its own second window. After a fit with k states, later
branches need only rule out models through k − 1. This takes two
L-row scratch logs and up to L C parent indices.

```makoto
let r = pairs::learn(&log, &mut path, &mut sensor, &mut parents,
                     &mut outer, &mut inner, [], [], none);
```

The worst-case cost is O((1 + L C)² (L² + L C⁴)) word operations,
independent of the widths of the time windows. The
[two-window benchmark](../examples/learn-iterate/wide-search/layer/split/probe/capped/pairs/bench/README.md)
checks fits and exclusions against an independent cycle enumeration.
The one-window pass decided 3,832 of 4,000 cases, the cycle pass
added 11 fits, and the second window added 22 fits and 135 exclusions.
In the timing runs, `ticket::learn` was faster on the early
fit and one constrained late fit. The new solver was faster on
the hard exclusion and the fit solved by cycle construction.

If a later run reveals the order of earlier readings, try
[`phase::attempt`](../examples/learn-iterate/wide-search/layer/phase/README.md).
For example, a marker and four broad intervals can admit 24 different
orders. A later run of four consecutive distinct values between
markers can determine that order. The solver processes the log
backward to avoid committing to the first admissible delay at each
mask. One suffix pass costs O(L k) for the k-state candidate.
With bounded alignment passes the cycle attempt costs O(L² k).
It verifies any new fit against the original log at the proven
minimum. For the two-window fallback, keep the same scratch
buffers as `pairs::learn` and call `phase::learn`. The
[native comparison](../examples/learn-iterate/wide-search/layer/phase/bench/README.md)
recovered all 1,280 minimum cycles. This includes 30 cases left
open by the two-window search.

```makoto
let r = phase::attempt(&log, &mut path, &mut sensor, &mut parents, [], [], none);
```

To rule out a state cap across fixed delays, use the
[stride filter](../examples/learn-iterate/wide-search/layer/stride/README.md).
For instance, a zero and a one separated by two exact gaps of
one and two ticks cannot be on the same three-cycle once the
transient is over. This remains true if the middle observation is
masked. A different run can exclude each other candidate period.
The filter costs O(L C) word operations and C bands and indices.

```makoto
let ruled_out = stride::excludes(&log, &mut sensor, &mut marks, [], [], none);
```

A false result is inconclusive. `stride::attempt` combines the
filter with cycle fitting and a search over possible returns to
a nonzero state. `stride::learn` adds the two-window fallback.
Use the same buffers as the corresponding `phase` entry points.
For example, `0, 1, 2, 1, 2, 1` at unit delays needs three
states. The first is transient and the last two form a cycle.
The [runnable examples](../examples/learn-iterate/wide-search/layer/stride/src/stride.mkt)
also cover a return inferred across an unknown delay.

On valid inputs with adequate space, status 1 excludes every model
through C and status 2 supplies a minimum fit. Status 3 leaves the
question open. Status 0 indicates invalid input or a failed check.
If a search budget is available, `layer::finish` retries undecided
logs with the exact enumerator. It can still exhaust the budget.
[Encoding binary common superstring](../examples/learn-iterate/wide-search/superstring/README.md)
shows why a polynomial solver that always decides the general case
would imply P = NP.

#### Prove a minimum hidden model or exclude an entire size range

[`stream::learn`](../examples/learn-iterate/wide-search/stream/README.md)
proves minimum size or excludes all sizes through the sensor cap
in **linear workspace**. At unit gaps the sequence `0, 0, 1` needs
three states. The first two states both emit zero, yet the update
has to distinguish them to reach one on the next tick.

```makoto
let m = stream::learn(&log, &mut path, &mut sensor, &mut ids, fuel, true);
```

Give `path` and `ids` one slot per reading. The caller sets `fuel`
in row attempts. Status 1 proves rejection through the cap. Status 2
supplies a minimum-size model. Status 3 means the work budget ran
out. Status 0 indicates an invalid input or failed check. Code that
needs the minimum-size inequality for a particular rival can pass its
path, sensor and model as erased proof arguments to `stream::certify`.
The [unit-gap bound](../examples/learn-iterate/wide-search/unit/README.md)
can skip sizes even when many readings have the same value.

[`ticket::learn`](../examples/learn-iterate/wide-search/stream/replay/README.md)
first checks whether disjoint readings after whole cycles rule out
every possible period. `ticket::verify` checks an existing witness
and replays just the smaller sizes. The [comparison](../examples/learn-iterate/wide-search/stream/bench/README.md)
includes a rejection using 752 bytes of buffer fields, where storing
every branch took another 16,777,088 bytes. Runtime can still grow
exponentially.

To retain the individual rejected branches, use
[`refute::learn`](../examples/learn-iterate/wide-search/complete/README.md).

```makoto
let m = refute::learn(&log, &mut path, &mut sensor, &mut ids, &mut cells, true);
```

Give `ids` and `path` one slot per reading. The sensor length sets
the state cap. The `cells` buffer retains excluded branches for replay.
Status 2 supplies a checked trajectory, sensor map and minimum size.
Status 1 excludes every machine through the cap. Status 3 means the
search needs more space. Status 0 indicates an invalid input or a
validation failure. Treat only statuses 1 and 2 as conclusive.

[`refute::minimum`](../examples/learn-iterate/wide-search/complete/src/refute.proof.mkt)
compares the result with **any** trajectory satisfying the original
`wander::explains` contract. The [packing proof](../examples/learn-iterate/wide-search/packing/README.md)
skips impossible sizes by selecting disjoint sensor intervals.
[Delay representatives](../examples/learn-iterate/wide-search/window/README.md)
preserve each possible destination, even for windows ending at
`usize::MAX`. A certificate must cover all remaining branches.
This can take exponential space. The [native driver](../examples/learn-iterate/wide-search/complete/bench/README.md)
compares both modes with exhaustive small machine enumeration.

For calibrated transitions, the [optimized irregular-gap learner](../examples/learn-iterate/wide-jitter/README.md)
now shares propagation across destinations and skips complete cycles.
The previous optimized schedule remains available with `fast=false`.

#### When the data support a more specific assumption

Choose by what each observation measures. The following Makoto
learners construct their own update rules. None takes a proposed
expression, transition graph, starting-state bank or fitted depth.

| Observation | Learner | What the result tells you |
| --- | --- | --- |
| Exact scalar transitions `x → y` | [`law::learn`](../examples/learn-iterate/discover/README.md) | Finds the lowest-degree integer polynomial supported by distinct sorted inputs. Six transitions can recover `x² − 2`. Keep the knots with the coefficients. |
| Pairs `(x,y)` with a range for `z` | [`partition::learn`](../examples/learn-iterate/induce/README.md) | Builds a decision tree for `(x,y) → (y,z)`. A leaf reports the intersection of the observed ranges routed there. Stop a deterministic rollout when more than one value remains. |
| Binary readings at irregular ticks | [`orbit::learn`](../examples/learn-iterate/infer-states/README.md) | Infers a transient and cycle under a disagreement budget. `orbit::predict` can abstain when the data leave alternatives. |

A timestamp gap of three describes three updates. Feeding those endpoints
to a single-step learner changes the question. Use the binary orbit
learner for sparse binary traces. The other two learners take transitions
which may come from separate episodes. The polynomial guarantee about
unseen states requires a degree bound on the teacher. The
[ambiguity proof](../examples/learn-iterate/discover/src/law.proof.mkt)
constructs another polynomial that agrees on every observation and
differs at every unobserved input.

These proofs use mathematical integers. Runtime values and workspace
are bounded. Keep a checked model tied to its teacher and respect
failure returns for unsupported arithmetic. A finite trace alone
cannot justify an arbitrary future update.

### Generate and check annotations locally

The analyzer also accepts affine integer feedback on `u32` arguments,
a clipped prefix sum and a preceding-cell update. The [grammar and CLI instructions](../examples/learn-loop-infer/README.md#supported-input)
describe the supported forms. Here is a complete local example using
the existing tool directory. The output path is distinct from the input.

```sh
set -e
root="$(mktemp -d)"
for part in learn-invariants learn-quadratic learn-higher learn-newton learn-loop-infer learn-loop-infer/cli \
            learn-loop-infer/fixtures learn-loop-infer/polynomial learn-loop-infer/higher \
            learn-loop-infer/series learn-loop-infer/mixed learn-loop-infer/coupled learn-loop-infer/mutual; do
    mkdir -p "$root/$part"
    cp -R "examples/$part/Kamotsu.toml" "examples/$part/src" "$root/$part/"
done
cli="$root/learn-loop-infer/cli"
demo="$root/learn-loop-infer/fixtures"
"$tools/kamotsu" --package "$cli" build --release --native-proofs --unreviewed
"$cli/target/release/carrycli" examples/learn-loop-infer/fixtures/inputs/feedback.mkt.in > "$root/proposal.mkt"
cp "$root/proposal.mkt" "$demo/src/feedback.mkt"
"$tools/kamotsu" --package "$demo" check
"$tools/kamotsu" --package "$demo" test --native
poly="$root/learn-loop-infer/polynomial"
"$cli/target/release/carrycli" examples/learn-loop-infer/polynomial/inputs/growth.mkt.in > "$root/growth.mkt"
cp "$root/growth.mkt" "$poly/src/growth.mkt"
"$tools/kamotsu" --package "$poly" check
"$tools/kamotsu" --package "$poly" test --native
high="$root/learn-loop-infer/higher"
"$cli/target/release/carrycli" examples/learn-loop-infer/higher/inputs/quartic.mkt.in > "$root/quartic.mkt"
cp "$root/quartic.mkt" "$high/src/quartic.mkt"
"$tools/kamotsu" --package "$high" check
"$tools/kamotsu" --package "$high" test --native
series="$root/learn-loop-infer/series"
for item in project seventh; do
    "$cli/target/release/carrycli" "examples/learn-loop-infer/series/inputs/$item.mkt.in" > "$root/$item.mkt"
    cmp "$root/$item.mkt" "$series/src/$item.mkt"
done
"$tools/kamotsu" --package "$series" check
"$tools/kamotsu" --package "$series" test --native
mixed="$root/learn-loop-infer/mixed"
for item in cross squares; do
    "$cli/target/release/carrycli" "examples/learn-loop-infer/mixed/inputs/$item.mkt.in" > "$root/$item.mkt"
    cmp "$root/$item.mkt" "$mixed/src/$item.mkt"
done
"$tools/kamotsu" --package "$mixed" check
"$tools/kamotsu" --package "$mixed" test --native
coupled="$root/learn-loop-infer/coupled"
for item in before after; do
    "$cli/target/release/carrycli" "examples/learn-loop-infer/coupled/inputs/$item.mkt.in" > "$root/$item.mkt"
    cmp "$root/$item.mkt" "$coupled/src/$item.mkt"
done
"$tools/kamotsu" --package "$coupled" check
"$tools/kamotsu" --package "$coupled" test --native
mutual="$root/learn-loop-infer/mutual"
for item in lift fall; do
    "$cli/target/release/carrycli" "examples/learn-loop-infer/mutual/inputs/$item.mkt.in" > "$root/$item.mkt"
    cmp "$root/$item.mkt" "$mutual/src/$item.mkt"
done
"$tools/kamotsu" --package "$mutual" check
"$tools/kamotsu" --package "$mutual" test --native --sanitize
```

The [optimized functions](../examples/learn-loop-infer/fixtures/src/faster.mkt)
replace feedback with direct evaluation, read a predecessor directly
or fill the saturated suffix. Short scans accumulate unclipped sums
and cap each stored value separately. The equivalence functions compare
the complete mutable outputs or the returned scalars.
[`direct::equivalent`](../examples/learn-loop-infer/polynomial/src/direct.mkt)
proves the direct evaluations against both generated quadratic loops.

## Choose a stack-safe traversal

The following visitors compute the same two-channel saturating sum.
A visitor can stop scoring before the depth cutoff once both channels
reach 255. The cleanup work depends on who owns the nodes.

| Input | Call | Space and ownership |
| --- | --- | --- |
| [Owned `Box<Tree>`](../examples/learn-stack-boxed/README.md) | `forest::full`, `forest::fast`, `forest::right_first` | Reuses node links for deferred siblings, then releases the tree iteratively |
| [Owned tree with checked cleanup](../examples/learn-stack-drain/README.md) | `forest::full`, `forest::fast`, `forest::right_first`, `forest::dispose` | Supply an erased upper bound on the entire height, including skipped subtrees |
| [Reusable `Box<Tree>` pool](../examples/learn-stack-reuse/README.md) | `pool::join`, `pool::consume` | Reserves one free box per parent and reclaims cleared nodes through their own links |
| [Compact records in an arena](../examples/learn-stack-arena/README.md) | `arena::run` | Reserves space in an existing pool, uses two slices for traversal, erases the reservation and restores the cursor |
| [Shared subtrees in a forward-linked DAG](../examples/learn-stack-dag/README.md) | `dag::predict` | Computes each node once in reverse order, uses caller-owned storage and clears the workspace on exit |
| [Borrowed indexed nodes](../examples/learn-stack-visitors/README.md) | `dfs::full`, `dfs::pruned`, `dfs::reverse`, `dfs::compact`, `dfs::stream` | Uses two zeroed `usize` slices with one slot per depth level, restored on return |

The owned visitor can skip accumulation but must still free every box.
The indexed visitor leaves the input available for another prediction.
`dfs::compact` follows the first unary path without writing frames.
At a fork it considers whether the right child can close both totals,
then transfers the partial sums to the general stack traversal.
`dfs::stream` keeps the active child in locals at subsequent forks as
well. It saves only deferred siblings and clears the live prefix of
both scratch buffers at a cutoff.

Use `learn-stack-drain` to release boxes to the system heap when the
constructor can prove a height bound. For example,
`forest::fast(tree, 1, 3)` scores only the root and releases the
whole tree of height at most three. The proof tracks all remaining
boxes, including those below the scoring cutoff. Every release has
two empty child links and the loop exits with no pending subtree.
The older two-argument visitor retains its machine-sized cleanup
counter.

To include allocator internals with actual boxes, start with a supply
of empty nodes. `pool::join` pops one node and gives it the two child
trees. On exhaustion the children and pool stay intact.
`pool::consume` returns every visited box to the free list, clearing
payloads and links even after both scores saturate. It needs an
erased height bound and a count of available boxes. The optimized
schedule immediately recycles a parent with at most one child.
Keep the pool for the next prediction or dismantle it iteratively.

For compact records use `arena::run`.
It takes one pool slot per compact record and one slot per depth
level in each of two scratch slices. If capacity is insufficient the
reservation fails without modifying the pool. On success the caller
can reuse the slots immediately, including after early saturation.

The [frame checker](../examples/learn-stack-bound/README.md) in
`--closed` mode follows each reachable call and rejects unknown
targets. On the measured macOS ARM64 build, allocating a boxed
parent around two supplied trees, scoring it and reclaiming all boxes
takes at most **16 bytes** of stack from entry. The repeated construction
benchmark, including pool exhaustion, uses at most **112 bytes**.
The additional `--pool` check validates the stack accesses in that
second entry. The corresponding bounds are **160 bytes** for arena
allocation and scoring and **256 bytes** for indexed dispatch.
The system-backed boxed visitor has a **128-byte** bound through the
Makoto release wrapper up to the macOS `_free` stub. Provisioning and
dismantling the pool, host allocator internals, callers and recursive
audits are outside the pooled bounds. The results depend on the
binaries, trusted S0 lowering, listing decoder and normal call and
return behavior.

For the installed macOS allocator, [`syscli`](../examples/learn-system-stack/README.md)
extends the owned visitor analysis through selected Nano and XZone
implementations. It reports 160–224 bytes from the visitor entry on
the decoded `free` paths, depending on dispatch. These numbers assume
the named zone and exclude work beyond unresolved transfers. The
default strict check rejects this system image. Open paths require
an additional, independently established bound. To compare actual
per-query system allocation with keeping boxes between predictions,
run [`heapbench`](../examples/learn-stack-reuse/heap/README.md).
Both timings include initial provisioning and final shutdown.

For checked reserve refill and release callbacks, run
[`callbackbench`](../examples/learn-stack-reuse/callbacks/README.md).
The two-turn entry covers both handlers, an exhausted request while
the tree is live and cleanup. On this release its closed bound is 176 B.
That entry assumes a preallocated reserve.

[`walkcli`](../examples/learn-stack-walk/README.md) follows allocator
callbacks and slow paths using named sets of possible targets. Its
matched-call proof covers nested calls inside the supplied bodies.
Use the default mode to require closure. `--visible` separately reports
where evidence stops, including logging hooks and system calls. The
binding set is an explicit deployment assumption. Neither a successful
test run nor a supplied hypothetical byte allowance certifies an
unknown callback.

[Bounded diagnostic hooks](../examples/learn-stack-reuse/hooks/README.md)
add missing-provider fallback, rejected reentry, and a fixed event
buffer to the reserve example. The measured batch has a closed 208-byte
bound including cleanup. [Transfer analysis](../examples/learn-stack-walk/transfers/README.md)
distinguishes the user stack from the supervisor stack. It checks
the saved user depth and continuation across a supervisor call,
keeps terminal traps separate, and refuses unresolved user hooks by
default. A bound for an actual kernel handler needs separate evidence.
[The paired stack example](../examples/learn-stack-walk/handlers/README.md)
combines two certified graphs with checked [address ranges and a guard](../examples/learn-stack-regions/README.md).

For actual handler bodies, [`kernelbench`](../examples/learn-stack-kernel/README.md)
checks a pinned arm64e XNU image. Four identity handlers close with
a 16-byte user wrapper budget and zero additional kernel displacement
from the selected handler entry. Twelve others remain conditional.
For example, `ulock_wait` reaches 256 visible kernel bytes with 30
open direct sites. Entry glue, nested interrupts and those remaining
calls need independent bounds.

For those twelve slots, [`routes::audit`](../examples/learn-stack-routes/README.md)
checks twenty specific cases using observations from the invocation
and the matching image files. For example, an ordinary `thread_selfid`
call through the reviewed pthread provider needs 32 additional bytes.
The shared-page rejection path in `ulock_wait` needs up to 880.
A successful check returns the mode and a reusable stack graph.
[The identity example](../examples/learn-stack-identity/README.md)
also proves a 48-byte limit for the four modeled ordinary returns
and checks the object placement required to bypass diagnostics.
The unrestricted cases still have open calls. These examples rely on
accurate observations, the stated runtime bindings and the reviewed
translation of the image.

To retain both branches at every conditional, use
[`routes::explore`](../examples/learn-stack-routes/paths/README.md).
The twelve graphs need 32–912 bytes locally, plus any outstanding
callee or trap costs where they occur. `paths::summarize` checks
the costs against the site list and computes one reusable peak.
Strict mode rejects all twelve because transfers remain open.
[The diagnostic example](../examples/learn-stack-diagnostics/README.md)
shows a cycle that retains 496 bytes per reentry in the identity
graphs. A fixed bound requires a separate argument limiting such
reentries. The model leaves their runtime feasibility open.

[`nest::safe`](../examples/learn-stack-diagnostics/reentry/README.md)
derives such a limit under a counter and helper-return contract.
For initial counter zero and threshold four, at most three retained
reentries are admissible. The resulting allowance is 2,352 bytes
before adding the live stack and the independent allowance for
external work. This includes 128 bytes for the helper. The checker
validates the phase changes on all four normalized identity graphs.
The correspondence to actual counter reads, callee behavior and
available kernel stack remains a separate obligation.

[`ledger::verify`](../examples/learn-stack-diagnostics/helpers/README.md)
checks the modeled admission helper and a shared graph of supplied
callee bodies. Bind every direct call and each of the 23 nested
calls to the corresponding entry. After successful verification,
`ledger::fits` uses the resulting peak for the same graph and bindings.
At a limit of four with an initial count of zero, 32 live bytes,
a 48-byte direct callee and a 64-byte nested callee, 2,448 bytes
suffice. One byte less fails the capacity check. The proof covers
arbitrary matched execution prefixes of this model. Mapping the
calls, memory behavior and available stack to a running XNU kernel
still requires independent evidence.

For the reviewed T6020 file, [`envelope::verify`](../examples/learn-stack-diagnostics/pinned/README.md)
checks 610 caller instruction positions and the 146-word admission
helper, including the direct call linking them. Use `envelope::batch`
to check several proposed stack capacities while holding the same
immutable image. The 128-byte helper frame and its ordinary restoration
follow from the projected instructions. The bound still depends on the
memory contract and the other direct and nested callees. Verify the
whole file digest before relying on this build-specific result.

The [next 38 calls](../examples/learn-stack-diagnostics/calls/README.md)
have checked local frame bounds for all 15 direct and 23 nested sites
in that file. `span::infer` verifies every reachable local step and
records how much stack remains live when a transfer leaves the body.
Two sites in each group have no such transfer. The
[chain checker](../examples/learn-stack-diagnostics/calls/README.md#following-calls-beyond-the-first-body)
closes one more direct site by checking children. The
[frame-pointer proof](../examples/learn-stack-diagnostics/calls/README.md#checking-a-restore-from-the-frame-pointer)
closes another nested site. All 32 remaining sites reach a transfer
that needs independent evidence. More layers of ordinary calls
cannot by themselves discharge those obligations.

Use `chain::solve` to account for the active callees, `chain::combine`
for the 38 alternatives and `chain::cost` with an independently
supported allowance for the remaining work. Reject `usize::MAX`.
The known four-layer reserve is 1,488 bytes including the admission
frame on nested paths. With a hypothetical 64-byte downstream
allowance the reserve becomes 1,552 bytes. Use `ledger::fits` with
that amount and the same caller and counter assumptions. A positive
allowance is a premise. A zero-allowance request still fails.

[Check each transfer separately](../examples/learn-stack-diagnostics/calls/README.md#obligations-for-the-remaining-32-sites)
when providers have different costs. `frontier::trace` computes
the least incoming charge for each body. `frontier::gather` checks
the transfer inventory. After checking the known peak against the
room, `frontier::available` gives each continuation its own limit.
`frontier::provide` checks an entire bank of provider projections.
The [portable example](../examples/learn-stack-diagnostics/calls/providers/README.md)
shows how to validate and reuse the results. The file run has 4,061
outstanding obligations and no authenticated provider bank. Its
bounds cover the modeled prefixes up to those obligations.

[Strict admission](../examples/learn-stack-diagnostics/calls/strict/README.md)
checks a concrete route for each of the 12 direct and 20 nested sites
still open. It ties the retained bytes to an individual transfer in
the inventory. A finite continuation that restores its stack can have
arbitrarily large peak use in this model. Each such route therefore
prevents an unconditional bound from following from the recorded facts.
`seal::admit` returns a finite local bound only for a closed report.

[Reusing a closed downstream body](../examples/learn-stack-diagnostics/calls/downstream/README.md)
discharges 324 of the 4,061 original records. The checker requires the
same immediate destination, adequate incoming credit and an already
closed provider. `suffix::below` computes the additional stack after
the first transfer at each site. Across the 32 open roots, the
known downstream peak is 1,296 bytes and the largest held depth at
a residual handoff is 1,280 bytes. This pass leaves 3,737 obligations.
For an independently established positive further bound `F`, the
downstream portion fits `max(1296, 1280 + F)` bytes. Add the suspended
source and caller frames separately. All 32 sites still reject a
request for an unconditional bound.

The [closure proof](../examples/learn-stack-diagnostics/calls/closure/README.md)
allows a provider to rely on other replacements. It closes a further
22 records. The remaining **3,705 transfers and 10 opaque bodies** have
no eligible provider in any closed subset of the 950 jobs. The proof
even considers mutually dependent choices. A new body proof, callback
contract or justified restriction on the paths would change that input.
The earlier formula still charges its original frontier.

The [requirement checker](../examples/learn-stack-diagnostics/calls/remaining/README.md)
verifies how those 3,715 records could share 1,635 independent
contracts. There are 602 compatible destination groups and 1,033
individual requirements. The [extrema proof](../examples/learn-stack-diagnostics/calls/remaining/tight/README.md)
checks that some use actually attains each limit. For each group,
the resulting credit and peak inequalities are necessary and
sufficient for the numeric charges at every assigned use.

The [provider checker](../examples/learn-stack-diagnostics/calls/remaining/contracts/README.md)
also needs the behavior of each provider. It verifies supplied
abstract stack programs, including cyclic control flow and return
permissions. Both replay schedules rejected missing evidence on the
pinned projection. No authenticated programs were supplied for those
1,635 requirements. All 3,715 records and live stack capacity remain open.

[`provision::assess`](../examples/learn-stack-diagnostics/calls/remaining/contracts/partial/README.md)
accepts a sparse bank. It counts admitted groups and the individual
uses they cover. A successful accounting pass can leave open groups.
For the pinned input both schedules report zero admissions and zero
covered uses. The positive examples use synthetic provider programs.

[`attest::assess`](../examples/learn-stack-diagnostics/calls/remaining/contracts/partial/auth/README.md)
authenticates the packet and binds its contents to the typed
provider and caller tables. [`complete::check`](../examples/learn-stack-diagnostics/calls/remaining/contracts/partial/auth/closed/README.md)
additionally requires every group and use to be covered. For this
projection the expected totals are 1,635 groups and 3,715 uses.
The verifying key, build and projection identities, generation
and caller bounds must be independently established. The native
fixtures have no authority over the pinned XNU image. The
[evidence review](../examples/learn-stack-diagnostics/calls/remaining/contracts/partial/auth/evidence.md)
records the public sources checked. All 1,635 groups remain open.
On acceptance, the complete checker's public contract binds every
caller, payment, incoming state, closure label, receipt and program
step with depth to the supplied packet bytes.

The [uniform checker](../examples/learn-stack-diagnostics/calls/remaining/tight/uniform/README.md)
gives an alternative if a system-wide provider guarantee is available.
It proves when a common incoming requirement and a common peak
fit all residual uses. Computing the two extrema takes one scan,
and further budget queries are constant time. A shared invariant
must cover all nested executions, callbacks and reentry, including
the required behavior on return. The table itself cannot establish
that invariant. The [pinned run](../examples/learn-stack-diagnostics/calls/README.md#a-common-stack-guarantee)
found zero minimum credit and 1,488 retained bytes. A shared
guarantee must therefore require no incoming credit. For a proven
additional peak P, the room needed at this projection origin is
1,488 + P bytes. P and actual room are still unknown.

The [separation proof](../examples/learn-stack-diagnostics/calls/remaining/tight/uniform/space/separation/src/separation.proof.mkt)
keeps those caller requirements fixed. At 1,488 bytes of room,
a hypothetical zero-extra history fits. A balanced history that
uses 64 additional bytes fails, then fits at 1,552 bytes. All three
scenarios have the same caller inventory. To establish a measured
peak and available room over a set of cases,
[`space::inspect`](../examples/learn-stack-diagnostics/calls/remaining/tight/uniform/space/README.md)
pairs each trace with its own capacity, reserved space and incoming
occupancy. It requires a sample attaining the claimed peak. Applying
the result to actual providers requires independent evidence for
the measurements and coverage of all relevant executions.

For a separate answer for each provider, use
[`groups::inspect`](../examples/learn-stack-diagnostics/calls/remaining/tight/uniform/space/groups/README.md).
Provide the expected group IDs, their case and trace boundaries
and the case IDs independently. Only use the output reports on
success. Peaks, minimum room and shortfalls can have different
witnesses. The [native example](../examples/learn-stack-diagnostics/calls/remaining/tight/uniform/space/groups/bench/README.md)
checks every report in a synthetic 1,635-group workload.

To keep the prediction and scratch cleanup inside a region with
no provider calls, see the [borrowed DAG evaluator](../examples/learn-stack-dag/README.md).
It requires forward links and caller-provided storage. Provisioning
and releasing that storage have their own stack requirements.
[Adaptive prediction](../examples/learn-stack-dag/adaptive/README.md)
streams unary paths, stops if both channels saturate and switches
to the DAG implementation at forks. Use `predict` to validate
every call or `prepare` then `ready` for repeated queries on an
unchanged graph. The earlier compiled stack result is specific to
the original DAG routine.

For external providers, see [the boxed-tree example](../examples/learn-stack-plugins/README.md)
and [the cross-image callback example](../examples/learn-stack-plugins/external/README.md).
The former checks two Makoto provider implementations. The latter
checks the indirect call in `bsearch` for a specified set of two
libxml2 comparators. A different callback binding needs a new check.

For the boxed variant `forest::audit` also calls a recursive teacher.
Use the three iterative entry points directly on deep inputs. For the
indexed variant `dfs::equivalent` calls only iterative visitors and
uses the original recursive specification in its proofs. The native
benchmarks exercise deep traversal with a 512 KiB process stack.

## Compare separate boxed-tree visitors

The [recursive pair](../examples/learn-visitors/README.md) has two
independently recursive functions. Each calls itself on boxed children.
One extracts and repacks both byte channels. The other keeps demand in
its high-byte position and clips it there. Each uses the same child
guards. The executable comparison covers all `u64` depth budgets.

```sh
out="$(mktemp -d)"
"$tools/kamotsu" --package examples/learn-visitors learn --compare \
    --item walk::teacher --as walk::packed --prove-equivalent all --out "$out/proved"
"$tools/kamotsu" --package "$out/proved" learn --check-equivalence
```

For **different pruning schedules at arbitrary depth**, see
[the induction proof](../examples/learn-boxed-induction/README.md).
`forest::full` visits both children. `forest::fast` and
`forest::right_first` start on opposite sides and can skip the second
subtree once both byte channels saturate. `forest::adaptive` checks
whether a single right-child contribution suffices and chooses an order
at the root. Each implementation proves both outputs equal the same
recursive specification for every boxed tree and `u64` depth budget.
A separate bound on unobserved contributions justifies exchanging
the children. This uses ordinary source proofs. The automatic Core
comparison above still uses matching recursive choices.

```sh
pkg=examples/learn-boxed-induction
"$tools/kamotsu" --package "$pkg" check
"$tools/kamotsu" --package "$pkg" test --native
```

Zero depth yields two zeros, one reads only the root and `u64::MAX`
covers an entire finite tree. The proof has no fixed depth cutoff.
The recursive functions still need stack space for visited paths.
The [indexed version](../examples/learn-inductive-visitors/README.md)
also covers shared children, out-of-range links and cycles unfolded
to a finite depth.

For an intentionally limited observation window the
[four-level model](../examples/learn-branch-visitors/README.md) checks
`branch::full` and `branch::fast` separately against exact mathematical
postconditions. The optimized visitor can omit a child after both
channels saturate. Every input shape is allowed. Descendants beyond
the fourth level are outside the model's observation window.

For a related [graph optimization](../examples/learn-graph-prune/README.md),
track the number of destinations receiving a positive message as
edges arrive. At 255 occupied destinations both totals are saturated.
Remaining endpoints still need validation. Clipped intensity alone
would be insufficient because later edges can add new destinations.

## Compare existing functions

To check a hand-written rewrite, put `--compare` immediately after
`learn`. Supply both names in a standalone package and a fresh output
directory. Kamotsu checks the source proofs and examples, compares
the two functions and saves the same sources with a replayable
`learn.json`. By default the comparison skips training and timing.

```sh
"$tools/kamotsu" --package examples/learn-nested-fusion learn --compare \
    --item pairs::split --as pairs::joined --prove-equivalent all \
    --out "$out/nested"
"$tools/kamotsu" --package "$out/nested" learn --check-equivalence
```

For matching signatures with one or more `&mut` parameters, use
`--compare` with `--prove-equivalent all`. The claim includes the returned
value and the complete final value of each mutable argument, in parameter
order. The report lists their zero-based positions. Both functions must
have no preconditions and use only total, allocation-free executable code
without external effects. Use [`--synthesize`](#synthesize-a-mutable-transition)
to generate a body. Finite comparison and `all-success` still require
value or shared-reference inputs.

### Choose an equivalence check

Use `learn --compare --prove-equivalent all --equivalence MODE` to require
a particular check. If the requested check cannot establish the claim,
Kamotsu leaves the output unpublished. Omitting `--equivalence` keeps the
automatic policy, including the full final state of every mutable argument.

| Mode | What the proof checks |
| --- | --- |
| `syntactic` | Identical canonical executable Core for the rooted call graph. Source spelling, locations, linked IDs and erased proofs can differ. |
| `structural` | The same pure executable transitions after normalizing entry local slots and complementary terminal guards. |
| `scalar` | Equal scalar results and overflow conditions in matching control flow. |
| `control-flow` | Equal branch transitions, joins, early returns and overflow conditions across matching effects. |
| `loop` | Paired induction including opaque calls and all mutable outputs, or supported peeling, unrolling and fusion for value and shared inputs. |
| `return-value` | Equal complete results on every input, ignoring final mutable arguments. |
| `full-state` | Equal complete results and all final mutable arguments, using symbolic execution with opaque helpers. Requires a mutable argument. |
| `lean-full-state` | Equal complete results and final mutable arguments, with a generated termination and equality proof checked by Lean and replayed by `leanchecker`. |
| `observational` | Equal complete results and the final values of every mutable path named with `--observe`. |

The scalar and control-flow checks accept value and shared-reference
inputs. Paired loop induction and the last four modes use the same
symbolic executor. They require identical calls with equal **complete**
arguments at each helper boundary, even when the selected mode ignores
some final writes. Native [mutable synthesis](#synthesize-a-mutable-transition)
and [tuning](#tune-a-proved-mutable-transition) require an explicit choice
of `--equivalence full-state` (alias `--semantic`) or
[`--equivalence lean-full-state`](#check-a-full-state-comparison-in-lean).
Both require `--prove-equivalent all`.

For example, if the first argument is a mutable record containing a flag
and a nested array, the following checks the flag and the second byte
alongside the result. Replay can require exactly the same mode and paths.

```sh
"$tools/kamotsu" --package "$library" learn --compare \
    --item step::exact --as step::preview --prove-equivalent all \
    --equivalence observational --observe 0.flag --observe 0.inner.bytes.1 \
    --out "$out/observed"
"$tools/kamotsu" --package "$out/observed" learn --check-equivalence \
    --equivalence observational --observe 0.flag --observe 0.inner.bytes.1
```

Paths start with a zero-based parameter position, counting all parameters.
`0` selects the entire first mutable argument when it is in position zero.
Continue with field names or zero-based fixed-array indices separated by
dots. Observe an option as a whole to check its tag and active payload.
Empty lists, duplicates, unknown fields and out-of-range indices fail.
Replay without a mode recomputes the recorded claim. When pinning
`observational`, repeat the original paths in order.

Both partial checks describe **one call**. An unobserved write could change
the result of the next call. To require a reusable mutable transition, pin
`--equivalence full-state` or `--equivalence lean-full-state` on both
comparison and replay.

After package validation and obligation checks, Kamotsu calls
[`lcmp_claim::prove`](../toolchain/learn/compare_command/lcmp_claim.mkt)
with the checked Core image, two distinct function IDs and a `Claim`.
The claim selects the scope, mode and any observation paths.
The proof records its method and scope. Kamotsu binds the evidence to the
model digests and package metadata used for replay. These claims apply to
executable Core before native code generation.

#### Check a full-state comparison in Lean

Use Saniwa's pinned Lean 4.30.0 distribution for arm64 macOS, installed
under `$ELAN_HOME/toolchains` or `~/.elan/toolchains`, for both commands.
This mode is opt-in and works with the native package proof profile.
From the repository root, run the
[nested visitor](../examples/learn-nested-opaque/README.md).

```sh
out=$(mktemp -d)
kamotsu --package examples/learn-nested-opaque learn --compare \
    --item walk::original --as walk::optimized --prove-equivalent all \
    --equivalence lean-full-state --out "$out/lean"
kamotsu --package "$out/lean" learn --check-equivalence --equivalence lean-full-state
```

For each entry, the [Makoto translator](../toolchain/learn/compare_command/lcmp_lean_body.mkt)
generates a separate Lean definition. Both receive the same initial values
and a shared family of arbitrary total functions, one per opaque helper.
Each call supplies its ordinal and every argument as it stood before the
call. The reply contains the result and a replacement for every exclusive
loan. Projected writes preserve the remaining fields of the root. The
ordinal advances across nested calls, so repeated visits with identical
arguments can receive different answers. The comparison uses no equation
from a helper implementation. Package checking still applies to the helpers.

The [Makoto value checks](learn-equivalence-tests.md#lean-values-and-projections)
generate Lean expressions from checked Core and compare them with
independent definitions of a field update, a byte guard and indexed
vector access. Reversing the order of two mutable arguments must make
the field check fail. The package proof still needs the full loop and
helper comparison below.

The [loop semantics](../toolchain/learn/compare_command/lcmp_lean_text.mkt#L9)
defines successful execution by a finite sequence of steps. Each step
executes the guard, including writes on its false path. Lean checks the
initial invariant and the invariant and strict rank decrease on every
backedge. An inner proof supplies its actual exit state or early return to
the enclosing proof. For every input and helper family, the final theorem
requires both entries to finish with the same call count, result and whole
final value of every mutable parameter. Two diverging executions cannot
satisfy the theorem.

The [loop alignment example](../examples/learn-loop-alignment/README.md)
compares two nested loops with a single loop that makes the two inner
calls explicitly. Use the same commands with
`--package examples/learn-loop-alignment` on the comparison and a fresh
output path. The [alignment lemmas](../toolchain/learn/compare_command/lcmp_lean_text.mkt#L116)
also handle these changes in either direction.

* A fixed loop can match straight-line code or a different fixed loop
  nest. Lean expands the proposed steps, including the last guard. If the
  loop still runs, its remaining execution stays in the proof goal.
* Guarded iterations before the main loop can match an initial segment of
  the other loop. The proof checks the remaining loop from the state
  reached on each path, including the zero-trip case.
* A grouped loop can match several iterations of its counterpart. The
  invariant and strict rank decrease are checked at the points where the
  grouped iterations meet. The proof handles a shorter final group and
  preserves writes performed by the terminating guard.

For matching loops, the symbolic checker compares complete call inputs.
For different structures, it checks each entry's safety independently.
Lean then also proves equality of typed call histories, including the
helper identity and all pre-call arguments, even for unused results.
The report records the proposed steps in `equivalence.alignment` and
per-entry statistics in `equivalence.safety_checks`. Replay regenerates
these from the two bodies.

The trusted boundary includes validated Core, package obligations, the
symbolic safety check and the [translation into Lean](../toolchain/learn/compare_command/lcmp_lean_module.mkt).
Checked arithmetic uses its machine bits on that proven domain. The mode supports
Copy values, including records, fixed arrays and tagged values. Core
imposes no fixed loop nesting limit. Syntax, work, memory and Lean proof
budgets still apply. Induction needs no fixed trip bound. Automatic
alignment proposes at most 4,096 steps for a fixed loop expansion.
Remaining induction points require compatible state layouts, an invariant
and a decreasing rank. Unsupported transformations, missing Lean tools or
an open proof goal leave the comparison unproved.

The [expression translator](../toolchain/learn/equivalence/lean_expr.mkt)
uses fixed-length vectors for arrays longer than 16 elements. For example,
the full-state theorem for `kittens::learned_pounce` includes a 4,096-byte
field as `Vector (BitVec 8) 4096`. Equality covers every byte, even when
an opaque helper replaces the record. The translator splits large array
literals into a balanced tree of vector appends and supplies each length
explicitly. This keeps the generated terms within Lean's recursion limit.

[`lcmp_lean::generate`](../toolchain/learn/compare_command/lcmp_lean.mkt)
writes the theorem into the caller’s buffer and returns the index of its
pending report. Kamotsu checks the module and its axiom dependencies and
runs `leanchecker` before recording success. Replay regenerates the
module and repeats the checks. The [writeback test](../toolchain/learn/equivalence/check.sh)
requires Lean to accept the original theorem and reject a change to the
candidate’s final mutable byte alone. The `equivalence.lean` section in
`learn.json` records the theorem, source and kernel digests, version,
protocol and axiom list.

### Prove a refinement

Use `--prove-refinement` to compare two functions on the same initial inputs.
The direction runs from `--item` (original) to `--as` (candidate). Every
mutable argument must have the same final value unless it has an explicit
state predicate. Equivalence and refinement have separate proof formats
and replay commands.

The [retrieval example](../examples/learn-refinement/README.md) permits
a timeout to become a correct answer. It rejects a wrong file even when
the original timed out. Run from the repository root with a fresh output path.

```sh
"$tools/kamotsu" --package examples/learn-refinement learn --compare \
    --item lookup::original --as lookup::indexed --prove-refinement strict \
    --predicate lookup::at_least_as_good --out "$out/strict"
"$tools/kamotsu" --package "$out/strict" learn --check-refinement
```

| Mode | Required guarantee |
| --- | --- |
| `behavioral` | One result predicate, state predicates or both must accept every paired outcome. |
| `strict` | Behavioral refinement with at least one input where a reversed objective fails. |
| `cost` | Equal results and no increase on any input for one metric. The default is `steps`. |
| `timed` | The candidate meets `--deadline N` Core steps on **every** input. Results must match or satisfy one `--predicate`. |
| `pareto` | Specify at least two distinct result relations, state objectives or metrics. None can regress on any input. At least one must improve strictly somewhere. |

The complete return must match whenever no result predicate is supplied.
Additional `--deadline` and resource limits are available in every mode.
An inclusive deadline must be positive. `--deadline-policy improve` also
requires a witness where the original missed it. Two late implementations
fail both policies.

#### Define and verify the comparison

For a result type `R`, write a pure, total predicate taking
`(original: R, candidate: R) -> bool`. It may be private. To compare an
answer with the request, prepend **all** initial entry inputs in signature
order, including the original contents of mutable arguments. Pass each
parameter by value or shared reference. The predicate must have no
preconditions. Its call graph must be disjoint from all compared entries
and their dependencies.

The predicate expresses “at least as good”, including ties. For example,
`fn higher(a: u8, b: u8) -> bool { b >= a }` allows a score to increase.
For strictness the checker exchanges the two outcomes while keeping the
initial inputs fixed. For costs, a smaller value is better.

Use `--state-predicate 0=score::higher` to compare the final contents of
the first mutable parameter when it is at signature index zero. Each
zero-based index may occur once. Both final arguments have the full
referent type. A record predicate can compare one field with `>=` and
require the rest to be equal. Include any required invariant explicitly.
Unlisted mutable parameters retain exact equality. A state predicate can
also take all initial inputs before the two final values.

`--laws` checks every selected predicate over arbitrary pairs or triples
of outcomes, including values the entries never produce. All members of
a triple share the same initial inputs.

| Option | Laws |
| --- | --- |
| `preorder` | Reflexivity and transitivity |
| `partial-order` | Preorder and antisymmetry |
| `total-preorder` | Preorder and comparability of every pair |
| `total-order` | Partial order and comparability of every pair |

A validity check can deliberately reject a pair of identical invalid
answers, as the retrieval predicate does. Such a predicate can prove
a direct comparison but fails reflexivity. A constant true predicate
is a preorder and still cannot demonstrate strict improvement on its
own. Review what the comparison actually means.

For multiple Pareto result predicates, the checker compares their Boolean
functions over arbitrary inputs and outcome pairs. Renaming a predicate
or rewriting its body to express the same relation cannot create another
objective. Distinctness does not imply statistical independence or a
trade-off between objectives.

#### Pin the policy and replay the proof

`learn.json` records the request, result, both rooted model digests,
predicate digests, proof evidence and `refinement.policy_digest`.
Bare `--check-refinement` checks internal consistency against the recorded
policy. A different, freshly generated proof can use a weaker relation
with the same name. Keep the approved digest outside the package.
After reviewing a known-good comparison, supply that digest on every
generation or replay that must use this policy.

```sh
approved=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["refinement"]["policy_digest"])' "$out/strict/learn.json")
"$tools/kamotsu" --package "$out/strict" learn --check-refinement --expect-policy "$approved"
"$tools/kamotsu" --package examples/learn-refinement learn --compare \
    --item lookup::original --as lookup::indexed --prove-refinement strict \
    --predicate lookup::at_least_as_good --expect-policy "$approved" --out "$out/rechecked"
```

The pin binds the original computation, direction, candidate name,
predicate definitions and their dependencies, state indices, metrics,
limits, resource costs, law checks, intermediate functions and any
helper contracts used. A different candidate body can be proved under
the same policy. Replay additionally checks the candidate digest, package
sources and full evidence. Repeating a policy with named predicates, via
functions or helper contracts at replay requires the external pin.
Regenerate earlier v1 refinement reports before replaying with v2.

#### Compose proofs, compare loops and use helper contracts

Add `--via score::middle` to compare the original with `middle` and
`middle` with the candidate. Repeat in the desired order. Each function
needs the same signature with no preconditions. The checker proves each
edge under one policy, automatically requiring at least a preorder for
each user relation. One strict edge suffices for a strict chain when
all other edges preserve the ordering. Every intermediate candidate
must meet any deadline and absolute resource limits. The report includes
the ordered evidence for each link.

For paired `while` loops, the [induction checker](../toolchain/learn/compare_command/lcmp_induct.mkt)
checks each level of nesting separately. It infers equalities and scalar
bounds, verifies them initially and on every path back to the guard, and
requires a finite-width variable to make strict progress in one direction
on all continuing paths. The guards must agree. An inner loop can change
outer variables, exit early or return from the function. A guard can
change state even when the body runs zero times.

Calls in guards and bodies follow the same helper rules as calls outside
loops. Each matched call gets fresh shared answers, including a new value
for every mutable loan. For a fixed array, the checker can split a symbolic
index into its possible in-bounds values and apply the writeback to the
selected element. Any feasible out-of-bounds access fails the check.
The [nested visitor example](../examples/learn-nested-opaque/README.md)
shows how to prove both full-state equality and a strict cost saving.

Induction checks every omitted round for nonregression on each requested
metric. A strict witness must work for every possible helper reply and
every admitted final iteration for that input. Reports include
`inductive_loops` and omit absolute maxima. A deadline or a target resource
model instead requires complete symbolic execution, including all guards
and calls. This reports `fully_executed_loops` and requires every path to
exit within 4,096 guard rounds per loop invocation. Both methods use an
explicit stack for nested loops and report `max_loop_depth` when it exceeds
one. Exhausting a work or decision diagram budget leaves the claim
unproved. Regenerate saved proofs if their loop evidence has changed.

The default helper rule requires matching calls with equal complete
arguments and supplies arbitrary shared results and mutable outputs.
`--use-contracts` additionally allows different call sequences when
checked `ensures` equations determine the entire result and all mutable
outputs. For example, two calls with `ensures result == x +% 1` can be
compared with one operation computing `x +% 2`. Preconditions must hold
throughout the current path. The checker uses snapshots for `old`.
An incomplete or unsupported contract falls back to the matching-call
rule. The comparison records the contracts it uses. The ordinary package
checker still verifies implementations and refuses unresolved assumptions.

The [standalone Makoto contract check](learn-equivalence-tests.md#helper-contracts)
exercises the summary reader on a field swap and a byte increment.
It checks that a missing result equation leaves the call pending and
preserves the caller’s original mutable arguments. For package comparisons
the [helper checker](../toolchain/learn/compare_command/lcmp_contract.mkt)
applies the checked equations during symbolic execution.
The [contract cases](../toolchain/learn/training/refinement_checks/check.sh)
replay the proofs and require rejection of changed digests, stale state,
lost writes and a loop that stops early.

#### Read costs, witnesses and counterexamples

`steps` counts executed non-ghost entry statements including tests, calls
and returns. `branches` counts conditional, switch and loop decisions.
`writes` counts assignments, excluding local initialization. Comparisons
use the same input on each path. Maxima alone cannot certify no regression.
Predicate evaluation contributes no cost.

For target-dependent costs, pass `--resources FILE` and at least one
resource metric or limit. This illustrative model charges two nanoseconds
per entry statement and an additional cost for a specific helper.

```json
{
  "target": "illustrative-device",
  "statement": {"nanoseconds": 2, "memory_bytes": 0, "allocations": 0, "io_bytes": 0},
  "calls": {
    "lookup::read": {"nanoseconds": 100, "memory_bytes": 512, "allocations": 1, "io_bytes": 512}
  },
  "limits": {"nanoseconds": 150, "memory_bytes": 512, "allocations": 1, "io_bytes": 512}
}
```

Each statement and call profile specifies all four nonnegative integer
costs. The statement time must be positive. `calls` can be empty for
call-free entries. Every executed helper requires a profile, including
calls resolved by contracts. Missing costs and counter overflow fail
the proof. Use any of the four names with `--metric`. Memory here is
cumulative charged bytes. Each optional limit bounds the candidate
on every input. These conclusions are **conditional on the model**.
Sound upper bounds can establish a ceiling. Comparing two upper bounds
alone does not establish which physical implementation is faster.

A strict witness works for every opaque helper reply. Read the decoded
`strict_witness.inputs` or `deadline_witness.inputs`. The `set_bits` array
uses zero-based scalar and bit positions, with unspecified bits zero.
Values follow parameter and field order. Enums identify a variant by
its declaration index and list the active fields. When a comparison
fails, diagnostics show a concrete counterexample if available and
distinguish possible inputs that depend on opaque replies or abstract
loop states. Unsupported operations, missing strict witnesses and proof
budget exhaustion can also leave a claim unproved.

Kamotsu validates the [refinement request](../toolchain/learn/compare_command/lcmp_request.mkt)
and applies the defaults for the selected mode.
[`lcmp_refine::prove`](../toolchain/learn/compare_command/lcmp_refine.mkt)
receives the checked program model, the original and candidate function IDs,
the request and any external policy pin. A failed proof leaves a diagnostic.
The [package replay checks](../toolchain/learn/training/refinement_checks/check.sh)
compare each JSON error with the recorded reason and require a refused
publication to leave its destination absent.

#### Synthesize a refinement and measure it

Use `--synthesize` to search for a new body for the second function.
For example, the following search can construct `Outcome::Found(key)`
in place of the timeout while retaining the guard for a missing key.

```sh
"$tools/kamotsu" --package examples/learn-refinement learn --synthesize \
    --item lookup::original --as lookup::indexed --prove-refinement strict \
    --predicate lookup::at_least_as_good --out "$out/retrieved"
"$tools/kamotsu" --package "$out/retrieved" learn --check-refinement
```

The two functions must have distinct names in the same module and
non-generic definitions. The search considers up to 16 proposals built
from the original function. It can remove a guard, select a branch,
project an operand, change a return value or rewrite an assignment.
It tries typed arguments, constructors, constants and saturating increments
or decrements. It treats calls as opaque during proposal generation.
The original body is limited to 128 top-level statements and 65,536 bytes.

Each proposal must compile, preserve the sealed interface and teacher,
pass the package proofs without assumptions, pass the examples and tests,
and prove the requested refinement. Without measurements the search
selects the shortest accepted body by token count. Failure to find one
leaves the output path untouched. A bounded search can miss a solution.

On macOS or Linux with Clang, supply the following measurement options
with either `--synthesize` or `--compare`. The latter measures the existing
pair. Here the ceilings are 1,000 ns per call averaged over a batch and
100,000 ns per individually timed call. No observed call may allocate
or write data with `fwrite`.

```sh
printf '%s\n' '[[0],[1],[42],[255]]' > "$out/rows.json"
"$tools/kamotsu" --package examples/learn-refinement learn --compare \
    --item lookup::original --as lookup::indexed --prove-refinement strict \
    --predicate lookup::at_least_as_good --selection native --optimize latency \
    --inputs "$out/rows.json" --max-ns 1000 --max-call-ns 100000 \
    --max-allocations 0 --max-memory-bytes 0 --max-io-bytes 0 \
    --out "$out/measured"
cat "$out/measured/latency.json"
```

The input file supplies 1 to 256 rows of coordinates, up to 16 MiB.
Flatten arrays by index and Copy records in declaration order. Supply a
Boolean tag and payload for each option, with zero payload coordinates for
an absent value. Inputs support Booleans, integers up to 64 bits, unit
(no coordinates), fixed arrays, Copy records and options. Large integers
can use decimal strings. The native fixture requires an argument, Copy
values, a supported result layout and a package that can export a C library.

For each proved pair, the interpreter computes each side's own expected
return value and final mutable arguments from the same frozen inputs.
The release C harness checks these results and restores all mutable
inputs before each pass. After calibration and four warm-up pairs it
records 16 pairs, alternating the order. The objective is the lowest
median candidate batch average. `--max-ns` rejects a candidate when
**any measured batch average** exceeds the limit. This measures throughput
on the supplied inputs and machine.

`--max-call-ns` adds a separate experiment without allocator instrumentation.
It times each input four times per implementation, alternating which side runs
first. Every individually observed candidate call must meet the ceiling.
The measurement includes dispatch and timer overhead. Samples below timer
resolution may read zero. Limits below the reported resolution are refused.
Neither timing experiment bounds unseen inputs or future runs.

A separate instrumented pass reports totals and per-call maxima. Each sampled
candidate call must meet any requested `--max-allocations` (malloc, calloc
and realloc calls), `--max-memory-bytes` (sum of requested bytes including
full realloc sizes) and `--max-io-bytes` (bytes written by fwrite). Zero
is allowed for each of these three limits. The counters exclude stack
size, peak live memory and external I/O outside `fwrite`.

`synthesis.json` records the search, including any measurements.
A measured comparison writes `latency.json`. Each record links results to
the checked sources and the selected refinement. The file digest identifies
the exact input bytes. Only `learn.json` carries the replayable proof.
`--check-refinement` recomputes this proof without trusting or repeating
the experiment. Bare replay checks internal consistency. To check a
specific predicate against an independently approved policy, repeat the
refinement options with `--expect-policy DIGEST` from that approved policy.

### Prove a mutable transition with opaque helpers

Use `--compare --semantic` with `--prove-equivalent all` to require
`core-state-semantic-v1`. For example, with a standalone Meowface
library in `$library` and a fresh output path, run

```sh
"$tools/kamotsu" --package "$library" learn --compare --semantic \
    --item kittens::pounce --as kittens::learned_pounce \
    --prove-equivalent all --out "$out/pounce"
"$tools/kamotsu" --package "$out/pounce" learn --check-equivalence
```

For this pair, the proof compares the `Chase` tag and every active
payload field, then the complete final `Kitten`, including private
fields, nested arrays and the optional scent. Even a single changed
byte on a path returning `Nap` can invalidate the proof.

The [semantic checker](../toolchain/learn/compare_command/lcmp_symbolic.mkt)
symbolically executes just the two entry bodies. At each call both
sides must reach the same function with equal values for every argument,
including the complete contents of loans. The checker supplies the
same arbitrary return to both sides and a separate arbitrary post-state
for each mutable loan. Thus it needs no implementation facts about
`stalk`, `pick_up_scent`, `sniff`, `catch` or Calico. The normal package
checks, tests, purity checks and source digests still cover the dependency.

In `learn.json`, `input_coordinates` counts scalar inputs, including
option tags and potential payloads. `return_paths` counts feasible
symbolic paths through the paired entries. `matched_calls` counts paired
calls checked along those paths, counting a shared prefix once. Loop
and call counts describe proof work. An inductive step can stand for
many runtime iterations.
`opaque_helpers` lists their qualified names. Replay reruns the proof
and compares the regenerated report. Automatic mutable comparison tries
`core-state-v1` first so existing reports remain reproducible.

### Synthesize a mutable transition

Use a standalone library with two distinct, public functions in the same
module. They need matching signatures, at least one `&mut` argument, no
preconditions and sealed postconditions. The original library must pass
compiler admission. The target may start as an inequivalent placeholder.

In the [native fixture](../toolchain/package-tests/lib-state.sh#L49)
used by the [Lean synthesis check](../toolchain/package-tests/lean-state-native.sh),
`step::exact` increments a mutable byte only when both `idle` and `paused`
are false. Neither timing row exercises the increment. A candidate that
always leaves the byte unchanged fits both rows but fails the all-input
proof. Use Clang and the [pinned Lean toolchain](#check-a-full-state-comparison-in-lean)
to require a Lean proof for each body before native measurement.

```sh
printf '%s\n' '[[7,1,0],[9,0,1]]' > "$out/states.json"
"$tools/kamotsu" --package "$library" learn --synthesize --equivalence lean-full-state \
    --item step::exact --as step::preview --prove-equivalent all \
    --inputs "$out/states.json" --optimize latency --selection native --out "$out/fitted"
"$tools/kamotsu" --package "$out/fitted" learn --check-equivalence \
    --equivalence lean-full-state
```

The rows have the [same format as mutable tuning](#tune-a-proved-mutable-transition).
Learn runs the teacher once per row to collect its return and every final
mutable argument. The following bounded searches can propose replacement bodies.

* [Fitting from examples](../toolchain/learn/refine_command/lref_fit.mkt)
  handles up to 16 scalar coordinates, including small Copy records and
  fixed arrays. It fits each output to a projection, constant, wrapping
  arithmetic, XOR or a Boolean bit tree. The return may be a scalar or unit.
  It computes all right-hand sides before writing, so two mutable arguments
  can exchange values. The fitter sees the signature and observations.
* [Control-flow synthesis](../toolchain/learn/refine_command/lref_schedules.mkt)
  uses the teacher entry's parsed guards, calls, writes and returns as
  building blocks. It can nest or combine early exits, split a continuation
  across match arms and move reads or writes. For a call followed by a
  write and a final guard, it also [combines exit schedules](../toolchain/learn/refine_command/lref_plain.mkt#L276)
  with several places to rejoin the match arms. The arms can use different
  write orders. A shared field argument to the guard can be copied before
  the match, within an arm, around the call or after the write. Learn can
  bind the guard before committing the write, compute a plain assignment's
  new value before the call, or give one match arm its own early return.
  The other arm can still yield its original binding. Learn also tries
  borrowing in one arm and copying in the other, moving a separate field
  read across the match, and combining the copy with nested early exits.
* [Two-arm continuations](../toolchain/learn/refine_command/lref_plain.mkt#L419)
  keep the original borrows. One arm can return immediately while the
  other yields either the input or the output of the call. Learn varies
  the write order in each arm, moves a read across the match, and tries
  reversing the arms when neither has a wildcard pattern. It also tries
  staging a computed update before or after the arms rejoin, and nesting
  the match under the original entry guards.
* [Return payload scheduling](../toolchain/learn/refine_command/lref_plain.mkt#L328)
  tries reading up to two fields or expressions on fields before the
  producer, separately and together. It tests each choice with the guard
  before and after the write. Around a two-arm match it can move a read
  on one path alone, on both paths, or across the join. A stale return
  field can invalidate a proposal even when its final mutable state is correct.
* [Independent reads in match arms](../toolchain/learn/refine_command/lref_paths.mkt#L90)
  can keep one operand of a field expression live across the call while
  leaving the other at the return. Two constructor arguments can be read
  at different points on each path. Learn combines these choices with
  different write orders and tests moving up to two leading guards into
  the arms. Each moved guard still precedes the arm's original effects.
* [Early exits in match arms](../toolchain/learn/refine_command/lref_guards.mkt)
  move a simple match input ahead of one or two guards. The guards can
  remain separate or use a short-circuit test with the first outcome
  saved. Both guards still precede the original work in each arm, so an
  early return bypasses any updates in that arm.
* [Joining after the final test](../toolchain/learn/refine_command/lref_paths.mkt#L169)
  lets one outcome return within its arm while the other carries the
  producer result to shared return code. Learn tries committing the update
  either before the test or on both exits. It also combines copying a
  predicate input with computing a pending write or reading a return
  field, independently on either arm.
* [Combining split paths](../toolchain/learn/refine_command/lref_paths.mkt#L246)
  lets one arm use an operand saved before the match while the other
  reads a different return field before the producer. Learn also tries
  saving each field in just the arm that uses it. It varies when each
  arm commits the update, can finish just one arm inside the match,
  and can share only the final return after a failed predicate.
* [Scheduling individual reads](../toolchain/learn/refine_command/lref_paths.mkt#L384)
  moves a simple read above the match or across a statement in its
  second arm. Learn can also keep a read local to one path, save a
  predicate argument before or after the producer, and delay a return
  field until the test, the update or the successful return. A second
  pass tries different read positions for the same operand on the two
  paths. The proof must reject a stale read even if it changes only a
  call argument.
* [Combining guards and snapshots](../toolchain/learn/refine_command/lref_paths.mkt#L457)
  moves a return field, a pair of fields or one operand before the match.
  Learn can move the last early exit into the arms before any arm effects.
  It tries sharing the final test, finishing either arm locally and
  borrowing the predicate input on only one path. A stale capture must
  fail proof even if the final store is correct.
* [Separating operand reads](../toolchain/learn/refine_command/lref_paths.mkt#L520)
  can put the early read inside just the first arm, before or after a
  displaced guard. The other arm reads either operand or the full
  expression after its producer. Learn also tries delaying the other
  operand until after the test or write, or reading it only on a hit.
  The second path can return on a miss and pass just the producer
  result to the final constructor on a hit.
* [Pairing the two paths](../toolchain/learn/refine_command/lref_pairs.mkt#L160)
  keeps one arm's schedule fixed while moving the other arm's reads,
  computation of the next value, write or test. One arm may return
  locally while the other yields the original input or the producer
  result. Learn also tries saving both operands at different points.
  The full-state proof checks every proposed ordering, including reads
  across an arm's initial writes or a call with a mutable argument.
* [Scheduling whole return arguments](../toolchain/learn/refine_command/lref_pairs.mkt#L264)
  keeps one complete return expression live across a two-arm match.
  Learn varies when the other field is read on each path. One arm can
  return locally while the other yields its original binding or the
  producer result. If both arms rejoin, the second field can be read
  after the call, test or write, or only on the successful return.
  The first arm can also save the expression for its own use while
  the other arm reads the original values after its own effects.
  Learn tries moving the guard before both arms' effects and letting
  each arm finish locally. The same all-input check must justify every
  capture.
* [Varying a second operand](../toolchain/learn/refine_command/lref_pairs.mkt#L375)
  holds one operand across the match for the first arm while the
  second arm reads it again on success. Learn tries moving the other
  operand across a fill, call, test or write on just one path. The
  second arm can finish locally while the first yields its input or
  producer result. A read lifted out of either arm must still see
  the value it would have observed after that arm's effects.
* [Combining reads across a fill](../toolchain/learn/refine_command/lref_pairs.mkt#L502)
  saves one operand before the match for the first arm and takes the
  other at the start of the second arm. Learn can move a separate read
  alongside the second operand, compute the binary result locally, or
  change where the first arm tests and returns. The first arm can also
  yield its input or producer result while the second returns locally.
  A second pass varies the outer guards and the placement of the
  second arm's write. Both the inputs to opaque calls and the final
  payload must still agree if a fill or a later assignment changes a field.
* [Keeping the producer shared](../toolchain/learn/refine_command/lref_shared.mkt#L159)
  saves a complete return expression before the match and keeps one
  producer after both arms rejoin. Learn varies whether to borrow the
  predicate input or copy it on either side of the producer. It can
  compute the next state early, move or combine the preceding guards,
  reorder explicit arms and build the return value before the store.
  A moved guard must still bypass every original arm effect. The proof
  rejects stale predicate arguments, payloads and state updates.
* [Choosing operands independently on each arm](../toolchain/learn/refine_command/lref_shared.mkt#L260)
  lets both paths save the same operand early in separate bindings.
  One path can compute the binary result only on a hit while the other
  reads the remaining operand before or after its predicate. Learn also
  tries moving the calculation across a write, keeping the original
  operand order. The full-state proof must reject stale reads on either
  path, even if the receiver ends in the expected state.
* [Keeping both exits inverted](../toolchain/learn/refine_command/lref_shared.mkt#L509)
  computes the pending update after the producer and keeps the outer
  guard and final test inverted. Learn varies which inputs cross the
  match, when the predicate runs and when the update is committed.
  A second return field or one operand can be read as late as the
  successful exit. The arms can also rejoin at the producer result.
  The proof must reject movement across an invalidating arm effect
  or a final write that changes a live value.
* [Returning a producer result from one arm](../toolchain/learn/refine_command/lref_shared.mkt#L260)
  lets the other arm finish locally. The first arm can also handle
  failure before yielding a successful result. Other schedules split
  the operand reads around the second arm's first statement, or
  compute a pending update early on just one path while keeping its
  write in place. Proof checks cover reads moved across either arm's
  effects, even when both paths eventually write the same field.
* [Scheduling the predicate input and another result field](../toolchain/learn/refine_command/lref_slots.mkt#L131)
  keeps the two paths' binary operands independent. On the second
  path, Learn can save the predicate input and the other result field
  on opposite sides of the first statement. On the first path it
  also tries reading the field on success alone. A second pass
  varies when the expression is calculated relative to the write
  independently of when the second path saves its operand. The proof must
  reject a stale predicate input even if the return fields are current,
  and a stale result even when the final mutable state matches.
* [Saving the same operand independently on both paths](../toolchain/learn/refine_command/lref_slots.mkt#L214)
  lets the second arm read a projection again after its own effects.
  Learn can save another result field separately on both paths, move a
  read or calculation into the second success branch, or move the
  intervening scalar read around the first statement of that arm.
  A further pass compares keeping a value local to the first arm
  with sharing it across both arms. It also places the second arm's
  calculation on either side of the predicate. The proof checks
  producer inputs, operand order and returned fields even when the
  writes leave identical final state.
* [Separating operand reads from the return calculation](../toolchain/learn/refine_command/lref_shared.mkt#L509)
  keeps both inverted exits. `lift-result` moves a complete binary
  expression or one or both operand reads before the last early exit.
  `recombine-result` reads the operands in either order, together or
  across the match. It computes the expression in its original operand
  order at a later point, up to and including the successful exit.
  The proof must reject a read invalidated by a match arm or final write.
* [Moving reads around a split return expression](../toolchain/learn/refine_command/lref_shared.mkt#L509)
  reads one operand on each side of the match in either order. The
  calculation keeps its original operand order. `window-input` moves the
  producer input or predicate snapshot among those reads. `window-next`
  computes the pending update earlier and keeps the store after the call.
  `window-field` interleaves another return field. `window-guard` moves
  the last early exit into both arms before their effects, allowing
  either one operand or the whole field to cross the match. Only a
  plain path or field can be read as the discriminant before that exit.
  The proof must still establish the original sequence of opaque calls,
  their inputs, and the current values of every live field.
* [Moving a second result field independently of a binary operand](../toolchain/learn/refine_command/lref_slots.mkt#L312)
  lets `refill-field` keep both reads together in the first arm while
  changing the second arm's reads around its first effect. In
  `advance-field` the extra read crosses the other operand, the producer,
  its scalar input or the match. The second arm can take its own fresh
  copy. With `return-operand` the remaining operand is read at the
  return. With `success-operand` the expression is evaluated on success
  just before the write. A write to the operand distinguishes those
  placements even when the final state agrees. A second pass keeps
  the first arm fixed. In `split-fill`, the second arm can read the
  operand and extra field in either order before or after its first
  effect, or on opposite sides of it. In `fill-order`, the extra read
  moves to just before the producer or just after the predicate.
* [Scheduling the first arm around its success test](../toolchain/learn/refine_command/lref_slots.mkt#L405)
  keeps the second arm's operand just before or after its first effect.
  In `cached-test` the predicate is evaluated among the two result reads
  and the write is either shared or repeated in the branches.
  `cached-next` stages the right side of the assignment separately
  from its write. `cached-input` moves a copy of the predicate input
  among those reads. `cached-hit` defers reads or a calculation to
  success. `cached-miss` returns early on failure. Both exits must
  preserve the write and all uses of the active result fields.
  A second pass leaves the extra field at the return in one arm.
  It saves the predicate input (`defer-input`) or pending value
  (`defer-update`) in its place, also trying a calculation on success
  (`defer-hit`) or delaying the field in the other arm (`defer-fill`).

All these moves are speculative. The proof rejects changes to opaque call
arguments, active return payloads or final mutable fields. The scheduler
never consults a helper implementation.

The [selection loop](../toolchain/learn/refine_command/lref_command.mkt)
tries at most 3,488 bodies for mutable full-state synthesis. Only the target
body is editable. The teacher digest and sealed interface must remain
unchanged. Every measured proposal must pass normal admission, examples,
tests, the selected all-input proof with zero assumptions and the
interpreter and native state checks. In `lean-full-state` mode, Kamotsu
checks the pinned toolchain before starting the search. It generates a
theorem for each candidate pair, checks it with Lean and replays it
with `leanchecker` before timing that candidate. An
ambiguous fit can fail proof even if it matches every supplied example.
The command refuses publication if no proposal qualifies.

For a focused follow-up, pass a comma-separated list such as
`--schedule-families snapshot-before-call,guarded-capture,peel-capture`
to mutable full-state `--synthesize`. Learn takes the bounded list of
proposals, retains the requested entries in their original proposal
order and assigns indices within the filtered list. Append `@N` to
select just the zero-based proposal N within one family, after body
deduplication and before filtering or proof. For example,
`--schedule-families invert-exit@0,recombine-result` keeps the first
`invert-exit` proposal and all `recombine-result` proposals. Every
selector must match and selectors cannot overlap. The report records
the selectors in `schedule_families`. Ordinals can change when schedules
are added. Use candidate digests to identify the same body across
searches. Omitting the option runs the full search.

Learn processes proposals in order. Each proposal must pass the
[admission and proof checks](../toolchain/learn/refine_command/lref_trial.mkt)
before timing. For each proved proposal the
[native benchmark](../toolchain/learn/benchmark_command/lbench_abi.mkt)
builds an unmodified release library exporting both functions. All libraries
and callers use Clang with `-std=c11 -O3 -fPIC -fwrapv -fno-strict-aliasing`.
The first admitted library provides one fixed teacher for the entire run.
The [caller](../toolchain/learn/benchmark_command/runner.c)
uses local dynamic library handles. Learn matches the public header and
fixtures across proposals by hashing the complete caller source. After independent proof and interpreter checks, byte-identical
libraries share the first representative's measurements.

The caller stages fresh copies of the entire row table in order. It
calibrates both sides together, up to 262,144 calls and a 16 MiB budget
for input copies and outputs (at least one table). Each timed interval
covers calls through the same function pointer site and output stores.
Input reset and checking every active return and final mutable argument
are outside the timer. Any mismatch aborts the search.

Each process collects 16 alternating pairs after four warm-up pairs using
thread CPU time. `native-paired-v2` screens by `p05_ns`, the nearest-rank
fifth percentile of candidate batch times divided by their respective
calls per batch.
This limits the effect of interruptions while requiring more than one
fast batch. For N sorted observations the zero-based index is
`(N - 1) / 20` with integer division.

1. Screen each distinct library in three processes. Keep all within 2%
   of the lowest latency. The number of finalists can exceed four.
2. Confirm these finalists in nine new rounds. Reverse both traversal and
   library load order every other round. Use the median of all 144
   teacher/candidate ratios from these new rounds (`pooled_speedup`).
   Each pair has equal weight. By default the earliest proposal within
   0.25% of the best relative latency wins.
3. Optionally pass `--tie-inputs FILE` with a second set of training
   rows in the same format as `--inputs`. In that mode keep candidates
   within 0.5% on the primary workload. If several qualify, measure only
   these contenders in nine rounds on the second workload. Use the same
   pooled estimator and take the earliest within 0.5% of the best relative
   latency. The extra rows undergo the same validation and never enter
   proposal generation.

All bands use the minimum cost for that stage as the reference. The
screen uses absolute time. Subsequent stages use `1 / pooled_speedup`
to account for shared clock and load variation between trials.
`selection_rule` records the bands, finalists and contenders. The `native`, `confirmation` and optional
`tie_break` records retain raw pairs under `runs`, library and caller
digests, load order, calibration and flags. `median_run` identifies the
process with the middle median paired ratio.

The winner can still be slower than the teacher. Confirm the result on
independent workloads before installing it. The new package carries a
replayable `learn.json` for the actual emitted pair and a separate
`synthesis.json` with input and output digests, proposals, timings and
zero-based `selected_attempt`. Each accepted attempt includes its braced
`body` and comparison `report`. In Lean mode each accepted report contains
`equivalence.lean`, and the selected report becomes `learn.json`.
To confirm another attempt, substitute just
that body in a fresh copy of the input package, save the corresponding
report as `learn.json` and run `learn --check-equivalence` on the copy
with the same `--equivalence` mode.
Replay of the selected package requires no search results.

### Superoptimize a mutable transition

Use `learn --superoptimize` to search beyond the initial set of schedules.
The [mutable synthesis](#synthesize-a-mutable-transition) requirements for
the two public functions, the standalone package and the input rows apply.
Choose a fresh output directory and a workload representative of the calls
you want to speed up. In this example, reserve a second set of rows for
a final comparison.

```sh
"$tools/kamotsu" --package "$library" learn --superoptimize \
    --item step::exact --as step::preview --opaque-callees \
    --prove-equivalent all --equivalence lean-full-state \
    --inputs "$out/training.json" --tie-inputs "$out/validation.json" \
    --optimize latency --selection native --target native \
    --compiler-profile release --search-budget 16 --confidence 95 --out "$out/optimized"
"$tools/kamotsu" --package "$out/optimized" learn --check-equivalence \
    --equivalence lean-full-state
```

Attempt zero copies the teacher body into the target, adapting parameter
names. This baseline is eligible for publication even when the original
target was an inequivalent placeholder. The budget counts distinct
non-baseline proposals, including rejections. It defaults to 16 and
accepts 1 through 128. Search may exhaust the available edits earlier.

The [search](../toolchain/learn/refine_command/lref_search.mkt)
expands only admitted candidates. It ranks parents by measured paired
speedup. Each batch takes at most four proposals, starting with the
fastest parents and visiting each at most once per pass. The [local rewrites](../toolchain/learn/refine_command/lref_neighbors.mkt)
move predicates across writes, reorder adjacent statements, change
early exits and join shared continuations. Each new body must pass the
all-input Core full-state check against the original teacher, ordinary
package admission, examples and interpreter checks before native timing.
Helpers are always opaque to the search and equivalence proof.
`--opaque-callees` makes that choice explicit.

`--target` accepts `native` or the host architecture, including `arm64`
for `aarch64`. The default `--compiler-profile release` uses the standard
release flags throughout. Use `--compiler-profile auto` if you can also
change the deployment flags. This measures the original with the standard
settings and with Clang unroll and inline thresholds of 2000 and 10000,
then fixes the faster profile for the entire search. A rewrite can be
faster under one profile and slower under another. Both modes use the
same external caller and fresh input copies for each comparison.
`synthesis.json` records the flags. Package build defaults stay unchanged.

The initial screen keeps distinct libraries within 2% of the lowest
fifth-percentile latency and always retains the baseline. Nine fresh
confirmation rounds nominate one challenger by median paired speedup.
A separate check runs 16 new processes with alternating library load
order. Each process casts one vote using its median paired ratio. The
optional `--tie-inputs` file supplies rows for this check only. Otherwise
the new processes use the original workload. A one-sided sign test requires
at least 12 wins for `--confidence 95` (default) or 14 for `--confidence 99`.
Ties count against the challenger. Both the confirmation and validation
pooled ratios must exceed one. Otherwise Kamotsu publishes the baseline.
These thresholds assume independent process outcomes. Timings can vary
with system load, compiler flags and the input distribution.

For `--equivalence lean-full-state`, Kamotsu regenerates a theorem for
the selected source, checks it in Lean and runs `leanchecker` before
publication. Use `--semantic` for Core full-state verification alone.
`learn.json` records the selected proof. The separate
`makoto.learn.superoptimization.v1` report in `synthesis.json` records
parent indices, rejected edges, raw timings, settings, validation votes
and the zero-based `selected_attempt`. Replay needs only the published
package and its proof. It does not establish a hardware speed guarantee.

### Tune a proved mutable transition

With Clang, add all three timing options to the full-state comparison.
For example, tune the two functions from the fitted package above. The
input file supplies benchmark cases only. Kamotsu proves the source pair
before trying any compiler settings. Every setting uses that same pair.

```sh
"$tools/kamotsu" --package "$out/fitted" learn --compare --equivalence lean-full-state \
    --item step::exact --as step::preview \
    --prove-equivalent all --inputs "$out/states.json" \
    --optimize latency --selection native --out "$out/tuned"
"$tools/kamotsu" --package "$out/tuned" learn --check-equivalence \
    --equivalence lean-full-state
cmp "$out/fitted/learn.json" "$out/tuned/learn.json"
```

For the symbolic checker on macOS or Linux, use `--equivalence full-state`
throughout both examples. The shorthand `--semantic` also works on
`--compare` and `--synthesize`. Pinning `lean-full-state` during replay
rejects a symbolic-only report. Lean checks Core execution. Native output
and timing still depend on the compiler and the benchmark environment.

Use a JSON array of 1–256 rows. Flatten the arguments in signature order,
records in field order (including private fields) and arrays in index order.
Use exact integers through 64 bits, optionally as decimal strings, and
Booleans or 0 and 1. An `Option` occupies a presence bit followed by its
payload coordinates. Supply zeroes for an absent payload. For example a
record with a Boolean and an `Option<[u8; 2]>` accepts
`[[true,1,3,4],[false,0,0,0]]`. Inputs must be fixed-size Copy values.
The file limit is 16 MiB, the nesting limit is 32, and the expanded input,
mutable post-state and result storage share a 1,048,576-cell limit.

After the all-input proof, the interpreter runs both functions on independent
copies of each row. The native harness resets the inputs before every pass
and checks each return and all final mutable arguments against the
interpreter after the pass. Only the calls through public function pointers
and the result stores are timed. Enum and option checks read active fields
only. Any mismatch stops publication.

The [native tuner](../toolchain/learn/benchmark_command/lbench_tune.mkt)
uses [`pool::next`](../toolchain/learn/pool.mkt) to explore six of sixteen
combinations of Clang's unroll and inline thresholds. It starts with
compiler defaults. A zero coordinate retains that default. One default
library supplies the teacher for every pair. The external caller also
stays fixed. Each setting recompiles only the candidate library, using
the same checked C source. Byte-identical libraries share timings.

Tuning and synthesis use the same [paired selector](../toolchain/learn/benchmark_command/lbench_paired.mkt).
Three screen runs supply `p05_ns` to the minimizer. Distinct libraries
within 2% of the best screen time advance to nine fresh confirmation
rounds. The earliest setting within 0.25% of the best relative latency
wins, based on the median of all 144 paired teacher/candidate ratios.
Optional `--tie-inputs FILE` uses the same 0.5% bands and second workload
as synthesis. Input validation and full-state checks cover both workloads.

The separate `latency.json` contains `selection_rule`, the zero-based
`selected_attempt`, and each attempt's `settings` and `representative`.
The `native`, `confirmation` and optional `tie_break` records include raw
timings, flags and artifact identities. The per-process fields at the
top of each attempt describe its representative's middle screen run.
Use the selected attempt's settings to rebuild and measure the library
in its deployment configuration before adopting them. The command leaves
the standard release recipe and deterministic `learn.json` unchanged.
Equivalence replay depends only on the checked sources and proof report.

## Prove equivalence to a teacher

The normal source proof establishes the declared contracts. To require
an additional equivalence proof before publication, use `--max-error 0`
and choose one of the following scopes. Kamotsu checks each proposal
before native timing and refuses to publish if none qualify.

| Option | What the checker establishes |
| --- | --- |
| `--prove-equivalent domain.json` | Equal lengths, row order and values for every valid input in the specified finite graph or tree domain |
| `--prove-equivalent all` | Equal executable behavior for all well-typed inputs under matching allocation outcomes, including supported changes to branches and loops |
| `--prove-equivalent all-success` | Equal returned values whenever every vector reservation succeeds in both executions, including supported changes to allocation schedules |

For a finite proof use a [graph domain](../examples/learn-length-graph/domain.json)
or a [tree domain](../examples/learn-length-tree/domain.json). The checker
runs both functions with contract checking enabled. By default it
injects no allocation failures. The default comparison ignores spare capacity and
requires successful returns for fallible functions. A discrepancy prints the input and first
different length or row. The training file plays no part in enumeration.

* Graphs include every vertex count from 1 to `max_nodes` and edge count
  from 0 to `max_edges`. Every endpoint and edge order is enumerated,
  including self-loops and repeated edges. Every node and edge feature
  independently takes each byte in `values`.
* Trees include every ordered shape from 1 to `max_nodes` nodes. Every
  integer payload independently takes each value in `values`. Boolean
  fields take both values. All declared integers must fit each field.
* When the final parameter is a step count, include a nonempty list of
  distinct unsigned lengths such as `"steps": [0, 1, 257]`. Enumeration
  pairs every length with every structure. The checker rejects `steps`
  on a function without this parameter.
* Bounds are at most 16 nodes and 16 graph edges, with 1–256 distinct
  values. Enumeration stops before execution if the domain exceeds
  65,536 cases. Failure, unknown contract checks, exceeding one million
  interpreter steps per call or exceeding 100 million combined steps
  leaves the claim unproved.

### Include every reachable allocation failure on a finite domain

Add `"allocation": "all"` to a finite domain as in the
[retry example](../examples/learn-allocations/README.md). This selects
`exhaustive-allocations-v1`. Both runs begin with the same stream of
Boolean answers. Only actual allocation attempts advance the stream.
Starting from all successes, the checker tries each possible next
failure up to the larger of the two observed allocation counts. It
repeats this process on the new paths, including retries. A mismatch
reports the input and zero-based failed attempt numbers.

The comparison observes equal returned rows or matching
`Err(AllocError)`. An error differs from a successful empty vector.
Spare capacity, allocation counts and the remaining allocator stream
are excluded. Exhausting one million path pairs or either interpreter
step budget leaves the claim unproved. This check models the Makoto
allocator oracle. Separate native drivers inject real allocation
failures into generated C.

### Check all well-typed inputs

The all-input check binds the executable call graph, including recursive
back edges, constants, vector operations and effects. Structural methods
renumber local references and erase source locations and ghost code.
The checker can use the following methods.

* `core-identity-v1` compares the full canonical executable bytes.
* `core-state-v1` compares the entire pure executable closure, including
  mutable arguments. The [state checker](../toolchain/learn/compare_command/lcmp_control.mkt#L446)
  normalizes the entry function's terminal branches. It can exchange
  `if !b { A } B` for `if b { B } A` when both sequences end in a return,
  the negation immediately precedes the test and its temporary has no
  other use. It numbers argument slots first and other locals by first
  occurrence after normalization. The resulting bytes must match exactly,
  including writes, projected loans, calls, active payloads and reachable
  callee bodies. The checker leaves loops and switches intact.
* `core-state-semantic-v1` checks [mutable transitions with opaque
  helpers](#prove-a-mutable-transition-with-opaque-helpers). Binary
  decision diagrams partition the inputs on each side's Boolean guards
  and two-arm option matches. This permits changes such as moving a
  cache write past a join, swapping operands of XOR or replacing
  `n >= 256` with `n > 255`. Each reachable return must agree on
  every scalar leaf of the result and mutable arguments. The checker
  handles Copy records, fixed arrays with checked indices, options,
  enum values and paired nested loops. Reachable arithmetic faults,
  different call sequences, unsupported operations or exhausted work
  and diagram limits leave the claim open.
* `core-lean-full-state-v1` records the [Lean full-state proof](#check-a-full-state-comparison-in-lean).
  Replay regenerates the theorem and checks it with Lean and `leanchecker`.
* `core-inductive-loop-v1` uses the same paired executor for an explicit
  `loop` check or as an automatic fallback for value and shared inputs.
  At least one loop must be reached. The proof checks the full return
  and all final mutable values.
* `core-return-value-v1` and `core-observational-v1` use the same checker
  with an [explicit final observation](#choose-an-equivalence-check).
  Their reports list ignored mutable parameters or selected paths respectively.
* `core-scalar-v1` matches control flow, calls and effects, then proves
  the differing straight-line scalar expressions equivalent. For example,
  `sum >= 256` and `sum > 255` have the same truth value for every
  unsigned 16-bit sum. The [checker](../toolchain/learn/compare_command/lcmp_control.mkt#L375)
  builds reduced ordered binary decision diagrams over the input bits
  of each changed region. All live result bits and the condition for
  arithmetic overflow must agree. Since each local comparison holds for
  every operand, it applies on each loop iteration and recursive call.
* `core-control-v1` checks changed scalar branches inside otherwise
  matching control flow. For instance, `if sum <= 255 { sum as u8 }
  else { 255u8 }` and `if sum > 255 { 255u8 } else { sum as u8 }`
  exchange the arms and guard the narrowing cast on the same inputs.
  The [control checker](../toolchain/learn/compare_command/lcmp_control.mkt#L217)
  tracks the input bits reaching each path. It compares initialized
  live values, paths that fall through or return, return bits and
  overflow conditions. Nested decisions can have different numbers
  of arms. An explicit terminal return can leave its else block as
  the following continuation. Loops, recursive calls, memory effects
  and allocation operations must still correspond. The checker limits
  pure regions to 32 levels of nested branches and charges 4,096
  statements across changed region pairs.
* `core-loop-v1` checks [guarded loop unrolling and peeling](../toolchain/learn/compare_command/lcmp_loops.mkt).
  A teacher can execute a guarded first step before the loop or repeat
  a guarded step at the end of each iteration. The checker compares the
  guard and every copy of the step, allowing renaming of private typed
  temporaries. State shared between copies keeps its identity. A repeated
  test must be read-only, so a false guard stays false until the next
  state change. The step may update state, allocate, push and return
  early. The checker folds matching copies and uses the control checker
  on the remaining programs. This argument covers zero, odd and even
  iteration counts without a bound on the number of iterations. Replay
  recomputes the locations and number of rewrites on both sides.

* `core-fusion-v1` checks [fusion of independent reductions](../examples/learn-fusion/README.md).
  Each adjacent top-level loop starts at zero, tests the same immutable
  length, advances by one and updates its own unsigned scalar accumulator.
  One pass over both accumulators preserves the order within each
  reduction. The [checker](../toolchain/learn/compare_command/lcmp_fusion.mkt)
  verifies the absence of cross-dependencies, other writes and calls,
  checks arithmetic ranges and requires matching possible bounds faults.
  It compares the remaining checked programs after fusion.
* `core-nested-fusion-v1` checks [independent inner loops and matching
  complete nests](../examples/learn-nested-fusion/README.md). Every
  fused axis needs a matching immutable extent, zero start, unit step
  and private counter. Each accumulator keeps its original update
  order, including when any dimension is empty. The report records
  innermost `depth` and the number of fused `levels`, omitting ones.
* `core-dependent-fusion-v1` checks a [producer followed by a
  reduction](../examples/learn-dependent-fusion/README.md). The producer
  writes one element of a private byte array. The consumer reads that
  same element at the same index. The producer cannot observe the
  running reduction. The checker matches trip counts and possible
  faults and preserves the order of each write before its reads.
  This works at the top level or inside a common outer loop and can
  compose with the reservation checks below. Replay recomputes the
  `dependencies` count. Shifted reads, feedback, escaping scratch
  arrays and separate whole nests that overwrite the same row are
  outside this proof.
* `core-allocation-v1` allows a strict proof across different reserve
  calls. It removes guarded zero requests and requests guaranteed to
  fit after a successful reserve on the same vector. A push spends one
  slot. The checker forgets capacity facts across unrecognized effects
  or control flow and retains every potentially failing request and its
  failure branch. A nested proof can include both transformations.
* `core-reserve-v1` is available only for `all-success`.
  The [reservation check](../toolchain/learn/compare_command/lcmp_reserve.mkt)
  recognizes successful `vec_try_reserve` calls on whole vectors and
  their private failure guards. It keeps argument calculations, every
  push and all other effects. Each original program must separately
  prove enough space for every push or extension before this check.
  Capacity reads, reused success flags and
  other unsupported control flow prevent this rewrite. When fusion
  also applies, the fusion proof reports both sets of rewrites.

**Choose the allocation assumption explicitly.** With `all`, the two
executions must agree under matching allocation outcomes. With
`all-success`, the claim concerns returned values only on inputs where
both reservation schedules succeed. It excludes spare capacity and
allocation failures. A teacher reserving eight slots up front can finish
on an allocator that fails a second growth request during a learned
decoder's per-row pushes. The [failure injection test](../toolchain/learn/training/sequence_checks/allocation_test.mkt)
demonstrates this difference. Replay checks the domain and the recorded
reservation and fusion counts. A strict request never silently switches
to a conditional proof or a finite domain.

These checks compare executable Core. They do not establish resource
usage, fault locations or correctness of machine code. [Loop-carried
dependencies](#verify-optimized-models-in-makoto), changes in the sequence of pushes and exhausted proof
budgets can leave a true claim unproved. All-input graph synthesis can
propose a self-contained invalid-input branch, which must also pass the
comparison.

To repeat the proof, point `--package` at the emitted directory and run
`learn --check-equivalence`. Kamotsu checks the source inventory, compiles
the package, regenerates the claim from the two checked functions and
compares it with `learn.json`. Check the recorded domain when reviewing
a report. A finite proof says nothing about inputs outside those bounds.

## Choose an architecture

`--architecture auto` compares the applicable families below. Pass a family
name to restrict the search. The Makoto learner has `constant`, `affine`,
`tree`, `error-tree`, `boosted`, `relu`, `deep` and `scale`. The others need
`kamotsu learn`. A `u16 -> u8` command with default sampling and
latency retains the original `scale` behavior when `--architecture` is omitted.
Other numeric signatures default to automatic selection. The learners
for [sums and differences](#learn-coordinates-for-generated-code),
[curved boundaries](#learn-a-curved-boundary) and
[rings](#learn-rings-and-nested-boundaries) are separate programs.

| Family | Candidate calculation |
| --- | --- |
| `constant` | Midpoint of the observed minimum and maximum, minimizing the worst absolute error for a constant |
| `affine` | Weighted sum of inputs plus a bias, divided by a positive integer |
| `bit-tree` | A binary decision tree for each output bit, also considered in automatic wide-record search |
| `tree` | Compare greedy regression trees at depths 1, 2, 3, 4, 6 and 8 with the error-bounded tree below |
| `error-tree` | Fit constant leaves directly to `--max-error`, up to 256 leaves and depth eight |
| `boosted` | An integer bias plus a sum of up to eight [shallow trees](#combine-shallow-integer-trees), each of depth at most one or two |
| `relu` | A linear term plus a weighted sum of up to 1, 2, 4 or 8 rectified affine functions, followed by integer division |
| `deep` | Two to four hidden layers with one learned ReLU per layer, skip connections from the inputs and an integer output layer |
| `gnn` | One to eight rounds of incoming messages, one to four hidden bytes per vertex and up to eight outputs at a root, each vertex or each generated step |
| `fold` | [Sequence reductions with an affine readout](#learn-an-order-sensitive-fold) for scalar slices and vectors. For recursive records, a shared bottom-up rule over child results or one to four hidden bytes per subtree, optionally followed by a sequence decoder |
| `scale` | The special unsigned channel model `x / d` with a divisor between 256 and 65,535 |

For `--architecture error-tree`, the [fitter](../toolchain/learn/general/bounded.mkt)
sorts each coordinate separately and keeps tied inputs together. It extends
each leaf as far as the label range permits. A midpoint is within error
`E` for every label in a leaf exactly when the range has width at most
`2E`. This gives the minimum number of contiguous leaves for that
coordinate. Balancing the leaves minimizes the worst path length for
that partition. If the best single coordinate needs more than three leaves
or none works, the fitter also tries all depth-two splits across coordinates
when the scan fits its work limit. Failure can mean the search hit a limit.
There is no global optimality guarantee for multiple coordinates.

`auto` and `tree` retain the greedy proposals, including the balanced
depth-eight fallback for up to 256 distinct scalar inputs. Choose
`--optimize accuracy` when preserving more exact labels matters more than
reducing depth. The [benchmarks](learn-ordered-trees.md#trees) show how
the tradeoff changes with the data.

For example, these six labels allow a tree with one split. The generated
function returns 1 for inputs up to 3 and 4 otherwise. All six predictions
are off by one, which the requested budget permits.

```sh
work=$(mktemp -d)
printf '%s\n' '[[0,0],[1,0],[2,0],[3,2],[4,3],[5,5]]' > "$work/rows.json"
sh toolchain/learn/general/learn.sh --examples "$work/rows.json" \
    --architecture error-tree --max-error 1 --out "$work/fit"
```

The [regression fitter](../toolchain/learn/general/fit.mkt) adds one
hidden unit at a time. It tries individual coordinates, pair sums and pair
differences, learns a threshold, then refits the output weights by least
squares. Floating-point training proposes integer coefficients and divisors.
The learner scores the quantized models using checked integer arithmetic,
division toward zero and saturation to the output type. The generated code
uses integer operations. For a single unit, the emitter can combine the
linear terms on each side of the threshold and remove redundant clamps.

The [regression checks](../toolchain/learn/general/study.mkt) fit the
same curve twice and compare every coefficient at widths 1, 2, 4 and 8.
They also check that the affine fitter returns no candidate for an empty
training set and predicts the label of four identical examples without
adding a hidden unit.

The [deep fitter](../toolchain/learn/general/network.mkt) grows a
network one layer at a time. After the first layer each unit depends on
the previous activation. It tests thresholds learned from the data and
thresholds fixed at zero, refitting the output weights across all available
activations. An unused final layer is discarded. The search is bounded
and can miss valid models. The `channels::brightest` example learns two
successive maxima and checks their result against the original contract.

### Learn a lookup on sorted keys

Use `--keys FILE` to predict the index of a key in a sorted slice. Run
this from the repository root with the self-hosted tools built.

```sh
work=$(mktemp -d)
sh toolchain/learn/general/learn.sh examples/learn \
    --item search::binary_search --as search::lookup \
    --keys examples/learn/keys.json --out "$work/search"
cat "$work/search/src/search.mkt" "$work/search/learn.json"
```

The [fitter](../toolchain/learn/lookup/stride.mkt) chooses the smallest
positive divisor that predicts the most unique keys at their original
positions. Equal keys occupy positions but never count as hits. For the
sample table, dividing by 1,000 predicts all 32 positions. The
[guard](../toolchain/learn/lookup/guard.mkt) checks bounds, equality and
both neighbors before returning an index. On a miss or a tie the original
search chooses the result.

Supply 1 to 65,535 nondecreasing `u32` values in a JSON array of at most
1 MiB. At least one unique key must have a reachable position. Name two
existing public functions in one library module. The teacher must search
directly, without helper calls. Use the sortedness and membership clauses
in [search.spec.mkt](../examples/learn/src/search.spec.mkt) for both
functions. The launcher accepts `--optimize latency` and `--selection static`.

The launcher checks exact indices and membership on the first 32 entries
or the entire shorter slice. It queries each distinct key there plus zero
and `u32::MAX`, then runs the package tests and examples before writing
the new directory. The `makoto-lookup/1` report separates full-table hit
counts from probe counts and includes a digest of the original key file.
The [two-step example](../examples/learn/README.md) carries a review pin
from the channel fit to the lookup fit.

To exercise the [Makoto training command](../toolchain/learn/training/ltrain_command.mkt)
with proofs, use a self-hosted compiler and the stages of a complete
Makoto installation. Set `seed` to the compiler executable and `prefix`
to the directory containing `bin/kamotsu` and `libexec/makoto`.

```sh
sh toolchain/learn/training/build.sh "$seed" "$work/training" "$prefix/libexec/makoto"
"$work/training/bin/kamotsu" --package examples/learn learn \
    --item search::binary_search --as search::lookup \
    --keys examples/learn/keys.json --selection static --out "$work/checked"
"$prefix/bin/kamotsu" --package "$work/checked" check
"$prefix/bin/kamotsu" --package "$work/checked" test
```

The command checks the input package first. It keeps the target contract
and teacher implementation fixed, replays proofs and runs examples on the
candidate, then compares the two functions on the probes. The published
`makoto.learn.v1` report includes the proof counts, interpreter steps and
selected attempt. Use `--selection native` with a new output path for paired
timings. A failed measurement stops publication.

To count interpreter steps, compile the fitted library with the full
Makoto front end. The following commands use the same `work` directory
as the fit above. The example imports no standard library modules.

```sh
seed=$PWD/target/toolchain/makoto-seed
KEEP="$work/bin" sh toolchain/front/check.sh "$seed" makotoc
sh toolchain/learn/writers/check.sh --build-replay "$seed" "$work/replay"
mkdir "$work/std"
cp std/intrinsics.spec.mkt "$work/std/"
"$work/bin/makotoc" emit-core --std "$work/std" "$work/search" > "$work/search.core"
"$work/replay" --lookup "$work/search.core" search::binary_search \
    examples/learn/keys.json search::lookup
```

The [replay tool](../toolchain/learn/lookup/lookup_replay.mkt) admits the
canonical Core program and checks both functions' signatures, sealed
postconditions and reachable code. It checks membership independently
and requires the same index even when more than one index is valid.
Omit the final name to measure just the teacher. The 34 queries above
take 1,840 steps in binary search and 1,146 in the fitted function.
On `[9,10,20,20,40]` the same fitted function takes 227 steps against
183 for binary search. These counts describe the supplied program and
bounded probes. They establish neither package provenance nor a proof
for other inputs.

### Combine shallow integer trees

Use `--architecture boosted` when several inputs contribute separate
steps to one output. For instance, a single decision tree needs at least
64 leaves to count how many of six sensors read at least two on the full
four-level grid. Six one-split trees can each contribute zero or one.
Try the same example with a standalone table.

```sh
work=$(mktemp -d)
python3 - <<'PY' > "$work/sensors.json"
import itertools, json
rows = itertools.product(range(4), repeat=6)
print(json.dumps([[x, sum(v >= 2 for v in x)] for x in rows]))
PY
sh toolchain/learn/general/learn.sh --examples "$work/sensors.json" \
    --architecture boosted --optimize size --max-error 0 --out "$work/fit"
cat "$work/fit/src/model.mkt"
```

The [fitter](../toolchain/learn/general/boosted.mkt) grows a tree on the
remaining signed errors, then revisits the leaf values of earlier trees.
It retains six fractional bits during fitting. At budgets of two, four
and eight trees it rounds leaf differences to integers, refits the integer
corrections and chooses a bias that centers the remaining error range.
It collapses identical branches and removes zero corrections.
The emitter checks every partial sum in signed 64-bit arithmetic and
applies the output bounds once, after the last correction.

The [general learner tests](../toolchain/learn/general/study.mkt)
check the tree depths, signed corrections and predictions on unseen
inputs. A separate [snapshot test](../toolchain/learn/general/boosted.mkt)
checks that a longer search preserves the earlier models. To run the
tree and ensemble tests without building a package, use

```sh
work=$(mktemp -d)
sh toolchain/learn/general/build.sh target/toolchain/makoto-seed "$work/tests" study-tests
"$work/tests"
```

`model.bias` and `model.trees` describe the selected ensemble in addition
order. The selected trial reports `capacity` (tree limit) and
`depth_limit` (per-tree limit). Fewer trees may remain after pruning.
Each scalar output has its own independent search. The ordinary numeric
refit uses up to 4,096 observations, and every supplied row must pass
the error check before publication.

Automatic search tries ensembles of at least two trees for inputs with
multiple numeric columns. For a single coordinate, `auto` already considers
an interval partition. Request `boosted` explicitly to try it there.
Use `--optimize size` to favor a compact expression. Static latency
ranking counts additions and can prefer a single tree. Greedy residual
splits can miss interactions, and a fit on observed combinations alone
does not establish accuracy on new combinations. See the
[held-out and native benchmarks](learn-boosted.md).

## Compare two objectives on the same function

Use the `out` directory from the first example. Both commands
allow the same one-level error and explore the same families.

```sh
for goal in latency accuracy; do
    sh toolchain/learn/general/learn.sh examples/learn \
        --item tone::exact --as tone::preview --max-error 1 \
        --architecture auto --optimize "$goal" --out "$out/$goal"
    cat "$out/$goal/src/tone.mkt"
done
```

The latency objective often selects division by 256. The accuracy objective
can recover the rounding formula with bias 128 and divisor 257. Look at
`model.trials` to see the error and cost of each proposal.

## Pin the public specification during fitting

Use `--package-review` with the general learner to record the
[sealed interface and source inventories](../toolchain/learn/review/README.md).
For an existing package, `input_sources` identifies the original files.
`output_sources` identifies the fitted package. `review_digest` covers
the candidate's public specifications and policy. Replacing a body can
preserve the review even though the inventory changes.

Pass `--expect-review sha256:…` with a trusted digest to require a match.
This also requests the inventory fields. The learner checks the original
library, any new declaration, each fitted candidate and the package ready
to publish. A pin for the old library will refuse an added public function.
For a standalone table the first review is of the generated declarations.
Both options require sealed public functions. A matching digest supplies
no approval signature or proof of the fitted code.

Use `--message-format json` for a machine-readable fit result. A successful
`learn` event carries the output path and the same report as `learn.json`.
A rejected table or an unfit model emits a `K0603` diagnostic. A missing
or mismatched required review emits `O0915`. No candidate is published
on either failure.

## Read the selection report

The Makoto learner writes one JSON object with these fields.

| Field | Content |
| --- | --- |
| `specification` | [What the new function promises](#what-the-generated-specification-covers) |
| `choice`, `choices` | Which model in rank order passed the final check, and how many were ready to try (at most 16) |
| `model` | Parameters of the selected model, row counts and the `trials` with their errors, costs and rejection reasons |
| `fit` | Errors of the model on every observation |
| `observations` | How the inputs were chosen and whether they cover every input |
| `rows_digest` | Identity of the ordered input matrix |
| `labels_digest`, `examples_digest` | Identities of the ordered labels and the original file for [labeled tables](#learn-from-input-and-output-examples) |
| `check` | Number of inputs that the finished function ran on, and with `--compare` its errors against the original |

It follows steps 1 to 3 below. Then it compiles the first model with contract
checks, runs it on every input and checks the package tests and examples.
If a candidate fails, it tries the next one. If none pass, no output
package appears. It measures no times, so
`latency` means the estimated cost. The remaining text describes the
`makoto.learn.v1` report of `kamotsu learn`.

The first three steps below describe ordinary regression. Graph networks
use the bounded search above and folds score composed subtree predictions.
For those structured proposals the initial ordering uses capacity for
latency, emitted source length for size, or maximum then total error for
accuracy. The same verification and native timing steps follow.

1. Kamotsu deterministically shuffles the rows, takes up to 4,096 and sets
   aside one fifth (rounded up) for validation. Each trial records its
   `validation_before_refit` errors on those excluded rows when available.
2. It refits each model with the validation rows included. Explicit `scale`
   searches and every `error-tree` trial use all measured rows for this pass. Each trial records its own `refit_rows`. Every refitted model
   is scored over **all** observed rows. Infeasible, duplicate or unsafe
   candidates are marked in `trials`. The refit score includes training rows.
3. It orders feasible proposals according to `--optimize`. The default
   `latency` first estimates arithmetic and branch cost along a longest path.
   `size` uses the byte length of a model expression with standardized input
   names. Both use validation error and final error to break ties.
   `accuracy` prioritizes maximum error, then total error, validation error
   and cost. This ordering determines which proposals reach verification.
4. In rank order the command emits a body and runs ordinary compilation,
   proof replay, tests and contract examples. It verifies the teacher and
   sealed specification are unchanged and compares the candidate's actual
   interpreter results against both the integer model and teacher on every
   observed row. It then checks any requested equivalence proof.
   Failure can advance to the next candidate. For independent
   regression outputs it tries combinations by increasing sum of ranks.
   A GNN with multiple outputs is evaluated as one candidate. Up to 16
   attempts are allowed. If none pass, no output package is published.
5. Outside wide-record search the default for latency is `--selection native`.
   Kamotsu compiles each
   passing proposal and the teacher with the release C backend and Clang
   at `-O3`. The lowest median candidate time per call wins, with ties
   resolved by the initial order. The teacher is a baseline. The best
   learned model can still be slower. Use `--selection static` to take the
   first verified proposal without timing. This is the only mode for
   `--optimize size` and `--optimize accuracy`.

Native selection uses Clang on macOS or Linux. Windows also supports
timing pure functions in a standalone program. In Git Bash, set
`MAKOTO_LEARN_WINDOWS_CC` to the absolute Windows path of
[`toolchain/host/windows/cc`](../toolchain/host/windows/cc) and provide
Clang and LLD. The [graph benchmark](../examples/learn-function-table/bench/run.sh)
sets this variable for its own invocations. Shared-library timing still
requires macOS or Linux.

Each candidate uses the
same deterministic subset of observations, up to 256 fixed inputs or 64
variable-sized inputs. Graph arrays also limit this batch to 65,536
output bytes per implementation, including padding. Lookup uses its own
key probes. The runner compares
both implementations against their respective interpreter results, warms
up, and alternates which implementation runs first over 16 pairs. If a batch
is too short for the clock to register, it restarts all pairs with twice as
many repetitions, up to 262,144 calls per implementation per batch. Compilation
and correctness checks are outside the timed region. A native error stops
publication. The measured time is **batch throughput** in nanoseconds per
call and can include vectorization and inlining. It varies with host load and
input distribution. Check production workloads separately before deploying.

The [`makoto.learn.v1` report](../toolchain/learn/training/ltrain_report.mkt)
records source and teacher identities, proof
counts, selected model parameters, trial scores and rejection reasons. For
structured output, `model.outputs` follows the flattened result layout.
`attempts[].ranks` gives the zero-based model rank per coordinate for each
verification attempt. `validation.exact` counts completely matching output
values. Maximum error is the largest absolute coordinate error.
`validation.exhaustive` states whether the observations cover the full domain.
For variable inputs `validation.inputs_digest` identifies the JSON observations
and `rows_digest` identifies the feature matrix. `selected_attempt` is a
zero-based index into `attempts`. In native mode each passing attempt has a
`native` object with the compiler, host, batch dimensions, raw
`paired_batch_ns` in teacher/candidate order, and median `teacher_ns` and
`candidate_ns`. The `speedup` field is the median of the paired ratios.

Relative file arguments use the working directory. Without `--out` the
command writes to `target/learn/M-G` under the package for `--as M::G`.
Each output path must be new. The new package contains the source inventory
and the current fit report. It omits the old proof lock, so the manifest or
default selects the proof profile. Use `--expect-review DIGEST` to pin the
reviewed specification on both sides. A report is informational. The
compiler independently checks the emitted source even if the report is removed.
