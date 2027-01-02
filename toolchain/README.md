# Makoto bootstrap toolchain

The [compiler](src/compiler.mkt), [local package driver](tools/package.mkt),
[source checker](tools/source.mkt), [proof search](tools/search.mkt)
and [witness audit](tools/audit.mkt)
are written in Makoto. A previous seed can rebuild them without Cargo,
Rust, Kamotsu, Lean or network access. The target is C11 on a 64-bit Unix
host. Shell scripts assemble the first inputs, invoke the C compiler and
linker, compare outputs and run tests. The generated runtime uses libc and
POSIX file operations. The measurements here are for macOS ARM64.

**This toolchain is experimental.** Use the production Kamotsu toolchain
for full source proofs, package releases and verification. The bootstrap
compiler emits runtime checks and accepts a subset of Makoto. Both
compiler modes pass clients for the 118 standard modules embedded in
this snapshot. The [expanded client tests](../docs/native-proof-tasks.md#expanded-standard-library-clients-on-2026-12-29)
track coverage of the larger standard library. See the
[pinned library kit](../libraries/standalone/README.md) for the source
revisions and host libraries used by the separate library tests.

## Check a locked input without emitting C

The bootstrap installs `makoto-validate` alongside `makoto-checked`.
It reads the same framed source from standard input and reports
diagnostics on standard error. It returns zero on success and writes
nothing to standard output. Check the package command's exit status
before passing its output to the validator.

```sh
(
    set -eu
    out=$PWD/target/toolchain
    dir=$(mktemp -d)
    trap 'rm -rf "$dir"' EXIT
    "$out/makoto-package" locked "$pkg" "$lock" > "$dir/input"
    "$out/makoto-validate" < "$dir/input"
)
```

The [Makoto generator](tools/check_frontend.mkt) derives the validation
modules from the compiler sources during bootstrap. It suppresses C
output while retaining argument evaluation, including checked slices
and integer conversions. The [comparison test](check-frontend-test.sh)
checks the result and diagnostics against the checked compiler.
Validation covers the bootstrap frontend. Source proof replay and
independent release verification are separate checks.

## Stored Core compatibility

After bootstrapping, run `PATH=/usr/bin:/bin sh toolchain/core/check.sh target/toolchain`.
Both compilers build the [Core reader and writer](core/README.md).
They decode the eight [stored 0.1 programs](../crates/makoto-core/tests/golden),
rebuild the canonical bytes and compare both digests with the published
list. The [0.2 checks](core/services-check.sh) exercise omitted defaults,
payloads, effects, intrinsics and new executable and specification nodes.
Both profiles must agree on all eight old images.
The [source check](package-tests/core-golden.sh)
is separate. A stored image cannot establish how a compiler lowered
the source or whether its obligations hold.

## Prime root counts

The [native dependent checker](reciprocity/native.md) checks both root
counts for every prime, Euler's pentagonal theorem and the complete
unramified Artin proof graph. With the [pinned data](../examples/learn-reciprocity/README.md)
present, run `PATH=/usr/bin:/bin sh examples/learn-reciprocity/check.sh native`.
Replay uses Makoto and the system C11 compiler without Lean. Use
`check.sh dependent` for the smaller archive-free checks, including
the quadratic theorem, Euler's identity and the inert cubic case.

Run `PATH=/usr/bin:/bin sh examples/learn-reciprocity/check.sh metatheory`
to check the [dependent calculus soundness proofs](reciprocity/metatheory.md)
with a separate Makoto implementation of higher-order logic. The full
proof of correspondence with the executable kernels remains open.

The standalone [prime law checker](reciprocity/README.md) replays the
quadratic and cubic root counts for every prime. To verify the archived
certificate without training the learners, run

```sh
sh examples/learn-reciprocity/check.sh verify examples/learn-reciprocity/prime.proof
```

This runs the [native series checker](reciprocity/series.mkt) for
Euler's pentagonal theorem. The [full profile](reciprocity/foundations.md)
adds the Artin proof and checks every exported dependency using Lean's
empty kernel.

## Integer search

The [Learn example](../crates/makoto-learn/examples/minimize.mkt) runs
the [integer optimizer](learn/minimize.mkt) with a caller-owned history.
Supply spans once, request a point with `minimize::next`, then append the
coordinates and measured cost together. Check `minimize::stop` after
each measurement. On an objective error, discard the pending search.
The [range regression](../crates/makoto-learn/examples/minimize/ranges.mkt)
checks each target run against the untargeted proposal sequence.

```sh
sh toolchain/learn/check.sh target/toolchain/makoto-seed
work=$(mktemp -d)
sh toolchain/learn/build.sh target/toolchain/makoto-seed "$work/minimize"
"$work/minimize"
```

See the [regional study](../examples/learn-minimize/scaling/regions/README.md#reproduce)
for both policies, the live callback comparison and archived results.

The [calibration walkthrough](../examples/learn-minimize/README.md) uses
the [search runner](learn/big/search.mkt) for eleven linked
objectives. The [layout tool](learn/big/layout.mkt) uses the compiler's
declarations to generate typed calls for scalars, arrays, Copy records
and borrowed inputs. The runner accepts inclusive bounds, numeric
candidate lists, [byte sequences](learn/big/sequence.mkt),
[reading histories](learn/big/recursive.mkt),
[directed graphs](learn/big/graph.mkt),
[three optional guides](../examples/learn-minimize/README.md#try-a-guide) and
[resumable checkpoints](../docs/learn-minimize.md#save-inspect-and-resume-a-search).
For machine types the [fixed-width adapter](learn/big/fixed.mkt) uses
the same box and pool solvers as the integer studies. Guides, saved and
resumed runs, and arbitrary-precision types use the exact solver.
Add [`--json`](../examples/learn-minimize/README.md#inspect-the-search-order)
for the ordered measurements, model family, effective domain and
replay counts. The [report](learn/big/model.mkt) identifies the linked
source files and does not certify a package.
The [history linker](learn/big/links.mkt) expands up to eight immutable
nodes for the pinned seed. This is specific to the linked history example.
The [signed reading example](../examples/learn-minimize/README.md#search-signed-readings)
builds a [development compiler](maintainer/signed-bytes/build.sh) in a
private directory. Its `&Vec<i8>` support is outside the qualified seed
and package proof profile. Run `sh examples/learn-minimize/scaling/big/check.sh`
to check all eleven objectives and the signed vector compiler changes.

The [frozen package check](../examples/learn-minimize/README.md#check-an-objective-in-a-frozen-package)
uses the seed and package driver to check a scalar objective and an
optional guide without running the package. The [admission tests](../examples/learn-minimize/scaling/big/layout/admit-check.sh)
cover private functions, companion declarations, cross-module calls,
literal range limits and changes to a locked package. To run a trusted library, use
[`search.sh --locked`](../examples/learn-minimize/README.md#search-a-frozen-library).
The checked compiler applies runtime contract checks to the linked
program. A locked guide runs in a local worker so a failed prediction
can be skipped. The [integration test](../examples/learn-minimize/scaling/big/layout/locked-check.sh)
checks probe counts, resumed searches after failed predictions and the
saved measurements after a failed objective call.

## Hidden graph and tree benchmarks

Run `sh toolchain/learn/hidden-check.sh target/toolchain/makoto-seed`
to build the fitters and run their tests and full benchmarks. The
[graph study](learn/hidden_graph/study.mkt) checks unseen paths and
two independent senders. The [tree study](learn/hidden_fold/study.mkt)
checks root and per-node predictions against independent subtree sums.
The [root tests](learn/hidden_fold/root_tests.mkt) compare the circular
state buffer with a full history for shared children, mixed channels
and links up to 65 rows back.
The [joint output study](learn/structured_outputs.mkt) fits three graph
outputs from shared states and checks three widths of hidden tree state.
The [learned length study](learn/length/study.mkt) learns when to omit
or repeat rows on rings and alternating chains. It checks the predicted
bytes against predecessor readings and running sums.
These studies share the [signed readout search](learn/readout.mkt).
The [structured study](learn/structured/study.mkt) measures scalar
graph search, signed node and edge projections and an affine tree fold.
The timings exclude compilation, comparisons and test data construction.
To build just one study, choose `graph`, `fold`, `outputs`, `length`,
`structured`, `sequence`, `stream`, `stop`, `predicate`, `function`,
`generalize`, `tree_budget`, `boosted`, `induction_ranking`, `audit_labels`,
`counterexamples` or `memory` and supply new output paths.

```sh
sh toolchain/learn/hidden-build.sh target/toolchain/makoto-seed structured target/study target/study-tests
target/study-tests
target/study
```

Run `sh toolchain/learn/sequence/check.sh target/toolchain/makoto-seed`
for the separate [sequence study](learn/sequence/study.mkt). It checks
both the text and `--jsonl` reports. Predictions must match an
[independent dense loop](learn/sequence/dense.mkt) and the expected
bytes for graph countdown, weighted switching and tree transfer.

Run `sh toolchain/learn/stream/check.sh target/toolchain/makoto-seed` for
the [stream study](learn/stream/study.mkt). It checks individual rows
and bulk output against [teacher formulas](learn/stream/cases.mkt),
seeks to the last row at `usize::MAX` length and checks both report
formats. Set `SANITIZE=1` for address and undefined behavior checks.

Run `sh toolchain/learn/stop/check.sh target/toolchain/makoto-seed` for
the [stopping study](learn/stop/study.mkt). It compares row iteration
and flat prediction against [independent formulas](learn/stop/teachers.mkt).
The tests check the first crossing for all 65,536 pairs of input bytes.

Run `sh toolchain/learn/predicate/check.sh target/toolchain/makoto-seed` for
the [Boolean stopping study](learn/predicate/study.mkt). The
[learner](learn/predicate/split.mkt) compares thresholds, equality and
individual bits of the row, context and low position byte. The
[supplied functions](learn/predicate/feedback.mkt) receive the full
row index. The checks include parity, positions past 256, malformed trees,
and paired timings for single rows and bulk prediction. To keep the raw
samples, choose an unused executable path and run

```sh
sh toolchain/learn/hidden-build.sh target/toolchain/makoto-seed predicate target/predicate
target/predicate --jsonl
```

Run `sh toolchain/learn/function/check.sh target/toolchain/makoto-seed` for
the [full-position study](learn/function/study.mkt). Its
[learner](learn/function/rules.mkt) can distinguish rows 256 steps apart
even when their bytes match. It tries arithmetic expressions and bounded
decision trees before storing exact combinations of position, row and
context. The generalizing fits exclude that table. The checks cover
capped runs, conflicting observations, both prediction paths and both
report formats. To save the raw timings, use a new output path.

```sh
sh toolchain/learn/hidden-build.sh target/toolchain/makoto-seed function target/function
target/function --jsonl
```

Run `sh toolchain/learn/function/generalize-check.sh target/toolchain/makoto-seed`
for the [generalization study](learn/function/generalize.mkt). It trains
on even inputs and checks every odd graph byte and all 16,384 pairs of
odd tree bytes against [independent formulas](learn/function/holdouts.mkt).
The benchmark includes an evolving counter alongside a fixed guard and
tests decisions past position 65,535. Use the `generalize` build option
and pass `--jsonl` to the executable for the raw timing batches.

Run `sh toolchain/learn/trees/check.sh target/toolchain/makoto-seed` for the
[shallow tree survey](learn/trees/survey.mkt). It checks all 66,027
datasets against the [published counts](../docs/learn-ordered-trees.md#trees)
and prints the CSV. An independent partition search checks every
eight-point table. To build a standalone copy, use the `tree_budget`
option. The comparison measures model cost and prediction error.

Run `sh toolchain/learn/geometry/check.sh target/toolchain/makoto-seed`
after changing the shared [tree nodes](learn/trees/nodes.mkt),
[greedy fitter](learn/trees/greedy.mkt) or [bounded fitter](learn/trees/bounded.mkt).
It checks the [geometry study](learn/geometry/study.mkt), including
multi-output probe order, weights, projection ties and invalid answers.
The [interpolation sampler](learn/geometry/views.mkt) also serves the
conic study. Run `sh toolchain/learn/conic/check.sh target/toolchain/makoto-seed`
and `sh toolchain/learn/plane/check.sh target/toolchain` to check the
conic results and those three end-to-end learners.

The [general learner](learn/general/learn.sh) fits the functions of
`docs/learn.md` with up to 16 booleans or integers of at most 32 bits.
It has [linear, ReLU](learn/general/fit.mkt) and [deep](learn/general/network.mkt)
models, [greedy](learn/general/tree.mkt) and [bounded](learn/general/bounded.mkt)
trees and [boosted](learn/general/boosted.mkt) trees. The
[search](learn/general/general_search.mkt) ranks them, and the shared
[launcher](learn/plane/learn.sh) runs the finished function on every input.
Run `sh toolchain/learn/general/check.sh target/toolchain` after changing one
of these files or the [arithmetic they share](learn/real.mkt). It compares 360 fits
with pinned results and learns, checks and refuses functions end to end.

Run `sh toolchain/learn/general/digest-check.sh target/toolchain` for
independent row, label and file digest checks. Run
`sh toolchain/learn/general/package-check.sh target/toolchain` for package
tests, companion examples, candidate retries and publication refusals.
The launcher builds a [private example checker](maintainer/learner-examples/README.md)
on demand for proposals the pinned compiler cannot run.

Use [saved function evaluation](learn/evaluate/README.md) to run a
library on new inputs, including integers wider than 128 bits.
Its [private compiler](learn/evaluate/meter/README.md) counts execution
steps and active calls per row. Each check has its own specification
budget. A later operand or binding can settle an unknown condition
within that budget. Run
`sh toolchain/learn/evaluate/meter/check.sh target/toolchain` to compare
results with the checked compiler and exercise both sets of limits.
`sh toolchain/learn/evaluate/saved-check.sh target/toolchain` trains and
reopens two packages, tests a comparison across package directories and
checks the three [wide objectives](../examples/learn-bigint/src/cost.mkt).
The JSON reports identify the locked sources and measure the supplied
rows. Add [`--package-review`](learn/review/README.md) to include the
source inventory and candidate specification review digests for each
library. These reports carry no release proof.

For the default sampler, follow the [multi-output example](learn/geometry/study.mkt#L626).
Use `views::start` and `views::observe` for one to eight outputs. The
first accepted answer fixes the width. `state.order[k]` is the original
pool index for measurement `k`. Its encoded labels occupy
`state.outputs[k * width..(k + 1) * width]`. Keep typed arguments and
execution costs aligned with that order. Stop at `forms::NONE`.
The scalar cut-search adapter uses `views::resume` and `views::tell`.

For reports, iterate `0..views::count(&state)`. The result of
`views::kind(&state, i)` is `views::NEAREST` for the joint view,
`views::DIRECTION` for the projection or a zero-based axis index.
`views::weight(&state, i)` and `views::coefficient(&state, j)` return
raw binary64 bits. The coefficient index `j` follows input feature order.

Run `sh toolchain/learn/boosted/check.sh target/toolchain/makoto-seed` for
the [six-sensor study](learn/boosted/study.mkt). It compares all 80
size-ranked results, including signed targets, direct family requests
and [held-out combinations](../docs/learn-boosted.md#held-out-combinations).
The `boosted` build option produces the standalone CSV driver.

Run `sh toolchain/learn/induction/check.sh target/toolchain/makoto-seed`
for the [induction ranking study](learn/induction/study.mkt). It learns
the cost table from 46 primitive tasks, then checks the three search
orders on 21 held-out tasks at both work limits. The `induction_ranking`
build option produces the same 126-row CSV with fresh median timings.

Run `sh toolchain/learn/induction/labels-check.sh target/toolchain/makoto-seed`
for the [paired teacher audit](learn/induction/labels.mkt). It compares
the ordered requests, labels and emitted expressions of 32 teacher pairs
at two query limits. The `audit_labels` build option produces the standalone
64-row CSV. The check also runs module tests and compares the full
[report](learn/induction/labels.csv).

Run `sh toolchain/learn/induction/multiple-check.sh target/toolchain/makoto-seed`
for the [wide and multiple-exception comparisons](learn/induction/multiple.mkt).
The check verifies the [96 wide panels](learn/induction/wide.txt) and
compares all 960 shared rows with and without parity. It also compares
the 224 shared multiple-exception rows, replays the historical miss from
512 additional teachers, tests argument refusals and checks the
[four multiple-exception reports](learn/induction/multiple.txt).
The default check includes five of the [archived sweeps](learn/induction/archive.txt).
Append `--archive` after the seed path to run all 80 sweeps, compare
both policy rows for each of 123 replays with the original panels and
check the [combined results](../docs/learn-adaptive.md#query-costs-across-70528-panels)
across 70,528 distinct panels.
Use the `counterexamples` build option for the [standalone commands](../docs/learn-adaptive.md#reproduce).

Run `sh toolchain/learn/memory/check.sh target/toolchain/makoto-seed`
for the [response memory client](learn/memory/study.mkt). The check
compares ten fits with the [reference counts](learn/memory/expected.txt)
and checks every teacher call, serialized model and prediction. It
compiles nine emitted functions and compares them with the fitted
memories and teachers on two held-out panels. The twelve-input table
tests both exhaustive prediction and refusal at the source size limit.
Build with `memory` and pass `--calls`, `--parameters`, `--checks`
or `--expressions` to the resulting executable. The [learner guide](../docs/learn.md#learn-a-memory-of-whole-responses)
describes how to supply a teacher.

Run `sh toolchain/learn/memory/wide/check.sh target/toolchain` for the
[package adapter](learn/memory/learn.sh). It learns from checked library
functions, rewrites a copy of the target and runs the package tests.
The [wide record example](../docs/learn.md#fit-a-memory-in-a-library)
uses an [isolated compiler build](maintainer/array-options/README.md)
for an optional array field. The pinned compiler must still reject
that fixture. These checks produce runtime observations only.

Run `sh toolchain/learn/bit_tree/check.sh target/toolchain` to check
[binary decisions on wide records](../docs/learn.md#fit-bit-trees-in-a-library).
The [scalar reference](learn/bit_tree/reference.mkt) compares decisions
and predictions with the packed fitter under both compilers. The
[package command](learn/bit_tree/learn.sh) shares the memory learner's
library checks. The suite compiles whole-word expressions, cross-bit
tests and projections from optional arrays. Set `MEMORY_ARRAY_TOOLS`
to reuse the same checked array experiment across both suites.

Run `sh toolchain/learn/identity/check.sh target/toolchain` to compare
the [Core model writer](learn/identity/README.md) with 11 reviewed
Norito functions under both compilers. The same suite checks
[`--measure-core`](../docs/learn.md#measure-a-record-reader) on a memory
and a bit tree. It reuses `MEMORY_ARRAY_TOOLS` when set. The optional
report fields describe the teacher and the emitted function on the
validation panels. They do not certify the package.

Run `sh toolchain/learn/action/check.sh target/toolchain/makoto-seed` for
[byte-valued actions](../docs/learn.md#learn-one-discrete-action).
The [client](learn/action/study.mkt) checks wide inputs, counter thresholds,
short rows and refused fits. It prints all three-bit and four-bit trees
in preorder. Compare the first 256 lines with the [independent table](learn/action/truth.txt)
and the next 65,536 with the digest in the [check](learn/action/check.sh).

## Standard modules and imported types

A 0.2.0 toolchain manifest can import items from `std::bytes`,
`std::path`, `std::fs`, `std::env`, `std::json_text`, `std::json_value`, `std::bit_text` and
`std::string`, among other modules. [Numeric clients](numeric-import-test.sh)
use `std::statistics`, `std::bigint` and `std::uint`. The package driver follows imports in
the original sources and binds implementations, contracts and proof
companions to the source lock. The [carried files](tools/standard.mkt)
are generated from the standard library at qualification time. No external
copy is needed by an installed driver. Some modules are kept at an
[older text](maintainer/standard-older.txt) because `makoto-derive`
establishes more of it or because a test pins its independent archive. The [retirement inventory](../docs/rust-retirement.md)
records which changes still need qualification. To compare the frozen
table with a checkout, run the following command from the repository root.

```sh
sh toolchain/maintainer/standard-source.sh target/toolchain/makoto-seed
```

The [locked clients](standard-client-test.sh) exercise scalar trait
imports, an owned byte writer, byte fields, source searches and
little-endian reads and writes. The [module sweep](maintainer/standard-modules-test.sh)
checks a separate locked client for each module. It links OpenSSL when
the generated client includes the TLS binding. Shared dependencies
contribute their checked examples once per importing client.

```sh
BIN=$PWD/target/toolchain SANITIZE=1 sh toolchain/maintainer/standard-modules-test.sh
```

The default sweep compares the installed module names with the pinned
client list. The [Makoto scanner](maintainer/standard-closure.mkt)
counts example declarations in each locked input using the compiler
lexer, including primitive trait calls such as `u64::cmp`. The list
pins both the declared and emitted counts. The current 118 clients
exercise all 29,219 linked examples, including all 307 in the
`byte_writer` client. The counts refer to the embedded source snapshot.
Later edits to `std/` require a new source table and new package pins.

The compiler keeps the declaring module when checking
[`Option<Vec<module::Row>>`](record-vector-option-test.sh).
A [match on a fresh call](fresh-owned-option-test.sh) can move
an owned record into a local when the other arm returns.
[Nested vector fields](nested-vector-loans-test.sh) can be borrowed
together when the paths are disjoint. Borrowing the whole record
while mutating one of those fields is still an error.
The [standard import results](../docs/native-proof-tasks.md#checking-all-113-standard-imports-on-2026-12-29)
distinguish runtime checks from source proof coverage.

To test an updated standard source table before refreshing the pinned
clients, use `--discover`. It selects a public item from every carried
module and requires a check for every example. A final module name
limits this run to one import and its
dependencies. Use the seed, driver and checked compiler built from
the same source tree as the table.

```sh
BIN=$PWD/target/toolchain SANITIZE=1 sh toolchain/maintainer/standard-modules-test.sh --discover
BIN=$PWD/target/toolchain SANITIZE=1 sh toolchain/maintainer/standard-modules-test.sh --discover cmp
```

To replay source proofs for the 23 independently pinned imports, run

```sh
BIN=$PWD/target/toolchain sh toolchain/maintainer/standard-modules-test.sh --payloads
BIN=$PWD/target/toolchain sh toolchain/maintainer/standard-modules-test.sh --payloads leb128
```

Each row of [standard-payloads](maintainer/standard-payloads) names
an import and item, the SHA-256 of its serialized evidence, and the
independently checked source payload pin. The sweep validates the
locked input, compares a fresh candidate with the reference, then
issues and replays evidence against that reference. The full run checks
3,572 proofs including shared dependencies once per import. Selecting
an unpinned module fails. Use the module sweep above for executable
examples from every carried module.

The [files client](owned-results-test.sh) joins a relative path, writes
a file once, checks a read limit and compacts its contents. The client
uses `?` to take ownership of the byte vector on success and propagate a
signed host error on failure. A match can inspect the successful value
as a shared byte slice. [String construction](string-import-test.sh)
and [snapshot lookup](environment-test.sh) use methods on imported
records. A host snapshot is taken on each call and can contain sensitive
data. It requires the environment and allocation effects. Test runs use
a synthetic environment.

The compiler recognizes `use std::task;` and supports a subset of
`task::spawn(move || …)`. The [joined task tests](joined-task-test.sh)
pass scalars and shared mutex handles to named workers and consume
the resulting tasks with `task_join`. A detached worker can receive
an owned message and a shared mutex. The launcher drops both captures
if thread creation fails. Threaded applications link with `-pthread`.

The [record exchange tests](exchange-field-test.sh) show how to move
a job into a lock helper, take a result out of a record, and exchange
its buffers with a reply. A transferred local must be at its final
use. Inside a loop, each iteration must create its own donor.
Shared access to an optional field only borrows its payload.

A [linear enum](linear-enum-test.sh) can hold distinct inline handles
in different variants. For example, a transport may own a TCP stream,
a TLS stream or no handle. A match through an immutable loan lends
the selected handle until the end of the arm. A function taking such
an enum by value must match its sole argument exhaustively and consume
each live payload. A local sum may take the first handle parameter
at entry. It may be borrowed repeatedly before the final transfer.
The [WebSocket fixture](maintainer/README.md#websocket-transport)
uses these rules for reads, writes and closing a stream.

Generic collections and grouped module imports remain open.
An unresolved standard module stops lock generation.

The [generic record regression](generic-record-test.sh) exercises a single
specialization with one or two type parameters. In the supported cases
the compiler applies the same substitution to the implementation and
its companion before type checking. Multiple specializations of the same
record remain unsupported.

## Start without Rust

From a clean checkout or the root of the extracted bootstrap kit, run

```sh
PATH=/usr/bin:/bin sh toolchain/bootstrap.sh --snapshot
```

Use a C11 compiler as `cc` or set `CC` to its executable. The checkout
uses gzip and either `sha256sum` or `shasum`. The kit includes plain
`seed.c`. The bootstrap checks the starting translation's SHA-256 before
compiling it. The digest detects drift. Authenticate the checkout itself
before trusting the starter or its digest.

The bootstrap image is a generated translation of the Makoto compiler.
The verified S0 compiler, the previous seed and the locked package build
all reproduced the same C. The [compiler](seed.qualification) and
[rule selector](source-pinned/share.binary) pins cover 10,302 and 1,075
obligations respectively. Qualification replayed every original witness
from both native releases.

To inspect the starter and compare an independent regeneration from
the repository, use

```sh
work=$(mktemp -d)
gzip -dc toolchain/seed.c.gz > "$work/starter.c"
sh toolchain/bootstrap.sh --qualify
cmp "$work/starter.c" target/toolchain/makoto-seed.c
```

`--qualify` uses the production toolchain. To refresh the image, compare
the S0 output with a rebuild from the previous seed first. Compress the
matching C with `gzip -n -9` and record the SHA-256 of the uncompressed
bytes in `toolchain/seed.sha256`. CI compares both routes.
`--seed /path/to/makoto-seed` starts from an executable. With no arguments
the script uses a local executable in `target/toolchain` if present, or
the pinned snapshot otherwise.

To make a portable kit, run `sh toolchain/kit.sh`. It builds and tests an
isolated copy with the packaged sources before publishing
`target/toolchain/makoto-seed.tar.gz`. The initial C is a generated
bootstrap artifact. You must trust the starting seed and host toolchain.

The bootstrap first accommodates an older emitter, then requires two
generations of the current compiler to produce identical C and linked
executable bytes. The package driver discovers its own sources, creates a
source lock, and reproduces its own input, C and executable. It rebuilds
the compiler from its manifest and compiles every verification tool from
a locked package. Tests run before installation into `target/toolchain`.

`--snapshot` also requires the final generated C to match the starter and
verifies the exact framed inputs for five tools. The
[compiler](seed.qualification), [driver](package.qualification),
[statement checker](claims.qualification), [example checker](examples.qualification)
and [witness audit](audit.qualification) pins
commit to the input, the ordered statement archive and the number of
obligations. `makoto-derive` rebuilds that archive from source and proves
each statement independently. Authenticate all five files with the checkout.
They record externally checked translations of these frozen revisions.
They cannot establish completeness for arbitrary new source. `--seed`
allows development on changed sources without these pins.

To repeat the compiler check after installation, run

```sh
out=target/toolchain
"$out/makoto-package" locked toolchain "$out/compiler.seed.lock" > "$out/compiler.input" &&
    "$out/makoto-derive" qualified "$out/compiler.input" toolchain/seed.qualification
```

## Build a package

From either the repository root or the extracted kit, try a locked build
of the compiler itself.

```sh
out=target/toolchain
"$out/makoto-package" freeze toolchain "$out/source.lock" &&
    "$out/makoto-package" build-locked toolchain "$out/source.lock" > "$out/rebuilt.c" &&
    cmp "$out/makoto-seed.c" "$out/rebuilt.c"
```

| Command after `makoto-package` | Standard output |
| --- | --- |
| `tree DIR` | SHA-256 of a frozen export, including non-compiler files |
| `verify-tree DIR SHA256` | Same digest, after matching a trusted pin |
| `verify-catalog DIR EXPORTS` | Count of verified trees in a pinned export list |
| `source DIR` | Resolved input stream for the compiler |
| `lock DIR` | A `makoto-seed/1` source lock |
| `source-pins SOURCES` | Ordered name, revision and tree digest for each current Git source |
| `port-pins SOURCES PATCH_DIR` | Ordered development patch pins after checking the source revision and patch bytes |
| `freeze DIR NEW_LOCK` | No output. Exclusively creates a new source lock |
| `locked DIR LOCK` | Resolved input after checking the lock |
| `build DIR` | Generated C |
| `build-locked DIR LOCK` | Generated C after checking the lock |
| `build-checked DIR` | Generated C with runtime contract checks |
| `build-checked-locked DIR LOCK` | Generated C with runtime checks after validating the source lock |

The checked builds use the same compiler entry point as
`makoto-checked`. They check contracts when the generated program
runs. [Driver tests](package-test.sh) compare all emitted bytes,
change a dependency's postcondition, check that the old lock fails
without output and run the new build to observe the failed contract.
Use the separate source verifier to establish proof obligations.

For a directory of immutable exports made from the revisions in
[`export-sources.toml`](../libraries/export-sources.toml), run

```sh
target/toolchain/makoto-package verify-catalog "$CATALOG" libraries/export-sources.toml
```

For current sources and development patches, use the separate
[offline staging checks](maintainer/README.md#current-library-sources).
Both pin commands finish validation before writing any entries. Trust
the catalogs separately. Release and services patches use older exports.

This offline check reads the repository's ordered catalog format. Each
entry has a GitHub URL, a 40-digit revision and a SHA-256 tree pin.
It reads the named directories only. Trust the catalog separately.
The [tree reader](tools/tree.mkt) sorts relative path bytes and hashes
each Git file mode, space, path, NUL and binary content digest in order.
It rejects symbolic links within an export, Git metadata and special files.
Keep the root and its ancestors stable while checking. The limits are
8,191 files, 32 directory levels, and 16 MiB each for a single file and
the complete index. A tree digest establishes content equality with the
pin. Compilation and proofs require their own checks.

The driver reads `Kamotsu.toml` and `src/main.mkt`, follows leading
`mod` declarations, and resolves transitive local path dependencies with
`[library]` module lists. The [package tests](package-test.sh) exercise
standalone libraries and trees with shared dependencies. Each dependency
inherits the intersection of its requested capabilities and those granted
by its ancestors.
A root may declare a direct dependency module explicitly. The
[resolution checks](explicit-test.sh) cover declaration order, shared
dependencies, repeated names and transitive visibility. The
[codec check](maintainer/codecs.sh) independently reconstructs the
source stream for a real three-dependency driver.

For a root with `strict_dependencies = true`, the driver requires a
direct dependency on every package in the resolved graph. A library
with dependencies must mark all those edges `visibility = "public"`.
The same rule applies to a binary exposing public items. The
[strict dependency checks](strict-dependencies-test.sh) also cover
the single-file private binary case, changed pins, undeclared
transitive dependencies and malformed visibility settings. Strict
packages nested below the root remain unsupported in this snapshot.

Manifest support is deliberately narrow. The bounds are 65,535 bytes
per manifest, 128 modules and 128 dependencies per manifest, 16 dependency
edges per path and 16 MiB per input buffer. Paths may name subdirectories
or [ancestors](parent-test.sh) with leading `..` components, including `../..`. The driver resolves up to 1,024 packages. It
rejects cycles and incompatible identities. Shared dependencies receive
only capabilities granted on every incoming path. A lock can describe
`io`, `alloc`, `env`, `fs`, `time`, `rand`, `net` and `thread` requirements.
Resolution alone does not provide these runtime services. Library roots use a
synthetic empty entry point. Use `-DMAKOTO_TEST` to run library tests.

For a library with a supported `[generator]` recipe, the resolver
checks the Wasm header, the tool digest and the ordered input digest.
It requires the listed outputs to be present among the locked sources.
The [recipe tests](recipe-test.sh) change capabilities, file contents
and paths. Reproducing generated outputs from the tool is still open.

The lock is a SHA-256 digest of a domain tag and NUL-delimited manifest,
name, implementation, specification and proof bytes in resolution order. Preserve
the lock separately. It detects changes to those bytes. It does not pin
the host tools or a release policy. `freeze` creates a new file only after
successful resolution. It checks writes, synchronization and close. Never
use a file from a failed command. An interrupted write can leave a partial
file. Choose a fresh path outside the source tree and keep production locks
separate. The driver never fetches packages or runs generators. Both the resolver and audit assume
trusted containing directories. Only the final path component is opened
with symlink rejection. Neither command enumerates unrelated directory
entries. Keep the source tree immutable throughout a build or audit.

## Check a binary package directly from source

A dependency-free 0.2 package can be checked using a trusted
[inventory pin](source-pinned/BINARY.md). The checker resolves the
package, regenerates the entire ordered statement archive and proves
every entry. It does not read a compiled artifact or Ofuda. Only
the second command below tests the package against the trusted pin.

```sh
out=target/toolchain
"$out/makoto-derive" source-binary-candidate-v1 "$pkg" > "$work/candidate"
"$out/makoto-derive" source-binary-v1 "$pkg" "$trusted_pin"
```

Review the candidate independently before using it to qualify a new
revision. An unsigned pin generated from the program being checked
cannot authenticate its own source. Both commands reject unresolved
claims. The candidate command writes nothing to stdout on failure.

To build directly from the verified source, use the installed
`makoto-derive` with a trusted pin. The compiler reads the same in-memory
module stream used to regenerate the statements. It never reopens the
package after proving it. Only use the output when the command succeeds.

```sh
work=$(mktemp -d)
"$out/makoto-derive" source-binary-build-v1 "$pkg" "$trusted_pin" > "$work/program.c" &&
    cc -std=c11 -O2 -Werror=return-type "$work/program.c" -o "$work/program"
```

Use `source-binary-build-checked-v1` for runtime checks. If you need the
verified source stream for a separate compilation, save it first.

```sh
work=$(mktemp -d)
"$out/makoto-derive" source-binary-input-v1 "$pkg" "$trusted_pin" > "$work/input" &&
    "$out/makoto-seed" < "$work/input" > "$work/program.c"
```

This binds the compiler input to the proof. The compiler, C toolchain
and host still have to be trusted for the resulting executable.

The library commands accept the same operation as a final argument
`--build` or `--build-checked`. Choose the archive or model revision
named by the authenticated pin. The library entry point runs the
generated tests and proposals when compiled with `-DMAKOTO_TEST`.

```sh
pins=toolchain/source-pinned
"$out/makoto-derive" source-archive-v1 "$pins/aead" "$pins/aead.pin" --build-checked > "$work/library.c" &&
    cc -std=c11 -Werror=return-type -DMAKOTO_TEST "$work/library.c" -o "$work/test" &&
    "$work/test"
sh toolchain/source-build-test.sh "$out/makoto-derive" "$out/makoto-package" "$out/makoto-seed" "$out/makoto-checked" full
```

If a source pin is wrong or a claim remains open, no translation is
emitted. In build mode the list of open claims goes to standard error.
A later translation error may leave partial C. Check the exit status
before compiling or installing any output.

## Verify a locked source package

The [source checker](tools/source.mkt) implements the experimental
`makoto-seed-affine/7-word/15-local/1` profile. The following commands use a previously
built kit or a bootstrapped checkout. They require no graph export,
production compiler or proof service.

The experimental word extension admits a strict range on a `u32` count
and a guarded, pure, two-argument word definition. The second parameter
must be the middle name in the guard. Every application checks both
argument domains, the original guard, and the domain of the return
value. The original definition is checked independently at arbitrary
typed arguments. The executable function still needs its own proof.

For `u32` and `u64`, the [word translation](tools/affine.mkt) supports
unsigned right shift, wrapping left shift and bitwise OR. It records
each operand range as a separate obligation. A shift count must be
strictly below the width even for wrapping left shift. The translation
uses ordinary subtraction for a modular word difference only after
checking operand bounds and nonnegative difference.

A fresh, universally quantified word represents each distinct operation.
A repeated use may reuse the word only if the operation, widths and
the complete affine forms of both ordered operands agree. This uses
determinism at equal inputs. The translation makes no additional
assumptions about values of distinct operations. All domain checks
are repeated on the current path. Unsupported expressions and resource
limits leave obligations open. This rule cannot generally establish
different bitwise formulations of the same computation.

The new profile has distinct source and certificate identities. The
previous verifier remains necessary to check older bundles. Never
substitute the new status line or header in archived evidence. The
[isolated rotation cases](word-cases) preserve the implementation
and specification of the two pinned SHA2 helpers. These do not
establish their callers or the SHA2 package.

After the bounded proof pass and before reporting success or emitting
any evidence, the checker runs the silent
[frontend](tools/source_frontend.mkt) on the same resolved bytes.
The build uses the existing [projector](tools/check_frontend.mkt) and
the ordinary compilation mode. In a pure definition, ordinary addition
returns a mathematical integer. A model that promises a machine word
cannot return that integer, even when the addition is by zero.

A cached result records the path after its two range facts were added.
When that path is no longer an ancestor, the checker reinstates only
those two facts. It never imports a condition from the other branch.
Each occurrence must still establish its own operand domains.
The u32 XOR parity cache uses the same range check.
The [branch and type tests](word-cases/regress) include a repeated
out-of-range shift, a false assertion after an early return, and an
unused ill-typed model.

In an inline postcondition the compiler lifts ordinary sums to
mathematical integers. When comparing a sum of two named `usize`
values with another named `usize` value, the checker proves that the
intermediate lies between zero and twice the maximum word value. A
signed 128-bit temporary therefore suffices. The original comparison
is proved separately. The machine addition and subtraction checks
in executable bodies are unchanged.

The [fits](word-cases/fits) and [Unicode](word-cases/unicode) packages
isolate original Norito declarations. The former includes a guarded
subtraction. Both are independent of the remaining payload functions.

The [membership test](word-cases/membership) checks the original Norito
scalar width against its integer model. The only accepted new models
are pure predicates on one mathematical integer with a disjunction of
one to eight equalities to unsuffixed word-sized numerals. The supported
call has a named usize parameter cast to int in a postcondition. The
comparison uses the exact embedding of words in integers. Both the
binder and the literal sequence come from the resolved declaration.
The [combined package](word-cases/trio) checks all three helpers in
the same module. These counts overlap the individual packages.

The isolated [hexadecimal digit](word-cases/digit) rule checks a
specific pair of complete declarations. It resolves the model and
checks each binder and operation before translating the two shifts.
The executable narrows before multiplication and the model after it.
Both counts must be defined, less than 16 and equal. For the same
unsigned 16-bit input, shifting right by these counts and masking
with 15 yields the same value in 0 through 15. The translation checks
the remaining claims for every integer in this range. It checks the
machine additions separately and compares the result to both branches
of the model under their own guards. No code point or digit table
is assumed. The masked value argument belongs to the trusted
translation. The arithmetic checker replays the generated claims.
This rule does not expand a digit call in an arbitrary caller.

The [base-128 example](word-cases/varint) uses the original Norito
loop and its recursive model. Check any proof with the same source
tool and lock that produced it. The checker regenerates 13 loop and
21 model claims. This rule applies only to the two complete declarations
with the specified tokens and consistent distinct binders. It does not
summarize calls in general.


For a private or public pure function that maps a fieldless local
enum to a literal usize, the [stride example](word-cases/stride)
uses exhaustive cases. The parameter type must identify a declaration
in the same module. The body and inline postcondition each match on
that parameter, contain every variant once, and return unsuffixed
literals. The translator reads both tables independently, aligns
entries by constructor and submits one equality for each variant.
The frontend must also accept the program.

In this rule the translator is trusted to enumerate the whole type
and associate both matches with the parameter. The checker only
replays the resulting equalities. Different constructors can have
identical normalized arithmetic goals. Check every site identifier
and occurrence, including the source identity and its order. The
[limit fixture](word-cases/limit) exercises all 16 supported cases.
A seventeenth constructor, payload, partial table or more general arm
expression leaves this rule unavailable.

The [cursor example](word-cases/advance) checks the original
Norito `can_advance` against its private `final_position` definition.
Its four obligations cover both outcomes of each of two tests. They
are part of the 44 obligations in the example. A separate proof of
the payload code supplies the other 40.

The rule accepts two pure comparisons on each side, selected by a
comparison of the same u64 field with 0, 1 or 2. It resolves the two
parameters of each declaration separately. The selector field and
the usize bound must identify the same declarations on both sides.
The model must be the local target of the actual call, and its
nonnegative test must still be present. The translator introduces
independent words for the selector, bound and candidate position at
their full ranges. Each path assumes only its own two guard outcomes
in addition to those ranges. It checks the result against the
conjunction of the nonnegative test and that path's model comparison.

The trusted part includes name resolution, record layout and field
selection, word ranges, widening the candidate to a mathematical
integer, and enumeration of all four paths. The linear checker
replays the arithmetic claims. This rule does not establish that a
caller constructs a valid iterator or that a complete decode succeeds.

The [shared field example](word-cases/read) checks Norito's
`text::length` on a shared reference to a local record. The declaration
can contain word fields and fixed byte arrays. The implementation
returns one `usize` field or a literal. Its single postcondition compares
the result with a field or a literal. Only 0, 1 and 65535 are supported
as comparison or return literals.

The translator checks both parameter bindings and resolves the record
and fields in their module. Each distinct word field is an independent
input over the full range of `usize`. Reading the same field twice uses
the same input. The arithmetic checker replays the comparison. In
particular, the size of the array does not imply that the stored count
is at most 65535. The proof establishes the returned value alone.
It gives no guarantee of valid UTF-8 or a safe slice of that length.

Separate modules may each define the same public projection name in a
library of shared projections with an empty entry point. For repeated
names the checker requires one matching local companion per implementation
and checks that module lookup resolves each declaration back to its
implementation. Each record and projected field still needs its own local
declaration. This restricted case excludes calls, imports, aliases and
uses of the repeated name outside declarations. The ordinary scalar,
cursor, layout and call rules keep their existing resolution checks.

The [layout example](word-cases/length) takes a fieldless local enum
and a u64 and has a separate public contract. A pure call passes a
test for inequality with one constructor and the unchanged word to
an earlier private prefix function. The prefix obligations must have
succeeded in this module. The companion compares its own parameter
with its own constructor. Its other branch calls the same mathematical
declaration used in the prefix proof, on that same word. Bind the call
in the companion, independently of the executable caller.

For each constructor check the argument range, the domain of the
model when selected, and both postconditions. Only the verified
callee's bound and selected result equation enter the path. The
constructor used by one selector cannot supply the other. The model
induction remains required. The translation trusts the frontend,
parameter and declaration resolution, and specialization of the two
source predicates. Indirect selectors, unsupported argument changes
or a forward call without a proven prefix leave the obligation open.

The [prefix example](word-cases/prefix) adds a private function taking
a Boolean selector and an unsigned word. The true branch calls the
previously proved loop on that word. The proof checks the input range
and model domain, then instantiates the checked postcondition at the
same argument. Both calls must resolve to the declarations used by
the loop in this module. The false branch returns eight. Its two
claims use neither call nor any hypothesis from the true branch.

There are 40 claims in this example. The 13 for the loop and 21 for
its model are still mandatory. The six new claims belong to the two
branches. The trusted translator checks the call sites, establishes
which earlier postcondition applies, and generates the arithmetic
obligations. The arithmetic checker alone cannot justify this step.
A different order, different model declaration, additional effects
or changed arguments fall outside this rule. Use the same profile,
source and lock to build and verify an unsigned bundle.

The trusted translation identifies unsigned right shift by seven and
nonnegative division by 128 with the unique integer q satisfying
128q ≤ x ≤ 128q + 127. It reconstructs the defining equation of the
model on each side of the guard. Domain and strict descent use arbitrary
mathematical integers. The range proof uses induction over ten nested
domains starting at 0 through 127, growing each upper limit h to
128h + 127 and capping the tenth at the maximum unsigned 64-bit word.
Each step checks that the quotient belongs to the prior domain before
using the preceding range. The loop checks all three entry and step
invariants, the cast domains, shift, counter addition, decreasing
operand and final postcondition. It restores the exit path without
the hypotheses from the loop body. The source correspondence and
induction rule belong to the translator. The independent arithmetic
checker replays the resulting linear obligations.

A private proof model can have the same spelling as the model imported
by an exported contract. Lookup uses the declaration that contains the
call, with a separate scope for an expanded model body. After expansion,
lookup returns to the caller. The tests cover public, private and
reversed versions of the digit, width predicate and base-128 functions.
Earlier experimental word profiles must not be used to certify these
programs. Preserve older signed receipts with their own verifiers.

The word profile also handles a private literal `u64` constant,
a pure two-word specification with one immutable local binding, and
the `u64` operations XOR, AND, complement and wrapping addition. The
compiler checks each constant and resolves the name in its module.
A binding takes precedence over a constant of the same name. Each
operation has a distinct identity. In particular a wrapping sum has
no assumed relation to an ordinary unbounded sum. Verification checks
the declared model independently, and also checks both arguments and
the resulting value at each application.

The [isolated mask case](word-cases/simdutf8) preserves the two constants,
the equality helper and its original model from the pinned SIMD UTF-8
library. The test in [lanes.mkt](word-cases/runtime/lanes.mkt) checks
the complete byte in every lane, including the lower bits of an unequal
result. Append the test to a disposable copy of `src/simdutf8.mkt` only
for runtime testing. The certificate covers the helper and its model
without this test. A matching error in both bodies can satisfy their
agreement contract, so keep the independent comparison as well.

```sh
set -eu
out=target/toolchain
work=$(mktemp -d)
for name in transfer fill search mask codec divrem ledger; do
    pkg=examples/$name
    "$out/makoto-package" lock "$pkg" > "$work/$name.lock"
    sh toolchain/release.sh build "$pkg" "$work/$name.lock" "$work/$name"
    sh toolchain/release.sh verify "$pkg" "$work/$name.lock" "$work/$name"
    "$work/$name/program"
done
```

Keep the source lock separately. The two-file bundle is unsigned. To
check it, the shell driver rebuilds the executable from independently
verified source and compares the bytes without executing the supplied
program. Reproduction requires the same host C compiler, linker and
target. This local format has no production policy or review status.

* `makoto-source prove DIR LOCK` derives ordered obligations, generates
  weights and replays the serialized witness for each before writing
  a proof stream to standard output. The header binds the profile,
  source lock and exact compiler input. Each claim binds a graph digest,
  source site, class and ordinal. The inner arithmetic encoding is
  shared with the production direct witness checker.
* `makoto-source verify DIR LOCK PROOF` independently constructs each
  obligation from the locked sources. It consumes one certificate per
  claim in order and runs the [kernel](../crates/kamotsu/src/native_proof/kernel.mkt)
  without invoking search. Missing, extra and malformed evidence fail.
* `makoto-source emit DIR LOCK PROOF` verifies again, then compiles the
  same memory buffer. Check its exit status before using generated C.

The [executor](tools/execution.mkt) checks all functions over fresh
bounded inputs, plus concrete examples, tests and calls. It supports
Booleans, unsigned scalars, exclusive scalar loans, comparisons,
addition, subtraction, early returns and selected output calls.
Preconditions are premises at entry and obligations at call sites.
Each exit has its own postcondition checks. Contracts use mathematical
addition and subtraction. Executed operations require range proofs on
the reached path. The checker assumes successful host I/O.

The second profile revision adds induction for straight-line loops with
invariants and an unsigned decreasing measure. The [executor](tools/execution.mkt)
checks the invariant at entry, replaces writable values with arbitrary
values, assumes the invariant and checks the body under the guard.
It proves preservation and strict decrease, then checks the continuation
under the invariant and negated guard. A symbolic `u32` buffer tracks its
length and one arbitrary word. A store distinguishes that index from the
unchanged indices. Quantified properties can inspect current and entry
values at the bound index. The original [fill program](../examples/fill)
exercises both properties.

Revision 3 adds guarded paths and early returns inside loops, plus
`Option<usize>` constructors and two-arm matches. The [ordering rule](tools/ordering.mkt)
checks the full two-index definition of nondecreasing order up to renaming.
It proves adjacent comparisons for concrete inputs and instantiates both
directions of the order at symbolic reads. The unsigned midpoint rule
requires a separate proof of `lo < hi` and treats `lo + (hi - lo) / 2`
as any index in that half-open interval. The [search program](../examples/search)
checks the successful lookup and the quantified absence guarantee.

Revision 4 checks `u32` XOR expressions, pure two-word model functions
and calls to lemmas in proof companions. It represents an XOR expression
by the input words occurring an odd number of times and the combined
constant mask. Equal representations denote the same word. Each lemma is
checked for arbitrary arguments and at calls. The `by bits` annotation
never discharges a claim on its own. The [mask package](../examples/mask)
exercises the lemma, concrete cases and the symbolic identity.

Revision 5 checks the [codec](../examples/codec) on arbitrary 16-bit
words and byte pairs. The verifier represents each word by two bytes,
tracks the order of the lanes through shifts, masking and disjoint
addition, and proves that a narrowing cast discards only zero bits.
It checks two-element sequence models and the stated bounds of the
mathematical integers in the proof companion. The [runtime tests](codec-test.sh)
also exercise all 65,536 words.

Revision 6 checks [signed division](../examples/divrem). The
[translator](tools/truncation.mkt) recognizes exact definitions of
truncation and absolute value up to renaming. A machine division or
remainder requires a nonzero divisor and excludes the minimum word
paired with −1. The mathematical model still covers that pair. Each
symbolic operand pair shares quotient and remainder variables. Only the
product with the same divisor may simplify to the dividend minus the
remainder. Signed remainder bounds are trusted arithmetic facts.
Equating Euclidean and truncated division requires a separate sign proof.

Revision 7 verifies [ledger](../examples/ledger) for arbitrary slice lengths.
The verifier matches the prefix sum and its update lemma up to binder
renaming. It checks the base case, recursive descent, recurrence and
frame conditions for changes at a single index. A call must establish
the index bounds and the update lemma before changing the total.
The [execution checks](ledger-test.sh) cover mutable word slices, snapshots,
checked compound writes, both unit tests and the three transition examples.

Concrete calls inline up to 32 iterations
over at most 16 words. Unsupported operations and exhausted bounds fail
closed. Other limits include 16
arguments, 16 independent scalar variables, 512 arena nodes, 512 claims
per item, 128 rows per branch and 128 counterexample branches. This is
a separate source interpretation. It does not regenerate the production
Core or Ukehi statements. The source-to-C translation and host toolchain
remain trusted. See the [source tests](source-test.sh) for false source,
proof and artifact mutations.

## Array contracts and examples

The [model tests](array-model-test.sh) cover fixed arrays projected
from a returned record, a model call or a saved parameter. Assignment
evaluates the [new array](array-assign-test.sh) before writing any
element. A sequence update makes a fresh value. A byte slice compared
with a model array must have matching length and contents.
[Example inputs and proposed outputs](array-example-test.sh) have
separate storage even when they use the same named table.

The [contract declaration tests](contract-attribute-test.sh) check the
syntax and placement of model identifiers. The source lock includes
the declaration. The bootstrap does not certify a model fingerprint
or discharge any obligation from the presence of an attribute.
Checked examples cover selected signatures. A successful compile or
test run alone does not establish the full package proof.

## Compile a single file

```sh
cat > target/toolchain/demo.mkt <<'MKT'
fn square(x: u64) -> u64 { return x * x; }
fn main() uses io {
    print_uint(square(12));
    println();
}
MKT
target/toolchain/makoto-seed < target/toolchain/demo.mkt > target/toolchain/demo.c &&
    cc -std=c11 -O2 target/toolchain/demo.c -o target/toolchain/demo &&
    target/toolchain/demo
```

The program prints 144. Discard any partial C output on a nonzero compiler
exit. A failed runtime check exits with 101.

* `input.sh DIR module ...` frames a trusted root and explicitly listed
  modules and companions with `#file`, `#spec` and `#proof` markers.
  [Module dependencies](src/modules.mkt) can point in either direction in
  the file list. The compiler rejects cycles across the implementation,
  specification and proof sections. The graph holds up to 8,192 modules
  and 65,535 cross-module references. Private functions with the same
  name can coexist in different modules. Qualified calls and explicit
  imports of public functions and constants are supported.
  The [module tests](module-graph-test.sh) also cover nested `break`
  statements and evaluation of scalar discards such as `let _ = f();`.
  A [qualified table](qualified-table-test.sh) may hold bytes, unsigned
  words or platform-sized indices. Record constants can name earlier
  records and list fields in a different order. The
  [field checks](field-totals-test.sh) reject missing or repeated fields
  and check each intermediate unsigned sum or difference against its
  declared width. [Companion imports](companion-import-test.sh) resolve
  names in the calling module. A [qualified record type](qualified-header-test.sh)
  and an imported name agree only if they name the same declaration.
* [Local examples](local-example-test.sh) may follow a private function
  in the same module. [Optional enum proposals](optional-enum-test.sh)
  exercise payloads and fieldless variants. [Scalar option lemmas](option-lemma-test.sh)
  require both arms. A [vector result](owned-arms-test.sh) can transfer
  a fresh allocation through a match or propagate a fieldless enum
  error with `?`. An early return disposes the preceding local owners.
  The [byte sequence checks](byte-join-test.sh) compare concatenated
  entry snapshots, byte views, fixed array model results and empty arrays.
  They evaluate each argument once in source order, check the total length
  before copying, and bound each chain to 128 parts including its base.
  A [slice check](operand-test.sh) can compare a mutable word slice
  against all of its entry values. A ghost copy of a local byte array
  retains the earlier contents after assignment.
  [Fixed parameter copies](loan-copy-test.sh) infer the element type
  and extent of a borrowed array. The copy owns its storage. A dynamic
  slice cannot supply an inferred fixed length.
  [Entry projections](prior-member-test.sh) use the saved fields of a
  parameter for `old(x.field)`. A nested match may inspect the tag of
  a [linear result](linear-example-test.sh) without acquiring its value.
* Examples can supply [optional scalars](optional-argument-test.sh),
  [empty vectors](empty-proposal-test.sh) and [array model results](model-copy-test.sh).
  A model call in an array proposal accepts closed literal arguments.
  Every proposal gets a fresh copy before its updates run. An
  [indexed model result](model-index-test.sh) is checked against the
  returned array's extent. [Optional record models](optional-model-test.sh)
  can return copyable records.
* The seed supports Boolean values, `u8`, `u16`, `u32`, `u64`, `u128`, `usize`,
  [`i8` and `i16`](narrow-test.sh), `i32`, `i64`, [`i128`](signed-wide-test.sh),
  checked arithmetic and casts, bitwise operations, private numeric
  constants, byte arrays, fixed `[u16; N]`, `[u32; N]` and `[u64; N]` parameters and returns,
  [private array aliases](alias-test.sh) and [named lengths](named-length-test.sh).
  A length may use one unambiguous literal `usize` constant in the same
  module. The compiler also supports typed conditional initializers,
  direct calls, loops, assertions, scalar and fixed byte-array options,
  fieldless enums, exhaustive matches, records and shared field borrows.
  The [Result tests](result-test.sh) cover `Ok` and `Err` construction,
  matching both arms in postconditions and propagating an error through
  `let value = call(...)?;`. Success values can be scalar, unit or a
  Copy record. Errors may be scalar, fieldless enums or Copy records.
  A change
  of error type fails. The [record Result tests](record-result-test.sh)
  exercise `is_ok`, `is_err`, contracts over mutated slices and all 40
  examples in `uuid`. The [observer tests](measure-test.sh) check
  `unwrap_spec` and `err_spec` on guarded variants and mixed-width loop
  measures. On a loop back edge or recursive model call the new integer
  must be strictly below its nonnegative predecessor. A final negative
  value is legal. A reached observation of the wrong variant traps. The
  [subslice tests](extent-test.sh) permit a final `a.len()` endpoint
  on the same borrowed array while rejecting a second use in the call.
  The [open range tests](open-range-test.sh) cover borrows that omit a
  bound. A missing start is zero, a missing end is the length of the
  same storage, and the usual bounds check still applies.
  The [numeric tests](number-test.sh) cover octal literals, separators,
  malformed digits and overflow. Expressions can infer `u128` for unsuffixed
  literals above `u64::MAX`. Array lengths still require `usize` values.
  Binary64 support covers typed `f64` locals with decimal literals, direct
  returns and `f64_to_bits`. A typed local can also be divided by a literal
  whose rounded magnitude is finite and at least one, or passed to `f64_abs`.
  The compiler carries the bits and translates the arithmetic of
  [std/binary64.mkt](../std/binary64.mkt) with the [two operations](runtime/finite.mkt)
  before user code. It refuses other operators, variable divisors and `f64`
  parameters. The [finite tests](finite-test.sh) reproduce the embedded
  source and check rounding, signed zero, subnormal results and refusals.
  The [wide tests](wide-test.sh) cover high-bit comparisons,
  checked and wrapping operators and narrowing. [Specification integers](model-integer-test.sh)
  grow beyond 128 bits using the [Makoto magnitude library](runtime/magnitude.mkt).
  The compiler translates this module before user code, with separate
  symbols. Larger values use immutable arrays of 32-bit words. A predicate
  releases its temporary arrays after the final Boolean is computed.
  Allocation failure traps. The [magnitude tests](magnitude-test.sh)
  reproduce the embedded module using [its source printer](runtime/source.mkt)
  and check decimal and hexadecimal constants, carries, signed Euclidean
  division and conversion back to machine integers. Checked narrowing
  verifies both bounds before conversion. The [scalar match tests](match-test.sh)
  check literal values across radices, signed minima and exhaustive
  Boolean, byte and 16-bit cases. Wider integers need a final wildcard.
  The [ownership tests](owner-test.sh) cover final transfers of an owned
  field. The [model tests](model-chain-test.sh) check private predicates,
  imported calls, cycles, nested lemma assertions and byte transitions.
  Selected word operations also
  support explicit wrapping. The [string tests](literal-test.sh) exercise
  hexadecimal and NUL escapes, raw UTF-8, 65,535 decoded bytes and every
  byte value. The emitter uses three-digit octal escapes for bytes that
  could otherwise change meaning when adjacent digits reach the C compiler.
  The [search tests](search-test.sh) cover dependent bounded quantifiers,
  sequence predicates, option results and scoped payload bindings.
  The [mask tests](mask-test.sh) exercise binary literals and runtime checks
  for proof blocks, lemma calls and assertions.
  The [codec](codec-test.sh) and [division](divrem-test.sh) tests exercise
  fixed byte-array returns, model sequences of up to 32 integers, checked
  sign and magnitude arithmetic for specification integers, Euclidean division in
  specifications and signed truncation in executable code. Running
  generated C requires compiler support for `__int128`. Direct recursive
  calls with a declared unsigned parameter as the [measure](decreases-test.sh)
  check strict descent at runtime. A [recursive budget](budget-test.sh)
  may also subtract an unsigned counter from a scalar or an unsigned field
  of a by-value parameter. Underflow or failure to decrease traps.
  Recursive models check a depth limit of 1,024.
  Compile generated C with `-DMAKOTO_TEST` to run its `#[test]` functions
  in declaration order when present. Test functions must take no arguments
  and return no value. They cannot have preconditions.
  The seed infers selected local types from literals, calls and conditional
  arms. Other initializers require explicit types. Arguments are evaluated in order. Checks cover
  bounds, division, overflow, shift counts, loop invariants and measures.
  The [fill tests](fill-test.sh) cover mutable `u32` subranges, chained
  comparisons, entry snapshots and bounded universal predicates.
* Buffer support includes byte slices, fixed arrays, selected mutable
  loans, exclusive scalar parameters, word slices and `Vec<u8>` with
  fallible reservation, capacity queries and owned returns. The
  [signed vector tests](signed-vector-test.sh) cover `Vec<i64>` fields,
  indexing, removal and exclusive loans. They check that the compiler
  keeps signed values separate from `Vec<u64>` and `Vec<usize>` even
  when the target stores them in the same number of bytes.
  [Optional vectors](slot-option-test.sh) can return a freshly allocated
  buffer or signal allocation failure. A local match transfers that
  buffer once. The [connection pool test](maintainer/README.md#reqwest-pool)
  uses all three element types in the original Reqwest record.
  The [collections client](collections-client-test.sh) builds and runs
  the standard library's owned string table in both modes.
  The [Tokio module tests](maintainer/README.md#tokio-module-tests)
  cover selected channels, semaphores and task management. Effects
  include `io`, `alloc`, `env`, `fs`, `time`, `net`, `thread` and `rand`. The [services
  tests](services-test.sh) exercise the system entropy source, monotonic
  and wall clocks, deadline sleeps, anonymous temporary files and unlink.
  The host provides argument access
  and handles for files and directories. Mode 0 opens for reading, mode 1
  exclusively creates files with permissions limited to 0600, and mode 2
  opens a directory. The [host tests](directory-test.sh) exercise directory
  entries, file metadata, hard links and positioned reads. The runtime checks
  offsets, handles and operation direction. A locked all-0.1 closure
  with I/O permission starts with `#io01` to preserve legacy I/O rules.
  The [compatibility tests](io-compat-test.sh) check fresh scratch byte
  slices, nested conditional Option values and rejection of missing
  effects in 0.2 and unframed input. `os_wipe` uses volatile stores
  over the supplied mutable byte range. Paths must fit in 4,095 bytes.
* The [socket bindings](maintainer/README.md#local-transport-tests) cover
  TCP listeners, accepted streams and verified TLS 1.3 connections.
  The compiler emits OpenSSL bindings only when the program references
  TLS primitives. Such a program needs OpenSSL headers at build time
  and links with `-lssl -lcrypto`. The bootstrap tools themselves do
  not require OpenSSL.
* Inputs are bounded at 16 MiB. Delimiter, expression and block depth are
  bounded at 128. Calls have at most 256 arguments. Sufficient stack and
  successful host I/O remain environmental assumptions.

Three complete local library packages and their conformance programs now build
from their original manifests. The [language tag tests](language-tags-test.sh)
exercise record fields, private constructors and the parent dependency.
The [IP address tests](ipaddr-test.sh) exercise fixed byte loans, entry
snapshots and proof companions. The [HTTP/1 tests](http1-test.sh) exercise
ten modules, option propagation, mutable index slices, range loops,
`continue` and guarded proof assertions. All run in both modes.
The optional `sh toolchain/maintainer/conformance.sh target/toolchain`
command in a repository checkout also compares the three libraries with
independent references written in Makoto. With the pinned external exports, run
`sh toolchain/maintainer/linked.sh CATALOG` to check the source locks
and run the original `adler2`, `memchr`, `unicode_ident`, `hex`, `base64`,
`num_bigint`, `byteorder`, `subtle`, `http` and `httparse` tests in both
modes. The same script checks `zeroize` on mutable subranges and `ctr`
on counter vectors. The [enum tests](enum-test.sh) and [additional
library checks](extended-test.sh) use the original pinned source closures.
The [record tests](records-test.sh) also compile `arrayvec`, `aead`,
`crc32fast` and `bytes` and exercise rejected contracts and invalid borrows.
The [CTR proof check](ctr-test.sh) independently regenerates and establishes
26 safety statements and rejects a changed shift even with matching pins.
The [AEAD check](aead-test.sh) derives and establishes 54 statements for
record lengths, options, buffer operations and examples. The [UTF-8 test](utf8-test.sh)
runs `simdutf8` on every one- and two-byte input. The [16-bit array tests](halfword-test.sh)
run five AES and two module lattice tests and their original drivers,
including all 16 packing widths, in both modes. They also cover checked
shift assignments with `u32` counts and indexed match assignment.
The [word array test](word-array-test.sh)
runs `chacha20` and checks fixed-width borrows and copies. The
[record array tests](aggregate-test.sh) run `sha1` and `sm3` and check
snapshots, assignment, field loans and non-Copy restrictions. The
[64-bit array tests](fixed64-test.sh) exercise `keccak`, `poly1305`,
`sm4` and `polyval`, including repeated array literals in examples and
comparison of the two modes on 704 batch cases.
The [nested record tests](nested-test.sh) exercise qualified record names,
field projections, mutable borrows and streaming updates in `blake2`,
`ghash` and `chacha20poly1305`. The conformance runners for
`chacha20poly1305` and `argon2` also run in both modes.
The [nested array tests](deep-test.sh) exercise the original `blst` and
`iroha_pasta` dependencies, optional fixed arrays and by-value branch
results. The [transition tests](transition-test.sh) bind each proposed
output separately. They check preconditions and save the input state
before evaluating postconditions over all the proposed outputs together.
Mutable slices retain their original length. A vector literal uses its
element count as capacity. This includes scalar and Result examples
using the earlier equality syntax. The [vector suite](maintainer/vectors.sh)
runs additional Makoto conformance checks against pinned dependencies.
Run `sh toolchain/maintainer/vectors.sh "$CATALOG"` from the repository.
The [projection tests](projections-test.sh) cover `blake3`, `sha3`,
`ed25519`, `bech32` and `percent_encoding`. The `itoa` tests compare all
364 formatter rows across both modes, including signed and unsigned extrema.
The [lock inventory](maintainer/README.md) checks all 113 library roots.
It keeps the seven compatibility experiments in their own directories.
The [array model tests](model-array-test.sh) compile the unmodified
`sha2` package, including array-valued specification functions and
snapshots of old array contents. Checked builds run the example contracts
and exercise wraparound, length and postcondition controls.
The [field array tests](field-array-test.sh) exercise index, Boolean
and signed arrays in records, loans into disjoint fields and imported
models and constants. [Ciborium](ciborium-test.sh) checks every proposed
result in its 41 examples. The [slot tests](slot-test.sh) exercise
`Vec<usize>`, mutable scalar `u128` loans, type errors and range traps.
The [removal checks](removal-test.sh) exercise `vec_remove` for byte
and index vectors, `slice_swap` on mutable slices and checked Result
projections. They include eleven runtime traps and 26 source refusals.
The linked [HTTP/2 checks](h2-test.sh) cover 95 examples and executable
frame and HPACK cases. The [body scanner checks](body-close-test.sh)
compare balanced body spans with token-by-token scans of the compiler.
The [additional conformance runners](maintainer/README.md)
exercise the original packages and a separate PBKDF2 compatibility fixture.
Full production source releases for the libraries remain open.

The [transition tests](transitions-test.sh) check scalar reference
updates and scope across example contracts. The [pattern tests](pattern-test.sh)
cover optional model inputs, enum results, dependent bounded existence
and byte prefixes. [Operand tests](operand-test.sh) exercise immutable
ghost snapshots of mutable bytes, scoped match captures, byte field
subranges and qualified model constructors. Checked and wrapping casts
through `i8` and `i16` are supported as intermediate conversions. These
widths are not general-purpose storage types in this compiler.

Use [the linked runner](maintainer/linked.sh) with the pinned exports
to exercise [Norito](norito-test.sh) and [JSON](serde-json-test.sh).
The Norito test checks the original source lock, 31 test calls in each
mode and the presence of all 172 checked example predicates across
Norito, SHA-2 and SIMD UTF-8. These counts describe executable checks.
The [pair tests](pair-test.sh) cover two-element tuples of scalar or
copyable nominal values, projections, optional results, and closed
examples. Run `BIN=target/toolchain sh toolchain/maintainer/uint.sh` from
the checkout to compile the locked `std/uint` package in both modes.
It runs 73 checked examples and changes a proposed sum to test refusal.
The [record unpacking tests](record-unpack-test.sh) bind every scalar
field of a plain record from one direct call or one Copy local, for
example `let Out { n, ok } = step(x);`. Renamed fields, `..`, nested
patterns, exclusive arguments and fields that own storage remain outside
this form.
The [record index checks](record-index-test.sh) exercise aliases and
name resolution across modules with identically named records. To exercise
the [large declaration index](#large-declaration-index), the test puts an
import, an alias and a referenced constant after 8,192, 16,384 and 20,480
other constants. Each case checks successful lookup and four refusals.

The [big integer tests](bigint-test.sh) check `BigInt` and `BigUint`
literals, signed division, bitwise operations, arithmetic right shift
and checked conversions. The [runtime](runtime/magnitude.mkt) performs
limb arithmetic in Makoto. Generated C allocates buffers and retains
large immutable values until the enclosing predicate ends or the
process exits. This can use considerable memory in long computations.
For the locked `std/bigint` package run
`BIN=target/toolchain sh toolchain/maintainer/bigint.sh` in the checkout.
This includes decimal parsing and formatting, all 15 original examples
and a changed digit that must fail. General big integer constants and
patterns remain outside this subset.

The [Iroha tests](maintainer/iroha-records-test.sh) use the original
exported sources, including imported constants, array fields, borrowed
byte literals, and owner returns. From the checkout run the following
commands with a pinned catalog.

```sh
out=target/toolchain
sh toolchain/maintainer/iroha-records-test.sh "$out/makoto-package" "$out/makoto-checked" "$CATALOG"
```

The [base32 tests](base32-test.sh) exercise the original data encoding
package, including all single-byte round trips. [Payload tests](payload-test.sh)
cover scalar arguments of Copy enum variants. [Tuple variant tests](tuple-enum-test.sh)
check qualified constructors and matches with multiple scalar fields.
The packed layout reserves eight bits for the tag and at most 120 bits
for the payload. [Forward declarations](forward-test.sh)
support record fields whose type is defined later in the module.
[Snapshot tests](snapshot-test.sh) exercise file identity and checked
file access. [Loop controls](loop-clauses-test.sh) check conditional
invariants and measures through `continue` and `break`.

The tests run the unchanged Kagemusha CRC-64 and refusal modules, the
CRC-32 module from `flate2`, Unicode tables from `serde_urlencoded`, HTTP
date formatter from `actix_web` and byte helpers from `reqwest`,
including their companions. The
[Unicode driver](tests/extra.mkt) checks examples, ranges, ASCII results
and lowercase behavior over all 1,114,112 code points. These are execution
checks on individual modules. The seed reads companion signatures and
effects. It emits entry checks for supported Boolean `requires` expressions
over parameters and constants, including `.len()` and supported calls to
pure specification functions. Inline postconditions also run on each exit.
The `makoto-checked` compiler additionally enforces supported companion
postconditions and rejects unsupported ones. Checked byte sequence equality
and concatenation can require snapshots of mutable inputs at entry. A
failed snapshot allocation traps. Runtime checks use machine arithmetic.
The separate source verifier covers only the subset described above.

### Large declaration index

The S1 observer and the package command use a 60,000-cell catalog shared
by all declarations. The compiler indexes functions and module boundaries
first, then adds pairs of offsets for records, imports, aliases and
constants. It looks for an import in the importing module first. If the
pairs do not fit, the compiler keeps the function and module index and
scans the source for the remaining lookups.
Run the [lookup checks](record-index-test.sh) after a snapshot bootstrap.

```sh
sh toolchain/record-index-test.sh target/toolchain/makoto-seed target/toolchain/makoto-checked
```

The [earlier measurements](../docs/native-proof-tasks.md#compiler-lookup-for-large-observers-on-2026-12-31)
used 32,768 cells. To reproduce that experiment, extract both the
16,384-cell compiler and its experimental patch from revision `0848921c7`.

```sh
set -eu
work=$(mktemp -d)
git archive 0848921c7 toolchain/src toolchain/maintainer/declaration-index/compiler.patch |
    tar -x -C "$work" --strip-components=1
patch -s -f -F 0 -p1 -d "$work/src" < "$work/maintainer/declaration-index/compiler.patch"
sh toolchain/input.sh "$work/src" compiler statements expr storage scan modules symbols tokens number emit lex > "$work/index.input"
sed 's/::compile;/::compile_checked;/;s/return compile(/return compile_checked(/' \
    "$work/index.input" > "$work/index-checked.input"
for variant in index index-checked; do
    target/toolchain/makoto-seed < "$work/$variant.input" > "$work/$variant.c"
    cc -std=c11 -O1 -Werror=return-type "$work/$variant.c" -o "$work/$variant"
done
sh toolchain/record-index-test.sh "$work/index" "$work/index-checked"
```

## Audit an existing release

The [HTTP/1 checks](http1-head-test.sh) use
`makoto-qualified-statements/6` with an explicit module boundary.
The pin authenticates the entire HTTP/1 source input. Obligations are
regenerated and checked only through the named module. Run
`makoto-derive inventory-through INPUT h1_bytes` for the first 46, or
use `h1_head` for the first 216, including those 46. The other 2,653
package statements remain outside the latter check. The bootstrap runs
both scopes, including edited-source and import controls.

Under `makoto-qualified-statements/7`, the [request check](http1-request-test.sh)
uses `inventory-linked INPUT h1_request` through the request module.
The [response check](http1-response-test.sh) uses
`inventory-imports INPUT h1_response` for the response and its imports.
They authenticate 372 and 363 statements with 216 in common, covering
519 distinct statements. Revision 8 adds the [chunked](http1-chunked-test.sh)
and [target](http1-target-test.sh) scopes. Use `inventory-ranges INPUT`
with `h1_chunked` or `h1_target` for 359 or 308 statements, each
including 46 shared byte obligations. Together these checks cover 1,094
distinct statements. Revision 9 adds [fields](http1-fields-test.sh) and
[framing](http1-framing-test.sh). Use `inventory-models INPUT` with
`h1_fields` or `h1_framing` for 483 or 663 statements. Across all
scopes this covers 1,711 distinct statements. Revision 10 checks those
same statements in [package order](http1-ordered-test.sh). Use
`inventory-ordered INPUT h1_target` to reproduce the first eight modules
as one stream. Revision 11 adds [the writer](http1-writer-test.sh).
Its import closure has 1,324 statements, including 661 new ones. The
first nine modules contain 2,372 distinct statements. Revision 12
covers all 2,869 via [the package test](http1-package-test.sh), including
497 CORS statements. Use `inventory-library INPUT h1_cors` to reproduce
the complete ordered stream.

The [SM4 safety check](sm4-proof-test.sh) uses
`makoto-qualified-statements/4` for 88 statements involving word arrays,
bounds, shifts and termination. The [POLYVAL safety check](polyval-proof-test.sh)
uses `makoto-qualified-statements/5` for 52 statements including field
updates and range preservation. Use `inventory-words` and
`inventory-mutable` respectively to inspect the generated statements.
Each test checks both pinned digests and rejects edits with independently
recomputed digests. These checks cover the declared safety contracts.
They make no claims about cryptographic security.

The [serialization proof check](ed25519-proof-test.sh) uses the
`makoto-qualified-statements/3` pin with the matching 0.1 package lock.
It verifies the 81 source statements for `ed25519` byte serialization.
The [buffer checker](tools/buffers.mkt) handles guarded updates and
elementwise equalities under the original slice bound. This scope
excludes signature verification and cryptographic properties.

The [IP address proof check](ipaddr-proof-test.sh) regenerates 673
statements from the library, its contracts and its proof companion.
The `makoto-qualified-statements/2` pin enables [aggregate reasoning](tools/algebra.mkt)
and [integer elimination](tools/integers.mkt). It uses the source statement
to build inequalities and combines them with nonnegative weights. Overflow
or an exhausted bound cannot establish the claim. The checker still needs
a trusted inventory pin and the checked source declarations. Earlier
`/1` pins do not opt into the additional proof rules.

The [language tag proof check](language-proof-test.sh) regenerates all 399
statements from the unchanged library and establishes them in Makoto.
It checks 364 body goals, seven declaration goals and 28 goals for 14
companion examples. Six changed inputs fail under the original pin and
again with their own independently exported statement digests.

The qualified checker [expands flat records](tools/optional.mkt) in
declaration order, compares every field and checks predicate congruence
on outer arguments. It checks guarded integer subtraction consequences
over mathematical integers. The [quantifier checker](tools/quantified.mkt)
unfolds at most two levels of specification calls. It enumerates closed
integer intervals with endpoints between 0 and 64. For symbolic goals
it checks an arbitrary fresh index, splitting below, at and above a
boundary when necessary. Its negative case requires a checked
counterexample or an independent proof of the whole enclosing formula.
Unsupported shapes and exhausted limits can leave obligations open.

Run the checks in the kit with

    out=target/toolchain
    sh toolchain/ipaddr-proof-test.sh "$out/makoto-derive" "$out/makoto-package" libraries/ipaddr
    sh toolchain/language-proof-test.sh "$out/makoto-derive" "$out/makoto-package" libraries/language_tags
    sh toolchain/quantified-test.sh "$out/makoto-seed"

These additional rules apply only to source-generated statements in
qualified and inventory modes. Production witness replay, the approved
kernel and release requirements are unchanged.

The qualification is reproducible over a pinned, already type-checked
source closure. The renderer supports one module defining simple
specification functions. Each checked call has up to four used integer
or list parameters and an integer or proposition result. It accepts
literal arguments, variables and supported sequence operations.
Symbolic checking handles at most one local universal in a conclusion.
It can discard an entire quantified hypothesis, which only strengthens
the proof obligation. The tests include missing and wrong-typed calls,
distinct and equal lists, non-unit steps, excluded endpoints, descending
intervals and negative conclusions.

The optional example archive contains an unreviewed S0 release, its
package, direct graph export and optional statement inventory.
Extract it beside the kit and follow
its README. It needs no Rust tools for replay. The supplied pins are for
demonstration. For an independent check, obtain both pins separately.

```sh
out=target/toolchain
"$out/makoto-integrity" "$ofuda" "$ofuda_id_hex" "$artifact" "$evidence_dir" "$package"
"$out/makoto-examples" "$ofuda" "$ofuda_id_hex" "$artifact" "$evidence_dir" "$package"
"$out/makoto-derive" "$ofuda" "$ofuda_id_hex" "$artifact" "$evidence_dir" "$package"
"$out/makoto-audit" "$ofuda" "$ofuda_id_hex" "$artifact" "$evidence_dir" \
    "$direct_graph_jsonl" "$graph_sha256_hex" "$package"
```

The [example checker](tools/regenerate.mkt) reads the pinned companion
sources, regenerates the example statements and matches their IDs, order
and goal digests in the Ofuda. It proves those contract instances without
the observer, graph export or witness search. It does not prove that the
implementation satisfies those contracts on arbitrary inputs.

The [declaration and body checker](tools/derive.mkt) works from the same
pinned sources. It establishes declaration conditions and supported
function bodies, including checked arithmetic, indexed reads, calls,
branch joins and loops. It reports the two counts separately. A
successful exit in the default mode covers the supported subset only.
Unsupported bodies can be omitted. Count those as open when assessing
source coverage. Use the following for a complete inventory check.

```sh
"$out/makoto-derive" strict "$ofuda" "$ofuda_id_hex" "$artifact" "$evidence_dir" "$package"
```

Strict mode includes the companion examples, checks the entire ordered
list of obligation IDs and digests against the authenticated release, and
requires an independent proof of every statement. It needs no observer,
exported graphs or proof search over the supplied evidence. It supports
the compiler and driver packages with flat modules and an empty package
definition set. The proof concerns those source statements. The generated
machine code and the semantics of each production witness selector remain
separate qualification tasks.

The statement generator checks private example targets in the defining
module. A missing or ambiguous target fails inventory generation. The
[large input tests](derive-test.sh) enforce 16 MiB for statement scratch
space, 32 MiB for a function, 64 MiB for complete statement groups in
one module and 128 MiB for the archive. If a function exhausts its
buffer, a successful sibling cannot cause a partial archive to be
published. The unpinned inventory still requires a separate completeness
check against the release.

To verify a complete flat source package and every supplied native
witness, run

```sh
"$out/makoto-derive" replay-complete-v1 "$ofuda" "$ofuda_id_hex" "$artifact" "$evidence_dir" "$package"
```

Supply the 64 lowercase hexadecimal digits of the expected Ofuda ID
from a trusted release record. The verifier authenticates the source
inventory, checks each file again while assembling the compiler input
and regenerates the ordered statements from those bytes. It requires
a fresh proof of each statement and replays the stored evidence
separately. An unsupported body, an unhandled translation or an
unreplayed envelope makes the command fail. This mode checks the
artifact digest in the receipt. Rebuilding the executable is a separate
operation.

The additional [receipt rules](tools/receipts.mkt) cover selected
tree introductions, mixed components, fixed slice lengths, relational
and contextual reads, prepared arithmetic classes and computed list
reads. A read following an update uses the write only when its
index and bounds permit the hit. For a pruned graph, the supplied
ordinals select unresolved branches in depth-first order. Each cut
retains the rows reached so far and requires the kernel to refute
that prefix. The checker rejects unused ordinals. The earlier
`replay` modes report how many envelopes they only decoded.

The [complete replay test](complete-replay-test.sh) checks a 14-goal
release. It also supplies a valid alternative final receipt using a
sparse witness. Version 1 must refuse that unsupported rule without
publishing a partial result. Version 2 derives sparse matrices with a
14-premise limit and a separate work budget. Version 3 adds grounded
and direct case splits, bounded comparisons, sliced sums, two-part
control measures and nested splits on disjunctive premises. It
regenerates each arm from the original statement in traversal order.
Versions 4 through 6 extend the supported byte observations, implication
trees, closed scalar expressions, sliced sums and disjunctions. Version 7
reconstructs all arithmetic class branches for each Boolean case before
checking its weights. Version 8 evaluates lengths and indexed reads
of repeated unsigned literals in closed formulas. It checks bounds
before using the repeated value. All complete modes require zero envelopes left at
decoding. Use the matching version to reproduce an older check.

Version 23 adds quotient observations. Version 24 checks two-part
decreasing measures with a sparse first comparison and a grounded
second one. Version 25 adds congruence for unsigned bitwise AND and OR
in class splits. Version 26 can select a smaller set of hypotheses for
bounded reads and implications. It chooses premises from the statement
before reading any matrix weights. Version 27 checks contextual sums
and low bit masks. Version 28 adds two sparse premise selections for
top-level thin receipts. Version 29 checks computed lengths of lists
after an update. Version 30 can prove a disjunction by proving one
entire conjunctive arm with the retained premises. It selects the arm
from the claim before checking the singleton witness. Version 31 checks
prepared sequence claims and bounded integer differences. Version 32
checks a guarded product with four branches. Version 33 adds lifted
products inside a control component. Version 34 checks a scaled arithmetic
case split paired with a separately justified bounds leaf. Version 35
checks bounds after introducing scalar premises, limits closed evaluation
of quantified reads and rejects trailing steps in a simplified proof
tree. Each version rebuilds its matrices before checking the original
ordered weights.
An unsupported goal or an unchecked receipt still prevents complete
replay. See the
[receipt measurements](../docs/native-proof-tasks.md#focused-receipts-and-payload-proofs-on-2026-12-29).

```sh
"$out/makoto-derive" replay-complete-v36 "$ofuda" "$ofuda_id_hex" "$artifact" "$evidence_dir" "$package"
sh toolchain/sparse-replay-test.sh "$out/makoto-derive" "$out/makoto-seed"
sh toolchain/control-components-test.sh "$out/makoto-seed"
sh toolchain/nested-premises-test.sh "$out/makoto-seed"
```

### Generate fresh native witnesses

Treat the producer as experimental. The Makoto checker replays the
archived helper receipts, but some fresh receipts accepted by that
checker fail production replay. See the [selector comparison](../docs/native-proof-tasks.md#checking-fresh-helper-evidence-on-2026-12-30)
before using these commands to evaluate a release.

The [Makoto witness producer](tools/reissue.mkt) takes a base identity
and the ordered statement bytes. It derives each goal digest and graph
itself. For this example the base is the one recorded in the frozen
fixture's Ofuda.

```sh
work=$(mktemp -d)
fixture=toolchain/maintainer/complete-replay
base=sha256:1504b469996ef17da8b1b4611641ceb529a0da62621d4861e31f39dde8cfd6ee
"$out/makoto-package" source "$fixture/package" > "$work/input"
"$out/makoto-derive" inventory-full "$work/input" > "$work/claims"
"$out/makoto-reissue" coverage "$base" "$work/claims"
"$out/makoto-reissue" produce "$base" "$work/claims" > "$work/witnesses"
"$out/makoto-reissue" verify "$base" "$work/claims" "$work/witnesses"
pin=d61e85f6fc11764942bc83440f9dcbd68194d022900e07de67b14b6e5f91c565
gzip -dc "$fixture/artifact.gz" > "$work/artifact"
"$out/makoto-reissue" repack "$fixture/release.ofuda" "$pin" "$work/claims" \
    "$work/witnesses" "$work/artifact" "$work/evidence" > "$work/new.ofuda"
fresh=4d5549fc3196ef30629c2ab43f81b41d2564471477ba2953ab3a525631f796f1
"$out/makoto-derive" replay-complete-v3 "$work/new.ofuda" "$fresh" \
    "$work/artifact" "$work/evidence" "$fixture/package"
sh toolchain/complete-replay-test.sh "$out/makoto-derive" "$out/makoto-package" "$out/makoto-reissue"
```

The producer checks the serialized candidates before writing any
output. Verification reads one JSON object per line in statement order
and never searches for replacement weights. It prints the verified
count on success. The `coverage` command reports every missing ID
on standard error and exits unsuccessfully if any proof remains open.
The search can try focused, sparse, sliced, prepared, component, case,
tree and pruned witnesses. Each proposal must pass the same receipt
checker as complete replay. A successful search still needs independent
verification against the release's recorded toolchain.

The statement archive can contain up to 128 MiB with empty package
definitions. The evidence stream, artifact and Ofuda each have a
16 MiB limit. The `repack` command checks the input Ofuda pin, binary
digest, ordered goals, identifiers and evidence. It replaces only the
evidence digests, creates a new evidence directory and reads the
written objects back before emitting the new Ofuda. Choose a fresh
directory for each attempt. A failed write can leave an incomplete
directory. The command takes the remaining release metadata from the
authenticated original. Use complete replay with a trusted new pin to
check the source package.

### Issue proofs from a pinned source package

These commands take a source package and an independently authenticated
[source pin](maintainer/complete-replay/source.binary). They need no
previous Ofuda, artifact or evidence. The pin commits to the source log,
compiler input, ordered statements, rendering profile and count. The
issuer derives a separate base from that pin. A source change invalidates
the evidence even when the statements stay the same.

```sh
work=$(mktemp -d)
fixture=toolchain/maintainer/complete-replay
pkg=$fixture/package
pin=$fixture/source.binary
"$out/makoto-package" source "$pkg" > "$work/input"
"$out/makoto-derive" inventory-full "$work/input" > "$work/claims"
"$out/makoto-reissue" issue-v1 "$pin" "$work/claims" > "$work/evidence"
"$out/makoto-derive" source-evidence-v1 "$pkg" "$pin" "$work/evidence" --build > "$work/emitted.c"
"$out/makoto-package" build "$pkg" > "$work/plain.c"
cmp "$work/emitted.c" "$work/plain.c"
sh toolchain/source-evidence-test.sh "$out/makoto-derive" "$out/makoto-package" "$out/makoto-reissue"
```

The verifier resolves the source itself, regenerates the statements
and independently proves each one. It also checks every serialized
receipt in order. A missing or invalid receipt fails verification even
if the verifier found its own proof. Omit `--build` to verify only,
or use `--build-checked` for the checked translation. Both builds
use the same compiler input that passed verification. The 128 MiB
statement limit, 16 MiB evidence limit and empty definitions restriction
apply here too. The evidence covers the source obligations. Distribution
of the trusted pin and qualification of the native toolchain remain
separate steps.

### Check closed payloads

Use the payload profile for a binary package with supported enum
projections, word ranges and optional values. Its pin binds the
source log, compiler input, declaration and statement archive, and
obligation count. The issuer checks every serialized method selection
before returning evidence. An independent replay regenerates the
declarations and goals from the supplied package. The ordinary binary
profile remains separate.

```sh
"$out/makoto-derive" source-payload-candidate-v1 "$pkg" > candidate
# Supply an independently checked payload pin for issuance and replay.
"$out/makoto-derive" issue-payload-v1 "$pkg" "$pin" > proofs
"$out/makoto-derive" source-payload-v1 "$pkg" "$pin" proofs
sh toolchain/source-payload-test.sh "$out/makoto-derive" std "$out/makoto-package"
sh toolchain/source-option-record-test.sh "$out/makoto-derive" "$out/makoto-package" std
sh toolchain/source-counted-ranges-test.sh "$out/makoto-derive" "$out/makoto-package"
sh toolchain/source-word-results-test.sh "$out/makoto-derive" "$out/makoto-package"
```

The [payload tests](source-payload-test.sh) include altered programs
whose witnesses have been rebound to the correct new statement hashes.
Matching the hashes alone cannot establish these claims.
The checked imports cover `std::symbolic_bytes`, `std::leb128` and
`std::crc64_xz`. The word-array cases compare the regenerated declarations
and examples with independent reference statements.

Pass `--payload` to both release commands when using a payload pin.
The verifier replays every method on the regenerated statements before
compiling. Add `--checked` after `--payload` on both commands for the
checked executable.

Before relying on an experimental v2 payload, run the checked frontend
on the locked input as described above. Earlier v2 verifiers could
accept witnesses for [ill-typed programs](../docs/native-proof-tasks.md#standard-imports-and-type-validation-on-2026-12-30)
after erasing the original argument types and loans.

The second payload profile supports additional byte and word operations,
vector contracts and qualified trait methods. It uses separate pins and
evidence. For a qualified method the verifier checks the type, trait
owner, member and obligation suffix, then compares the complete receipt
line against the binding regenerated from source. For an enum comparison,
the scalar proof must hold with the enum variables ranging over all
integers. The constructor codes preserve equality. The comparison itself
comes from the checked binary predicate.

```sh
"$out/makoto-derive" source-payload-candidate-v2 "$pkg" > candidate
# Use the independently checked v2 pin for the same source package.
"$out/makoto-derive" issue-payload-v2 "$pkg" "$pin" > proofs
"$out/makoto-derive" source-payload-v2 "$pkg" "$pin" proofs
sh toolchain/source-ordering-test.sh "$out/makoto-derive" "$out/makoto-package" std
sh toolchain/source-record-progress-test.sh "$out/makoto-derive" "$out/makoto-package" std
```

Pass `--payload-v2` to both release commands for these pins. The
checked build accepts `--checked` after `--payload-v2`.

### Build and verify a local executable

[The release wrapper](source-release.sh) packages a native executable
and its serialized source proofs. The caller supplies the source and
pin separately. Keep those inputs and the output parent directory
under your control and stable throughout each command.

```sh
export BIN="$PWD/target/toolchain"
work=$(mktemp -d)
fixture=toolchain/maintainer/complete-replay
sh toolchain/source-release.sh build "$fixture/package" "$fixture/source.binary" "$work/example"
sh toolchain/source-release.sh verify "$fixture/package" "$fixture/source.binary" "$work/example"
sh toolchain/source-release-test.sh "$BIN"
```

The bundle has two files, `source.proof` and `program`. Verification
needs only the package driver and verifier. It regenerates the
statements, checks each proof and compares the verified C with a
separate locked translation. It then compiles the C and compares the
executable bytes without running the supplied program. The bundle
is unsigned. It carries no specification approval or production
Ofuda. The source translator, verifier, C compiler and host remain
trusted.

Use `--checked` on both commands to check the companion contracts
during translation. For reproducible executables, use the same target,
compiler, linker, options and output basename. On macOS the output
basename affects the ad hoc signature. Specify it with
`--link-name NAME` after `--checked` when applicable. The default is
`program`.

The compiler source is in `toolchain`. Recreate the package driver
sources with `sh toolchain/tools.sh "$BIN/makoto-seed" "$work" toolchain --prepare-package`.
This copies the bootstrap sources into `$work/tool-build/package`
without invoking the seed. Their pins are `source-pinned/compiler.binary`
and `source-pinned/package.binary`. Local builds and independent
verification of both bundles have reproduced the bootstrap executables.

### Issue proofs in groups

The [grouped format](source-groups-test.sh) lets the verifier process
one group of statements at a time. It takes two authenticated inputs.
The source lock binds resolution and the inventory pin commits to the
compiler input, the ordered groups and the obligation count. The
fixture below has an initial definitions group, two function groups
and an examples group.

```sh
export BIN="$PWD/target/toolchain"
work=$(mktemp -d)
fixture=toolchain/maintainer/complete-replay
"$BIN/makoto-package" lock "$fixture/package" > "$work/lock"
for action in build verify; do
    sh toolchain/source-release.sh "$action" "$fixture/package" \
        "$fixture/source.stream" "$work/bundle" --groups "$work/lock"
done
```

For a release, obtain both pins independently. The fixture makes its
lock locally to illustrate the interface. To separate issuance from
verification, run the following commands with a new claims file.

```sh
"$BIN/makoto-derive" export-groups-v1 "$pkg" "$lock" "$pin" "$work/claims"
"$BIN/makoto-reissue" issue-groups-v1 "$lock" "$pin" "$work/claims" > "$work/proofs"
"$BIN/makoto-derive" verify-groups-v1 "$pkg" "$lock" "$pin" "$work/proofs" --build > "$work/verified.c"
```

To check the claims file against an independent Ukehi identity export,
run the [group comparison](../docs/native-proof-tasks.md#byte-comparison-of-grouped-statements-on-2026-12-29).
The Makoto reader reports the first differing procedure, checks the
entire final example group and rejects trailing bytes.

Each frame starts with its canonical decimal byte length and LF.
The issuer accepts up to 64 MiB per statement group and produces up
to 16 MiB of evidence per group and 128 MiB in total. The checker
regenerates each group, verifies each receipt and requires exact
end of input before emitting any translation.

The grouped issuer tries a bounded refutation when its usual producers
leave a goal open. Add `--trace-first` to `issue-groups-v1` to try the
refutation first. The same option follows `--groups SOURCE_LOCK` when
building a bundle. The verifier accepts either order without an option.
Each `makoto-source-refutation/1` receipt records the round count and
split term at each node. The checker must reconstruct the same split
and close both children, or establish a contradiction at a leaf.
It rejects partial trees, extra steps and exhausted bounds.

### Pin a grouped release

Two valid proof streams for the same source can produce the same
program. To identify the exact release, add `--identity` after the
group options and before `--checked` or `--link-name`. Building
prints a single `sha256:` ID after publication. For verification
pass the expected ID from a trusted record outside the bundle. For
example, in the fixture above, set `pkg=$fixture/package`,
`lock=$work/lock` and `pin=$fixture/source.stream`.

```sh
id=$(sh toolchain/source-release.sh build "$pkg" "$pin" "$work/identified" --groups "$lock" --identity)
sh toolchain/source-release.sh verify "$pkg" "$pin" "$work/identified" --groups "$lock" --identity "$id"
sh toolchain/grouped-identity-test.sh "$BIN"
```

The [Makoto identity helper](tools/release_id.mkt) hashes the
`makoto-grouped-release/1` record. Its LF-terminated fields in
order are the header, translation mode, digest of the link basename,
source lock digest, inventory digest, serialized proof digest,
verified C digest and executable digest. It reads one file at a time.
The limits are 128 MiB for proofs and 192 MiB each for C and the
executable. The [independent reference](grouped-identity-test.sh)
shows the exact encoding and reproduces the helper itself from
246 freshly issued, independently checked source proofs.

The ID covers bytes, including the chosen proof stream. It supplies
no signature, proof of toolchain provenance or production Ofuda.
Verification always resolves the source, checks the caller's source
and inventory pins, replays the proofs and compares the rebuilt
executable before checking the ID.

### Replay library evidence

The [library verifier](source-library-evidence-test.sh) works on
original 0.1 manifests with an authenticated source archive. For
example, the pinned Adler-32 package has 69 statements.

```sh
pkg=toolchain/source-pinned/adler2
pin=$pkg.pin
work=$(mktemp -d)
"$BIN/makoto-derive" library-inventory-v1 "$pkg" "$pin" > "$work/claims"
"$BIN/makoto-reissue" issue-library-v1 "$pin" "$work/claims" > "$work/proofs"
"$BIN/makoto-derive" source-library-evidence-v1 "$pkg" "$pin" "$work/proofs"
sh toolchain/source-adler-evidence-test.sh "$BIN/makoto-derive" "$BIN/makoto-package" "$BIN/makoto-reissue"
```

The verifier also accepts `--build` and `--build-checked`. Both require
the archive proof and every serialized receipt. The library-only
`makoto-linear/4-library-closed/1` profile checks closed arithmetic
and bounded byte repetitions. Its receipts cannot be used for a
binary package. Versions 1 and 2 of the archive reader also support
bitwise bounds, byte arrays and records with two integer fields and
zero defaults. A record receipt binds the original definition block
and claim as well as a nested arithmetic proof of the projection.

To create a local unsigned library bundle, supply the authenticated
source pin separately for both commands. For example, run

```sh
pkg=toolchain/source-pinned/crc32fast
work=$(mktemp -d)
for action in build verify; do
    sh toolchain/source-release.sh "$action" "$pkg" "$pkg.pin" "$work/lib" --library
done
```

The two files are `source.proof` and `library.c`. Verification replays
the proofs against source, independently rebuilds under the lock and
compares both translations with the supplied file. It never compiles
supplied C. Pass `--checked` on both invocations for runtime checks.
Other archive profiles have separate coverage and may lack issuers.

For ArrayVec the version 11 pin enables record projections, ground
claims, storage ranges and traces. The [ArrayVec regression](source-arrayvec-evidence-test.sh)
rebinds the source and evidence after changing the kept length.

### Replay a library by proof procedure

An archive with declarations can also use `--library --selections`.
The procedure number tells the verifier which rule to try. The
verifier recreates the original declarations and claim, checks
their identities and runs that rule. No stored success bit is used.

```sh
export BIN="$PWD/target/toolchain"
work=$(mktemp -d)
pkg=toolchain/source-pinned/aead
for action in build verify; do
    sh toolchain/source-release.sh "$action" "$pkg" "$pkg.pin" "$work/aead" --library --selections
done
```

The version 1 selection profile requires a nonempty declaration block.
To exercise the complete pinned Norito library as well, run
`sh toolchain/source-selection-test.sh "$BIN/makoto-derive" "$BIN/makoto-package" full`.

For archive versions 2 through 71 use the same bundle commands.
The Makoto verifier selects the route from the source pin. Run
`makoto-derive selection-plan-v1 PIN` to inspect the route and
source lock. The [routing test](source-selection-plan-test.sh)
checks supported versions and malformed pins.
For either archive or model pins, `selection-lock-v1 PIN` prints
only the source lock. `issue-selected-v1 PACKAGE PIN` and
`source-selected-v1 PACKAGE PIN RECEIPTS` choose the version
from that pin. The latter takes an optional `--build` or
`--build-checked`. The [dispatch test](source-selected-test.sh)
compares the automatic and explicit commands.
The [versioned regression](source-versioned-selections-test.sh)
includes linked sources, empty declarations and crossed pins.
`issue-selections-vN PACKAGE PIN` emits the ordered receipts.
`source-selections-vN PACKAGE PIN RECEIPTS` checks them and accepts
`--build` or `--build-checked` to translate the verified input.
Use the exact version from the source pin in place of N.
The [choice test](source-choice-evidence-test.sh) also exercises
the separate arithmetic evidence format for Subtle.

A model library uses the same bundle commands with its own model pin.
The verifier checks the ordinary statement, the permitted change to
the published statement and both identities. For a linked example
use `toolchain/source-pinned/model-closure/norito` and
`toolchain/source-pinned/norito-modern.pin`. Run
`sh toolchain/source-model-selections-test.sh "$BIN/makoto-derive" "$BIN/makoto-package" full`
to include this example. The [kit test](source-ports-test.sh) takes
the independent kit checker and extracted kit directory. It also
checks the exact open obligation IDs on partially supported packages.
The [filesystem test](source-model-v3-test.sh) exercises the Tempfile
library. Pass the derive and package executables followed by `full`
to also compile and run its tests in both modes. See the
[filesystem contract assumptions](source-pinned/FILES.md).
Run the [word result test](source-model-v4-test.sh) with the same
arguments to check Getrandom. Use `entropy` for its kit test.
The [word contracts](source-pinned/WORDS.md) describe the boundary
between verified decoding and the host random source.
The [record test](source-model-v5-test.sh) covers the
[independent locale implementation](source-pinned/LOCALE.md).
The kit test loads this root from `locale/`. Pass `locale` to
exercise both compilation modes or `partial` to check the open
IDs for SHA-1, Httparse and Memchr in archive 16 and Bech32 in archive 18.
Use `digest` for the complete SHA-1 replay in archive 17 and
`linked` for the incomplete HMAC and Soranet PQ profiles. The
[graph test](source-graph-test.sh) takes the derive and package
executables. It uses two clients of a shared library and checks
the resulting claims, locked translations and altered inputs.

Use `tags` and `sizes` for complete replay of
[Language Tags](source-pinned/TAGS.md) under model 7 and
[Soranet PQ](source-pinned/SIZES.md) under model 8.
The [width test](source-sizes-test.sh) takes the derive executable,
package driver and extracted kit directory. It checks a three-library
closure and rebinds the evidence to two false source variants.
The [array test](source-nullary-test.sh) takes just the first two
arguments and checks constant byte arrays and updates.

The kit test accepts `segments` to build and verify SM3 under
archive 19. The [array regression](source-segment-array-test.sh)
takes the derive executable and checks the supporting statements
and changed definitions. Pass `arrays` to the kit test to compare
the open claims for ChaCha20, SM4, PBKDF2, HKDF, POLYVAL and
GHASH against their archive 19 and 20 pins.

The [field scope](source-archive-v21-test.sh) and
[block scope](source-archive-v22-test.sh) tests take the derive
and package executables. The [clause test](source-clauses-test.sh)
uses the same arguments for model 9. Pass those two executables
and the extracted kit directory to [the model 9 kit test](source-model-v9-test.sh)
to check the linked candidate and the 56 open IP address claims.

Use `aggregates` to issue, replay and build the POLYVAL and GHASH
roots under archive 23. The [aggregate test](source-aggregate-test.sh)
checks the proof methods and changed declarations. Use `scopes`
to compare the remaining open claims for Iroha SCCP, AES and
Percent Encoding. The [model 10 regression](source-observations-test.sh)
takes the derive and package executables and the extracted kit.
It checks the [additional observations](source-pinned/OBSERVATIONS.md)
and refuses incomplete Module Lattice proofs.

Use `paired` to check all HMAC statements under archive 24 and
`limits` to compare the remaining Itoa, PBKDF2 and HKDF claims.
The [paired-array regression](source-paired-array-test.sh) takes
the derive executable. The [shift regression](source-shifts-test.sh)
takes the derive and package executables and the kit. It checks
the new width rule and the five open Module Lattice assertions.

Use `kdf` for PBKDF2 and HKDF under archive 25. The
[linked declaration test](source-linked-wide-test.sh) takes the
derive executable. It exercises both size limits and the original
and renamed statements. For bundles with ordinary evidence,
`makoto-derive evidence-lock-v1 binary PIN` or
`makoto-derive evidence-lock-v1 library PIN` validates the pin
and prints its source lock without authorizing a build.

Use `addresses`, `quarter` and `rounds` to verify IP address,
ChaCha20 and SM4. The [record test](source-fields-test.sh) takes
the derive executable, package driver and extracted kit. The
[word updates](source-quarter-test.sh) and [packed round
checks](source-packed-rounds-test.sh) take the derive executable.
Use `projections` to compare the open claims on the earlier
Curve25519 Dalek, Poly1305 and ChaCha20Poly1305 pins.

Use `windows` for AES under archive 28, `cells` for Curve25519 Dalek
under archive 29 and `digits` for Itoa under archive 30.
The [window](source-window-contract-test.sh), [literal cell](source-literal-cell-test.sh),
[digit](source-digit-contract-test.sh) and [rendering](source-render-contract-test.sh)
tests take the derive executable. Pass the derive and package
executables and the kit to the [conditional](source-forks-test.sh),
[enumeration](source-choices-test.sh) and [constructor](source-faults-test.sh)
tests. They check models 13 through 15 and the exact Hex obligations
that remain open.

Use `search` for Memchr under archive 31. The [search regression](source-seek-contract-test.sh)
takes the derive executable. The [size regression](source-lengths-test.sh)
takes the derive and package executables and the extracted kit.
Use `makoto-derive export-archive-v1 PACKAGE PIN` to inspect the
authenticated legacy inventory without issuing proofs. Run
`sh toolchain/source-archive-export-test.sh "$d" "$verify_libraries" "$kit" 31`
to compare all 40 legacy roots with the independent exports.

Use `radix` for Bech32 under archive 32. The [encoding contract](source-radix-contract-test.sh)
and [prefix invariant](source-prefix-frame-test.sh) tests take the
derive executable. The [option lookup regression](source-refine-test.sh)
takes the derive and package executables and the kit. It checks model 17
and the 20 remaining Hex obligations.

Use `limb` for Num Bigint, `octets` for both Dalek roots and `hex` for
Hex. These suites compare both builds to the locked translations and
check altered methods. The [legacy comparison](source-legacy-coverage-test.sh)
takes the derive executable, library verifier, extracted kit and an
archive version from 31 through 36. It checks every still-open ID in
order. The [linked checks](source-lanes-test.sh) take the derive and
package executables and the kit. Model 20 leaves 48 claims open in
iroha_version. See the [proof task list](../docs/native-proof-tasks.md)
for the archive and model tests and the remaining self-verification work.

Archive 37 and 38 add nested record checks and byte-level digest
recomputation for iroha_sccp. With the same frozen tools and library
kit, run `sh toolchain/source-ports-test.sh "$verify_libraries" "$kit" profiles`
with `BIN` set to the directory containing the tools. All 791 statements
passed in both modes and a changed method stopped emission. This brings
the cumulative total to 43 of 118 roots and 20,809 statements. The
[proof task list](../docs/native-proof-tasks.md#library-replay-through-archive-38-and-model-20-on-2026-12-29)
records the scope of the measurements and the current self-verification
failure.

Archive 39 and 40 extend percent_encoding replay to 674 of 781
claims. Model 21 checks Result matches and leaves 33 open claims in
iroha_version. The [reproduction commands](../docs/native-proof-tasks.md#library-replay-through-archive-40-and-model-21-on-2026-12-29)
include the ordered comparison for all 40 legacy roots and the first
remaining failure in the verifier's own proofs.

Archives 41 through 43 check another 35 percent_encoding claims.
Models 22 and 23 leave 16 open iroha_version obligations.
The [test commands](../docs/native-proof-tasks.md#library-replay-through-archive-43-and-model-23-on-2026-12-29)
cover range loops, option sizes, copied values and byte projections.

Archives 44 through 46 cover ASCII membership, cursor bounds,
writing and decoding. The [ordered comparison](../docs/native-proof-tasks.md#library-replay-through-archive-46-and-model-24-on-2026-12-29)
leaves 30 open percent_encoding statements. Model 24 leaves seven
iroha_version obligations open.

Archive 48 completes all 781 percent_encoding claims in both
compiler modes. The [compiler and library checks](../docs/native-proof-tasks.md#compiler-import-lookup-and-archive-48-on-2026-12-29)
cover the updated compiler and package driver and the cumulative
44 of 118 library roots with 21,590 statements.

Model 25 completes all 3,170 iroha_version statements in both
build modes. The [archive 50 checks](../docs/native-proof-tasks.md#linked-version-proofs-and-archive-50-on-2026-12-29)
bring the cumulative count from individual runs to 45 of 118
library roots and 24,760 statements. Use `versions` in
`source-ports-test.sh` for the linked version package.

The verifier accepts up to 4,096 functions including imports in a
module. [Archive 53](../docs/native-proof-tasks.md#function-catalog-and-archive-53-on-2026-12-29)
replays 20,601 of 21,246 legacy statements. Use
`source-legacy-coverage-test.sh` with version 53 for the ordered
open IDs and `body-walk-test.sh` to check the catalog limit.

[Archive 55](../docs/native-proof-tasks.md#archive-55-and-bounded-observations-on-2026-12-29)
replays 20,635 of 21,246 legacy statements, with 70 open in
httparse. Use `source-textscan-test.sh` and `source-reply-test.sh`
to exercise the new rules and their refusal cases.

[Archive 71 and linked model 40](../docs/native-proof-tasks.md#archive-71-and-linked-model-40-on-2026-12-29)
cover all five remaining legacy packages in their individual runs.
Use `source-legacy-coverage-test.sh` with version 71 to check all 40
roots against the ordered ID lists. The model 40 Torii test checks
the exact 168 open statements in `source-pinned/torii-v40.open`.

[Linked models through 52](../docs/native-proof-tasks.md#archive-71-and-linked-model-52-on-2026-12-29)
include all 724 Ciborium statements. The [Ciborium test](source-addends-test.sh)
compares both verified builds with the locked translations, then
changes claims and premises and checks that the verifier rejects them.
The [evaluation order test](body-order-test.sh) checks when to save a
local before evaluating a call with a slice argument.

[Linked models through 63](../docs/native-proof-tasks.md#archive-71-and-linked-model-63-on-2026-12-29)
accounted for 98,166 source statements. The current verifier pin covers
113,598 statements, including rules for byte offsets, nested writes,
integer vectors and linked lemmas. The [standard library survey](../docs/native-proof-tasks.md#independent-library-and-release-replay-on-2026-12-30)
matched 3,252 ordered statements across 23 of 118 imports. The other
95 imports still need translation or proof support. The
[integer test](source-integer-test.sh) checks 156 statements on each
of the imported and explicit packages and tests changes to the
arithmetic, vector updates and examples.
The [Pairs test](source-pairs-test.sh) checks 12 nested return claims
and a selected Torii contract. For the full Torii comparison, run
`sh toolchain/source-torii-test.sh DERIVE DRIVER KIT` with the matching
verifier, package driver and locked library kit. It checks the ordered
open statements for models 40 and 56.

For independent inspection, `makoto-derive export-model-v1 PACKAGE PIN`
takes a final argument of `--ordinary` or `--published`. It verifies
the source and both archive digests before printing the chosen
statement stream, even when some proofs remain open.

For the HTTP kit root, use `source-pinned/ports/http-v15.pin`.
The previous `http.pin` retains 23 open claims. To reproduce the
successful and incomplete cases, run the kit test with the final
argument `http`, then with `open`. The [decimal example](source-decimal-test.sh)
also runs without the kit. It takes the derive and package executables.

### Prepare an inventory for review

The Makoto driver locks the source closure. The verifier checks that
lock, regenerates the declarations and goals, and writes a proposed
pin only when every goal closes. For example, run

```sh
pkg=toolchain/source-pinned/aead
"$BIN/makoto-package" lock "$pkg" > "$work/source.lock"
"$BIN/makoto-derive" source-archive-candidate-v1 "$pkg" "$work/source.lock" > "$work/candidate"
cmp "$pkg.pin" "$work/candidate"
```

Use `source-archive-candidate-vN` or `source-model-candidate-vN` with
the exact version of the intended proof profile. For grouped sources
use `source-groups-candidate-v1`. All three take the package and
source lock. Authenticate the source and check the inventory against
an independent reference before distributing a new pin. The
[candidate regression](source-candidate-test.sh) covers stale input,
malformed locks and a false source with a fresh lock.

### Report partial witness coverage

For the earlier mode that reports partial witness coverage, use

```sh
"$out/makoto-derive" replay "$ofuda" "$ofuda_id_hex" "$artifact" "$evidence_dir" "$package"
```

This runs the strict checks and independently [lowers](tools/lower.mkt)
each direct statement to a graph. The [receipt reader](tools/receipts.mkt)
rechecks each witness digest, identity and profile, then sends the
direct weights and derived graph to the embedded kernel. Congruence,
bounds and division-free integer relations require an independent proof
under the corresponding rule and replay of the exact singleton matrix.
The congruence rule includes Boolean case analysis. The integer relations
rule also checks order constraints. It rejects divisions and remainders. Unsupported direct
translations and failed replays are rejected. The [receipt checker](tools/receipts.mkt)
also evaluates unprepared closed contextual examples and selected
closed constructor projections from explicit vector literals. It
checks both the literal elements and their capacity. The [component checker](tools/component.mkt)
selects connected hypotheses and uses ordered congruence on supported unprepared
slices. These checks require the exact singleton witness. For supported
focused scalar countdowns it reconstructs the retained columns and
replays the contradiction row at that width. Other envelopes, including
pruned cut lists, are decoded only.
Their statements still need independent proofs. The release and source
pins must be trusted, and this command does not rebuild the executable.

On the same inputs, `replay-sliced` also checks [focused slices](sliced-focus-test.sh).
The `replay-countdown` mode additionally checks [recursive arguments](countdown-test.sh).
Each mode reconstructs the supported cases from the pinned source and
reports the number of envelopes it could only decode.
Use `replay-tree` for the additional tree cases and `replay-abstract`
to include [observation data](observed-data-test.sh). The
`replay-focused` mode also checks [multi-row witnesses](focused-data-test.sh)
against the reconstructed columns and row order. Use `replay-context`
with the same arguments to additionally replay [unprepared contextual
and focused singleton witnesses](context-data-test.sh). The checker
reconstructs the signed cells from the regenerated statement before
applying the supplied multipliers. A standalone sparse envelope can be
decoded independently of its enclosing certificate. Its selection is
still outside this replay mode. An exhausted bound or
unrecognized case cannot establish a new proof.

The optional `replay-grounded` and `replay-cases` commands accept
the same arguments as `replay-context`. They add checks for grounded
arithmetic components and [Boolean case splits](cases-test.sh).
The [archive tests](archive-test.sh) exercise a 128 MiB aggregate limit.
The limit for individual source files remains 16 MiB.

The [Norito statement generator](tools/legacy.mkt) reads a locked 0.1
package and emits a NUL-framed archive of IDs and statements. From the
checkout run the following commands to reproduce all 2,804 statements
from the included source closure. The test compares every byte and
checks modified sources and locks. A matching archive establishes
statement identity. Proof replay requires a separate check.

```sh
out=target/toolchain
sh toolchain/norito-definitions-test.sh "$out/makoto-models" "$out/makoto-package"
"$out/makoto-models" toolchain/norito-pinned/norito toolchain/norito.sources archive > "$out/norito.statements"
```

To establish the pinned Norito statements directly from source, run

~~~sh
out=target/toolchain
"$out/makoto-derive" source-archive-v1 toolchain/norito-pinned/norito toolchain/norito-pinned/source.archive
~~~

This command uses the [same generator](tools/renderer.mkt) as
`makoto-models`. It resolves the 0.1 package and dependencies once,
checks the source hash and reconstructs the ordered definitions and
statements in memory. A [trusted pin](norito-pinned/source.archive)
also fixes the archive hash, the count of 2,804 statements and
`archive-coverage-v151`. Every statement must pass. Changes to a
dependency, the pin format, the count or the regenerated bytes stop
the check before a proof result is printed. Exit 3 reports open
statements. Exit 1 records a refusal and exit 2 indicates incorrect
arguments.

The source translation and proof rules remain trusted. The check
establishes these regenerated statements under those rules. Checking
a signed release, its serialized certificates or its machine code
requires separate checks.

The [library pins](source-pinned/README.md) exercise the same check
on six packages with 1,193 statements. Four packages use the current
source manifest. The SHA-2 and CTR examples use the separately reviewed
export revisions. To test these packages and the mutation controls, run

```sh
sh toolchain/source-library-test.sh target/toolchain/makoto-derive
```

For an archive with a statement inventory, the following check establishes
all the supplied statements without requiring a graph export.

```sh
"$out/makoto-claims" verify "$ofuda" "$ofuda_id_hex" "$artifact" "$evidence_dir" "$package" "$statements"
```

It fails if even one statement is unsupported. It authenticates the
release and binds the definitions, goal order, statements, prelude,
kernel build and aggregate base. It then tries to establish every
statement directly without consulting the supplied witnesses for proof.
It supports the empty package definition set used by this bootstrap.
`makoto-claims extract < syntax.json > statements.bin` converts the
production observer's syntax stream. Each decoded statement is limited
to 262,143 bytes, each ID to 65,535 bytes and the complete output to
128 MiB. The reader accepts up to 1,024 outer binders and 1,024 hypotheses
per statement. Use the observer for a separate export from production
Core to compare with the Makoto source inventory.

The integrity and graph audit commands accept an optional package directory. Both check the
Ofuda ID, artifact digest and size, empty assumption ledger, summary, and
each referenced evidence digest and its base, goal, ID and profile. They
read a subset of canonical JSON with sorted keys, unescaped printable
ASCII strings and signed 64-bit integers. With a directory they derive
the flat 0.2 source inventory, check roles and hashes of the manifest,
policy, modules and companions, and recompute the source tree digest.
The inventory supports up to 512 modules including `main`.

`makoto-audit` also checks the separate SHA-256 pin of a JSONL export
from the production direct receipt observer. It binds records in order
to the evidence digests and obligation IDs. From the supplied node graph,
roots and column count it derives every counterexample matrix, ignoring
the observer's expected matrices. It decodes the released direct weights
and runs the [Makoto kernel](../crates/kamotsu/src/native_proof/kernel.mkt).
Positive rows are validated on input. Negated rows are materialized
when first reached, then reused by sibling branches. Both share 65,534
arena words, including the initial contradiction row. Exhaustion fails
the expansion without producing a matrix.
A separate producer attempts new weights using cancelling rows and
negative cycles in difference constraints, then bounded Fourier–Motzkin
elimination. Every successful candidate is serialized and replayed from
scratch. Search cannot rescue a failed check of released evidence.

**An audit exit of zero means the direct subset passed.** Read the open
count. By default, other supported envelopes are decoded only. With a
statement file as an additional argument after the package, the audit checks
the definitions, prelude and toolchain bindings, recomputes each goal digest
and tries to establish the supplied statements by typed evaluation, congruence
and bounded arithmetic. It counts those proofs separately. They do not validate
the original selector derivations. The observer
uses the front end and the goal translation of the toolchain to regenerate
Core and Ukehi goals and to lower them to graphs.
The Makoto audit trusts the graph inputs. It cannot establish their
correspondence to source, interpret policy, verify a signature or
reproduce the production executable. Use `kamotsu verify` for a release.

### Individual arithmetic tools

These commands use standard input. The first three lines of a proof
packet are the expected base and goal (each `sha256:` plus 64 lowercase
hex digits), and the obligation ID. End each line with LF.

| Tool | Input following the three lines | Result |
| --- | --- | --- |
| `makoto-prove` | Compact graph | Serialized direct witness, or nonzero exit and no witness |
| `makoto-direct` | One evidence line, then the graph | Replay status |
| `makoto-replay` | One evidence line, then one matrix per line | Replay status |

`makoto-graph` takes only the compact graph and emits matrices.
[The graph module](tools/branches.mkt) specifies node and root records.
Each matrix starts with the column count, then signed cells in row order,
constant first. A cell consists of sign, low word and high word. All words
are comma-separated canonical unsigned decimals. Proof search is bounded
and incomplete. See the [producer tests](prove-test.sh) for packets and
open cases. These tools use the production kernel with only its empty
entry point removed during assembly.

## Start from the production compiler

`sh toolchain/bootstrap.sh --from-kamotsu` builds the first executable
using the installed tool. `KAMOTSU` selects a specific executable.
`sh toolchain/bootstrap.sh --qualify` additionally runs interpreter and
checked native examples, a local unreviewed release, independent verification
with the package policy, a locked rebuild, the Makoto integrity check and
strict source regeneration with `replay-complete-v36`. Every stored witness
must replay, including thin witnesses that require sparse premise selection.
It compares executable and Ofuda bytes in a disposable package. Keep the
installed compiler unchanged throughout.

For a separate interoperability test, run `sh toolchain/reproof-test.sh
PACKAGE GRAPH_JSONL` on a frozen seed release. The Makoto producer reads
only the Ofuda and graph export. The test assembles a disposable copy
with every direct witness replaced, retaining the released evidence for
other rules. The production verifier checks that copy against the package.
Use the third argument `seed_package` for the driver release.

This S0 qualification covers the compiler package in `src`. The
[driver qualification](maintainer/package.sh) separately seals and
checks the local package manager, including the same compiler sources.
Use `sh toolchain/maintainer/package.sh toolchain NEW_DIRECTORY` in a
frozen checkout. The verifier tools and self-compiled executables lie
outside both releases' source proofs. See the repository's
[qualification measurements](../docs/native-proof-tasks.md#makoto-bootstrap-compiler)
for the observer command, remaining proof work and library gaps.

## Verify a locked package before building

The compiler and local package driver each ship with an independent
inventory pin. To check the source lock, regenerate and prove every
statement, and build from the same in-memory source, run

```sh
bin=target/toolchain
"$bin/makoto-derive" verify-locked-v1 toolchain "$bin/compiler.seed.lock" toolchain/source-pinned/compiler.stream --build > compiler.c
cmp compiler.c "$bin/makoto-seed.c"
```

Omit `--build` for a verification summary. Use `--build-checked` for
runtime checks. The lock covers the package manifest and source log,
including changes that preserve the compiler input. The verifier
checks the resolved input against the independent inventory and uses
the same statement rules as `verify-stream-v1`. Both pins need a trusted
origin. Unsupported bodies and open goals prevent code generation.
This command does not create a production Ofuda.

## Check and rebuild the witness producer

Use the same three installed tools and an empty destination. The
[producer check](verify-producer.sh) builds its source package,
separates mutable calls and checks the independently supplied
[source lock](source-pinned/producer.sources) and
[statement inventory](source-pinned/producer.stream). The verifier
establishes the obligations before translating the producer. The
driver independently translates the locked input and the two C files
must match. The script runs the rebuilt producer on original and new
receipt streams and checks that changed proofs are rejected.

```sh
sh toolchain/verify-producer.sh target/toolchain target/producer-check
```

The executable is published as `target/producer-check/makoto-reissue`
only after those checks pass. The producer's choice of how to search
for a witness never authorizes the resulting proof.

The [producer inventory](source-pinned/producer.stream) covers 26,830
statements. The [selector tests](selector-order-test.sh) exercise the
choice between bounds, focused, grounded and relational evidence.
The [repeat tests](repeat-budget-test.sh) check a change in proof shape
at 4,097 elements. The [helper comparisons](../docs/native-proof-tasks.md#replaying-newly-generated-helper-receipts-on-2026-12-30)
distinguish successful generation from compatibility on other receipts.

Add `--evidence` to the producer check to export the statements, issue
fresh proofs, replay them from source and compare the rebuilt producer's
proof stream byte for byte. Use a new directory for every run.

The [Makoto selector](tools/share.mkt) copies the reachable rule
definitions and their companions from the verifier sources. During
bootstrap and the producer check, the verifier checks the selector
against [its separate pin](source-pinned/share.binary). Both builds
of the selector must emit identical C before it runs. The producer
and verifier keep independent source and statement inventories.

## Check and rebuild the verifier

Use a new directory for this longer check. It needs the installed
Makoto seed, package driver and verifier, plus a C11 host compiler.
The source package includes both copies of the arithmetic checker.
The Makoto loan rewriter separates mutable calls before verification.

```sh
sh toolchain/verify-verifier.sh target/toolchain target/verifier-check
```

The first verifier checks the source lock and independent inventory
before emitting C. The script compares this output with an ordinary
locked compilation, builds the new verifier, then requires it to
verify its own source and reproduce the same C byte for byte. It also
runs receipt and false-measure controls on the rebuilt verifier.
The command keeps the installed verifier unchanged. The pins in
`source-pinned/verifier.sources` and `source-pinned/verifier.stream`
cover the lifted source package. Keep their independent origin when
changing that package.

The optional `--evidence` argument also works here. It requires
`makoto-reissue` for the first issuance. Both verifier generations
then check the same evidence against the resolved source. Allow
space for the grouped claims file, about one gigabyte on this revision.

## Verify a framed source stream before building

After resolving the package under its source lock, pass the framed
source to the verifier. Use a pin from a trusted release. The verifier
reads the input once and checks the complete stream before code generation.

```sh
bin=target/toolchain
"$bin/makoto-package" locked toolchain "$bin/compiler.seed.lock" > compiler.input
"$bin/makoto-derive" verify-stream-v1 compiler.input toolchain/source-pinned/compiler.stream
"$bin/makoto-derive" verify-stream-v1 compiler.input toolchain/source-pinned/compiler.stream --build > compiler.c
cmp compiler.c "$bin/makoto-seed.c"
```

Use `--build-checked` to emit the additional runtime checks. As with
the other compiler commands, consume the output only on success.
The verifier independently proves the regenerated statements. A matching
inventory alone cannot establish a claim. The pin covers the source,
definitions, ordered groups of statements and total count. It does not
certify the backend, identify a compiled executable or authenticate itself.
The [format description](source-pinned/BINARY.md) describes the trust
assumptions and the separate source log.

## Maintainer checks

To refresh a qualification,
run `sh toolchain/maintainer/qualification.sh PACKAGE ARTIFACT_NAME OFUDA_ID`
on an independently verified, immutable release and compare its output
with the corresponding pin file. `makoto-derive inventory INPUT` emits the
binary statement list from a framed input after establishing the generated
claims. Use `makoto-derive inventory-full INPUT` to require successful
translation of every declaration and body in the function catalog. This
mode preserves the same statement format and rejects the entire list
if any one entry fails. Neither list alone can show that the translation is
complete. The qualification command binds it to the authenticated release,
checks strict source derivation, replays the supported witness families and
verifies the offline framed input. Pass a fourth argument to compare an
independent reference list byte for byte as well. The
[task list](../docs/native-proof-tasks.md#makoto-bootstrap-compiler) gives
the observer commands. Use `sh toolchain/maintainer/verifier.sh TOOL toolchain NEW_DIRECTORY`
for separate production release checks of `claims`, `examples` or `audit`.

`sh toolchain/maintainer/libraries.sh` measures all local library packages.
It writes a tab-separated result for each root, reports the first failing
stage and exits unsuccessfully if any package failed. Supply package paths
as arguments to select a different corpus. The script creates temporary
locks, resolves exact inputs, and compiles and links in both modes.
Successful linking still leaves proof and conformance checks to run.

`sh toolchain/maintainer/arithmetic.sh target/toolchain/makoto-seed NEW_DIRECTORY`
qualifies the direct checker and producer with an annotated copy of the
kernel in a disposable S0 package. It checks source digests and removes
the additional proof clauses to recover the exact original. The bootstrap builds `makoto-audit` with
the same [arithmetic annotations](audit-kernel.sh) in a temporary copy.
Both digests and recovery of the original source are checked before use.
The other bootstrap tools use the unannotated kernel. The checked compiler enforces the
recursive `expand` measure in the arithmetic companion.
`sh toolchain/maintainer/lift-loans.sh target/toolchain/makoto-seed NEW_DIRECTORY`
builds a Makoto transformer that sequences selected mutable calls while
preserving short-circuit behavior. It accepts up to 4 MiB per module.
Larger inputs exit with status 2 and produce no output.
Set `KAMOTSU` to also test its output
and measure the transformer's obligations with the production compiler.
