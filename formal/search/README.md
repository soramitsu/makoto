# Search for proved programs that fail

A native certificate depends on more than the arithmetic checker. The front end,
the Core validator, Ukehi and the goal translation are trusted too. This tool
looks for a mistake in them. It writes random source programs, lets the compiler
prove them, and runs each accepted program in the reference interpreter. The
interpreter checks every bound, variant, arithmetic operation, assertion, contract
and invariant again. A fault in an accepted program is a soundness defect.

The C back end is trusted as well. With `--driver` each program is also compiled
with runtime checks, as a release, and as a release with the address and undefined
behavior sanitizers. All three must print what the interpreter printed.

| Family | Programs |
| --- | --- |
| `data` | Vectors, options, enums, subslices, payload bindings, calls with several exclusive loans, and right sides that change what the left side names. Each program runs on 1,296 inputs |
| `arithmetic` | 16 functions each, with one claim about casts, masks, shifts, division, wrapping operations, loops or arrays. About two claims in five are wrong by a small amount |
| `contracts` | 16 units each: calls, exclusive loans, recursion, recursive specifications with lemmas, refinement types, struct invariants, quantified loop invariants and scans |
| `collections` | Six functions each, which make claims about element writes, subslice loans, records, options, enums, vectors, loops with early exits, and 128-bit values |
| `compiled` | Eight functions each that return a value: arithmetic in all widths, conversions, tables, checksums, options, and loops over slices of up to 200 elements. Many follow a pattern that the back end replaces by a faster form. In half of them one token is changed |

For `collections` the tool replaces each claim that stays open by `true` and proves
the program again, so one false claim does not hide the others. The report counts the
claims that were attempted and those that were proved and then checked at run time.

For the other families except `data` the tool first asks which obligations are proved, drops
every function with an open one, and runs the others on 121 pairs of boundary
values, or on 144 windows of a long slice.

The [data](programs/src/main.mkt), [arithmetic and contract](programs/src/arithmetic.mkt),
[collection](programs/src/collections.mkt) and [compiled-value](programs/src/compiled.mkt)
generators share a Makoto package. To print one data program or check the original 3,000 data seeds,
2,000 arithmetic seeds, 1,000 contract seeds, 300 collection seeds and
200 compiled-value seeds, use a Kamotsu built from this checkout.

```sh
sh toolchain/bootstrap.sh --snapshot
sh toolchain/driver/build.sh target/toolchain/makoto-seed target/makoto
export KAMOTSU="$PWD/target/makoto/bin/kamotsu"
sh formal/search/data_programs.sh 1
sh formal/search/programs/test.sh
```

`search.sh`, `goals.sh` and `native.sh` build the generator once in a
temporary directory. Set `MAKOTO_PROGRAMS` to reuse an executable built
from the same sources. The standalone command takes one signed ASCII
decimal seed, up to 4,300 digits. Negative seeds use their magnitude.
The program preserves the draw order, including draws for alternatives
that are discarded. An exhausted draw or recursion bound stops generation.
The regression checks the original source bytes, including whitespace,
and the standalone command's extra newline. For arithmetic programs,
`programs arithmetic SEED COUNT MASK` generates up to 64 functions and
retains function `fN` when bit N of the unsigned decimal mask is set.
Use `programs contracts SEED COUNT MASK` for contract units. This family
seeds the stream with the UTF-8 spelling of `contracts`, one space and
the signed decimal seed, using version 2 of Python's byte-seed convention.
Use `programs compiled SEED COUNT MASK` to generate value functions and
their checksum drivers. Odd seeds exercise whole arrays in the 0.1
language. Even seeds can also use subslices, payloads and 128-bit words.
All functions consume their body draws, even those excluded after proof
coverage. The compiled-value driver draws inputs for retained functions
in source order.

For collections use `programs collections SEED COUNT TOKENS`. Pass `-`
to keep all claims. A comma-separated list such as `f2,f0:assert:1`
drops one function and replaces the first assertion in another with
`true`. The seed prefix is `collections `. Given a JSON array of compiler
coverage observations, `programs blame FILE` prints the removal tokens
and `programs claims FILE` counts claims. The report records the digests
of the generator sources alongside the compiler digest.

```sh
export KAMOTSU="$PWD/target/makoto/bin/kamotsu"
bash formal/search/runner/test.sh
bash formal/search/search.sh --compiler target/makoto/bin/kamotsu --family data --seeds 0 3000 --limit 180
bash formal/search/search.sh --compiler target/makoto/bin/kamotsu --family arithmetic --seeds 0 2000 --limit 180
bash formal/search/search.sh --compiler target/makoto/bin/kamotsu --family contracts --seeds 0 1000 --limit 180
bash formal/search/search.sh --compiler target/makoto/bin/kamotsu --driver target/makoto/bin/makotoc --family compiled --seeds 0 200 --limit 180
bash formal/search/search.sh --compiler target/makoto/bin/kamotsu --family collections --seeds 0 300 --limit 180
```

The [runner](runner/src/main.mkt) filters coverage, classifies process
results and writes the report in seed order. The shell starts the jobs
and applies each time limit with `timeout` on PATH (GNU coreutils on
macOS). The half-open seed range uses signed 64-bit integers. To reuse a
runner built from this checkout, set `MAKOTO_SEARCH_RUNNER` to its path.

The command fails if an accepted program faults, or if the front end reports a
defect of its own (`E0890`). `--work` keeps the generated packages and `--report`
writes the counts with the digests of the compiler and of the generators. A seed
always gives the same program. The number of timeouts depends on the machine. For
compiled programs the report counts the files that contain each rewrite.

## Controls

[controls.sh](controls.sh) plants one defect at a time in a private copy
of the source under `--work`, builds it and requires the search to find
a proved program that fails. The [control driver](controls/src/main.mkt)
checks the edit site, schedules seed ranges and reads each completed
report. Set `MAKOTO_SEARCH_CONTROLS` to reuse a matching driver. The
fixture checks all eleven edits without rebuilding eleven compilers.

```sh
sh formal/search/controls/test.sh
bash formal/search/controls.sh --work /path/to/empty/folder --only narrow-group --step 6 --jobs 1
bash formal/search/controls.sh --work /path/to/another/empty/folder
```

On 2026-12-23 no accepted program broke a proved claim. The runs were 2,067 programs with stored data, 1,945 with 13,999 arithmetic claims, 1,000 with 8,253 claims about calls and loops, 300 with 2,049 claims about collections, and 200 compiled programs with 1,310 compared functions. The compiler refused 965 of the 6,500 programs, and 23 reached the time limit. All of these were data programs with seeds from 1178 on. Those 1,822 seeds ran again on 2026-12-24 with a limit of 25 minutes: 1,248 ran without a finding, 574 were refused and none reached the limit.
All 11 planted defects were found. These are results of the former Rust
compiler. [The controls](controls/src/main.mkt) now plant the same eleven
defects in the Makoto modules. On 2027-01-01 a search with the Makoto toolchain found the three
defects of the C back end: `narrow-group` at seeds 3, 5 and 10, `swapped-count` at seed 3 and
`unsigned-shift` at seeds 13 and 27. Without a defect these seeds had no finding. Only a few
seeds were run, chosen because their programs contain a grouped loop or a signed shift. The
search for the other eight defects has not been measured yet.

## False goals

The checker sees only goals that Ukehi writes for working programs, so a mistake in a
rule can stay hidden behind them. [goals.sh](goals.sh) takes the goals of real programs,
changes them, and looks for values that satisfy every hypothesis and falsify the claim.
A goal with such values is false, and the checker must leave it open. An unchanged goal
that was proved must not have such values either.

The values come from an evaluator in [observers](observers/sg_value.mkt). It follows the
Lean prelude and shares no code with the checker. The [observer](observers/goal_claims.mkt)
joins it with the goal generator, the proof search and the checker of the Makoto
toolchain. The tool builds that program from a private copy of the sources, so the
source tree stays as it is.

Use a dedicated `--work` directory for each search. The drivers replace
the generated programs and observer outputs there. Use `--built` to
reuse a trusted observer from the same checkout and build settings.
The two-compiler comparison always builds both observers. Set
`MAKOTO_GOAL_CHECKS` or `MAKOTO_COMPILER_CHECKS` to reuse a checker
built from the corresponding package in this directory.

The [goal checker](goal_checks/src/main.mkt) selects the programs,
applies each [control edit](goal_checks/src/edits.mkt) in a disposable
copy, and checks that the workers reported each expected input once.
Duplicate rows cannot stand in for missing results. Both checkers use
`std::file_manifest` to record their source inputs. Bash launches the
independent observers and collects their output.

[observers/build.sh](observers/build.sh) builds an observer with the compiler
named by `MAKOTO_SEED`, or `target/toolchain/makoto-seed`. In the C of a goal
observer, [goal_checks/compile.sh](goal_checks/compile.sh) fills in the two
functions that count and select the planted places.

```sh
sh formal/search/goal_checks/test.sh
bash formal/search/goals.sh --work /path/to/folder --seeds 0 40 --attack 2000
bash formal/search/goals.sh --work /path/to/folder --seeds 0 40 --attack 2000 --controls strict-quotient
```

The goals come from the generated programs above, from the [stored programs](samples) of the
compiler's tests, and from any package given with `--core`, as printed by `makotoc emit-core`. The changes
depend only on the program and the goal. `--hides` also gives bound variables the
identity of other variables.

With `--controls` the tool then plants a defect in one rule at a time and requires a false
goal to be accepted. The first pass notes which goals bring the checker to the changed place,
and a control repeats only those. The report counts the false goals that got there.
[boundary_goals.mkt](boundary_goals.mkt) has statements that fail only at a boundary, such as
a write just past the end of a slice. Ordinary programs reach these rules too seldom.
[rare_goals.mkt](goal_checks/rare_goals.mkt) has one small statement for each of 24 rules,
false only in the named case. All but one need no random change, so a control can be repeated
quickly. The control `repeated-identity` needs `--hides` and uses
[scope_goals.mkt](goal_checks/scope_goals.mkt).

A false goal first goes through the ordinary proof search, followed by the verifier. The
search stops at the first rule that works and prefers some rules, but a certificate can come from
anyone. With `--attack N` the tool therefore writes its own. It takes every preparation
profile that applies to the goal, all 38 translations that stand alone, all 11 that divide a
goal, and proof trees with one step above their leaves. It solves the resulting inequalities,
writes the certificate and gives it to the verifier. `N` limits the translations tried on one
goal. A new translation in the compiler stops the build of the tool until it is listed.

The attack also tries the `big-integers` profile, which the runs below did not list.
It also runs on the true goals. The report counts what it proves there, by profile,
translation and proof step. This shows which rules its certificates can use at all.

Not tried are proof trees with more steps, selections of prefixes, and weights other than
those that the solver finds. The verifier checks weights with exact arithmetic.

The published runs used the former Rust observer and the Rust proof search. On 2026-12-24, 15,205 goals of 303 programs were changed into 105,475 versions. The evaluator found values that satisfy the hypotheses of 79,451 of them and falsify 32,776. The checker accepted none of the false goals and 14,429 of the unchanged ones. The attack tried 25,434,609 translations and submitted 0 certificates for false goals. So no translation of a false goal gave inequalities that contradict each other, and the verifier had nothing to refuse.
Each of the 31 planted defects made the tool find an accepted false goal.

The Makoto observer has not repeated all 303 programs or the attack. On 2027-01-01 it changed
251 goals of 18 programs into 5,123 versions, with `--hides`. The evaluator falsified 2,518 of
them, and the checker accepted none. It also found each of the 31 planted defects with the
boundary, rare and scope goals. 29 of the statements needed no change (`--more 0`).
`wrapped-word` and `repeated-identity` used 60 changes and `--hides`.

## Emitted C

A wrong step in the C back end changes what a proved program does. [native.sh](native.sh)
calls each function by itself, in the reference interpreter and in the emitted C, and
compares the returned value, every `&mut` argument and the reported fault.

```sh
bash formal/search/native.sh --work /path/to/folder --mutations 3 --jobs 4
bash formal/search/native.sh --work /path/to/folder --controls
```

Both compiler comparisons use [compiler_checks](compiler_checks/src/main.mkt).
Set `KAMOTSU` to a Kamotsu built from this checkout. If the Norito and SIMD
UTF-8 sources live outside `libraries/`, add `--libraries DIR` with
`DIR/norito/src` and `DIR/simdutf8/src` populated. The host collects the
files, builds the Makoto checker in a temporary directory and runs the
observers. [The extractor](compiler_checks/src/programs.mkt) expands the
templates of the stored programs and assembles the library cases. The checker counts each
rewrite once per program and retains the first four mismatches per program.

The programs come from the [stored tests](samples) of the back end, the examples, the targets of the searches
above, and any package given with `--core`. The checksum, UTF-8 and SHA-256 loops that the
back end replaces by special code are taken from the library sources. `--generated N` adds
`N` programs of the families `data` and `collections`. With `--mutations N`
each program is also used in `N` versions with one or two changed tokens, as long as the
front end accepts them.

[native_claims.mkt](observers/native_claims.mkt) makes the inputs: limits of every type, slices of up to
4,500 elements, index pairs that take most of a slice, values that a slice contains, nearly
equal slices, shared slices that overlap, vectors with spare capacity, and trees up to 290
levels deep. After each call it frees what the caller owns, and no allocation may be left.
It compiles checked, release and library
code, with full optimization and with the address and undefined behavior sanitizers. A
release omits the checks that a proof makes redundant, so release code is only compared on
calls that return and meet their contracts.

With `--controls` the tool changes the emitted C in one place at a time, such as one lane of
a grouped sum, one constant of SHA-256 or the place that a fault reports. It must notice
every change.

Functions with a `Shared`, a lock, a task or a ghost value among their arguments, or with an
effect other than allocation, are left out. Failed allocations are not tried.

With `--base`, [native.sh](native.sh) compares two versions of the compiler.
[The observer](observers/emitted.mkt) writes checked, release, ARM64, library and
header output for the same programs. The Makoto checker accepts identical
texts and [the exported method-name change](compiler_checks/src/names.mkt).
It reports new `E0668` refusals separately, allowing only a previously
accepted program or `E0890` followed by `E0916`, `E0920` or `E0921`.
`--controls` must detect a changed digit in every mode and reject four
unrelated changes to refusals. The small local test exercises both report
formats without building the observers. A tree given with `--base` must have the
Makoto toolchain sources.

```sh
sh formal/search/compiler_checks/test.sh
bash formal/search/native.sh --work /path/to/folder --base /path/to/other/tree --controls
```

These counts come from the former Rust observers. On 2026-12-23 the interpreter and the emitted C agreed on every call: 3,226 functions of 835
programs, 496 of them with `Box`, `Vec` or nested data, 168,447 calls that returned and 3,376
that stopped with a fault. No allocation was left over. All 21 kinds of change were noticed.
The programs were the corpus above, 20 generated ones, three changed versions of each, and
the 30 packages given with `--core`. The compiler did not accept 371 further programs.

On 2027-01-01 the Makoto observer noticed all 21 kinds of change with 60 inputs for each
function. The interpreter and the emitted C agreed on two unchanged programs, with 159 calls
that returned and 5 faults. The corpus above has not been run again.

On 2026-12-24 the compiler before the repairs and this one gave 3,703 texts for 884 programs,
365 of them with heap types. 3,701 texts are equal. The other two differ in an exported method
name and in nothing else. The earlier version stopped at an internal error for 45 programs
that now get the source error `E0668`. It accepted one program that is now refused with
`E0668`: a write through `m[1]` whose right side removes the payload of `m[0]`. The rule does
not compare index values (ch. 01 §8.4), because with equal indices the write would reach a
removed payload. The run noticed a changed digit in each of the five kinds of text, and
refused four pairs of refusals that this rule does not explain.

On 2027-01-01 the Makoto observer compared this compiler with a copy whose grouped sums had
half their width. They gave 1,895 texts for 517 programs, and 133 of these programs were not
accepted. Exactly 22 texts differed, all in the width of a grouped sum. The run also noticed
the changed digit in each of the five kinds of text and refused the four pairs of refusals.

## Stored programs

[samples](samples) has the programs that the tests of the former Rust compiler
contained, one text file for each test source. A program stands between `r#"` and
`"#`, with one or more hashes. The searches name a program by its file and its
position, so an entry that is no program of its own stays as an empty one.

## Scope

A run that finds nothing says something about these programs only. The families
have no tasks, locks, host calls, allocation failures or linked packages, and they
use the native profile. The interpreter is the reference for execution and shares
the front end with the compiler, so a program that both read wrongly is not found.
Compiled programs run on macOS ARM64 only. Inline Rust is not covered.
