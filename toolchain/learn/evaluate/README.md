# Evaluate saved functions

Run [the bootstrap](../../README.md#start-without-rust) from the
repository root. The [general learner](../general/learn.sh) opens a
library with `--evaluate` directly after the directory name. The
[standalone command](evaluate.sh) takes the same arguments without
`--evaluate`. It needs the self-hosted tools and a C11 compiler.

```sh
work=$(mktemp -d)
sh toolchain/learn/general/learn.sh examples/learn-general \
    --item calibration::corrected --as calibration::preview \
    --max-error 1 --compare --out "$work/sensor"

sh toolchain/learn/general/learn.sh "$work/sensor" --evaluate \
    --item calibration::preview --input 100

printf '%s\n' '[[0],[100],[255]]' > "$work/rows.json"
sh toolchain/learn/evaluate/evaluate.sh examples/learn-general \
    --item calibration::corrected --as calibration::preview \
    --model "$work/sensor" --inputs "$work/rows.json" \
    --max-error 1 --message-format json --package-review
```

The first measurement returns 210. The comparison gives signed errors
of 0, 1 and 0. Omit `--model` to read both functions from one package.
Each function must have the same sequence of scalar input and output
types. The surrounding records or arrays can differ.

## What runs

1. The launcher locks each package once and checks its source before
   adding a call. The [linker](link.mkt) accepts the empty library entry
   point, inserts the call inside the selected module and keeps the
   companion specifications. It can call private definitions. It reads
   the locked source anew on each invocation and ignores training reports.
2. [Admission](../big/admission.mkt) follows statically resolved calls,
   including untaken branches. It rejects tests, effects, partial
   definitions, mutual recursion and unsupported calls. It visits up
   to 256 functions with at most 64 active definitions. A saved call
   can use dynamic exclusive ranges and `while` loops with a checked
   `decreases` clause. Direct recursion requires integer inputs and
   result, with one unsigned argument as the decreasing measure.
3. The [input reader](rows.mkt) validates all rows before calling a
   function. Supply a JSON value or flat array with `--input`. Use
   `--inputs` for a JSON array of 1 to 65,536 distinct rows in a regular
   file, up to 16 MiB. Symbolic links are refused. Duplicate detection
   compares typed values, so `1` and `["01"]` count as the same row.
4. The [checked runner](runner.mkt) reads normalized decimal values as
   data. It combines 18-digit input groups in pairs and converts output
   words to decimal with integer arithmetic. The pinned compiler
   checks ordinary packages. Packages declaring
   named decimal `BigInt` or `BigUint` constants can use a separate
   [checked compiler](../../maintainer/learner-examples/README.md#named-wide-integer-constants)
   built on demand. Each generated call uses the same checker as the
   corresponding source. A [private compiler](meter/README.md) then
   instruments that same program. Each function gets up to 10,000,000
   execution steps and 2,000 active calls per row, including the
   selected function. The counters reset between rows. A precondition,
   postcondition, assertion or invariant gets a separate budget of
   2,000,000 specification steps and 1,000 nested specification calls.
5. The [reporter](report.mkt) reads rows in order and computes the signed
   difference (learned minus original) and its magnitude per coordinate.
   A row is exact when every output agrees. Maximum and total use absolute errors
   over individual coordinates. A missed `--max-error` prints the
   complete report and exits with status 1. Invalid options exit with
   status 2. Invalid data, unsupported functions and failed checks
   produce no report.

Another operand or quantifier binding can settle a partially known
condition. A false entry precondition identifies the zero-based row and
takes priority over an unknown one. Otherwise the error identifies the
first entry clause that remains unknown, such as
`limits::one_more#entry.precondition.2`. A failed
runtime check or exhausted budget identifies the function and typed
input values. For straight-line assertions and postconditions the
[diagnostic](failure.mkt) can also give a check identifier. Other
traps can have only the function and row. The evaluator withholds
results for an undecidable check, including a check inside the function.
Counts can differ from the interpreter on complex expressions. See the
[tested cases and limits](meter/README.md#coverage).

Inputs and results each have 1 to 256 coordinates. Supported scalar
types are `bool`, signed and unsigned 8-, 16-, 32-, 64- and 128-bit
integers, `usize`, `BigInt` and `BigUint`. Fixed arrays and local
`Copy` records flatten in element and declaration order. The checked
compiler must support the shape, including any shared borrow. Input
integers can be exact JSON integers or decimal strings of up to 65,536
characters including the sign. Boolean coordinates also accept 0 and 1.
Keep quoted decimal strings when a JSON client could round large values.

The default format is human readable. `--message-format json` emits
`makoto-evaluate/1` with JSON booleans, decimal strings for integer
coordinates and errors, and the source lock digest for each item.
Add [`--package-review`](../review/README.md) to include the source
inventory digest and candidate specification review digest for each
library. In this example training changes the source digest but keeps
the review digest because the contract for `preview` stays the same.
The evaluator measures only the supplied calls. It does not replay
proof evidence or authorize a release.

## Checks

To reuse the private compiler and helpers across measurements, build
them once into a fresh workspace. Rebuild them after changing their
sources. Set `MAKOTO_TOOLS` to use another directory of bootstrapped
tools. Set `SANITIZE=1` before building and running to exercise the
helpers and generated runners with address and undefined behavior checks.

```sh
work=$(mktemp -d)
export EVALUATE_PARTS="$work/parts" LEARN_CONSTANT_TOOLS="$work/constants"
export LEARN_REVIEW_TOOL="$work/review"
sh toolchain/maintainer/learner-examples/build.sh target/toolchain/makoto-seed "$LEARN_CONSTANT_TOOLS" check constants
sh toolchain/learn/evaluate/build.sh target/toolchain/makoto-seed "$EVALUATE_PARTS"
sh toolchain/learn/review/build.sh target/toolchain/makoto-seed "$LEARN_REVIEW_TOOL"
sh toolchain/learn/review/check.sh target/toolchain
sh toolchain/learn/evaluate/rows-check.sh target/toolchain
sh toolchain/learn/evaluate/report-check.sh target/toolchain
sh toolchain/learn/evaluate/failure-check.sh target/toolchain
sh toolchain/learn/evaluate/meter/check.sh target/toolchain
sh toolchain/learn/evaluate/check.sh target/toolchain
sh toolchain/learn/evaluate/saved-check.sh target/toolchain
unset EVALUATE_PARTS LEARN_CONSTANT_TOOLS LEARN_REVIEW_TOOL
```

The row, report and failure checks build with both compilers. They cover
every signed byte pair, 256-coordinate rows, 65,537-digit errors and
malformed failure records. The meter check compares values against the
unmodified checked compiler and checks independently counted execution
steps, specification steps and peak specification call depth. The
command checks cover type and input errors, failed contracts, independent
source locks and missed error budgets. The final check learns two new
packages, evaluates them in separate processes and checks the
[wide example](../../../examples/learn-bigint/README.md) against
independently computed values.
