# Typed execution with nested loops and mutable loans

A [second private release](LoanNested.mkt) deliberately fails the
five-statement shape test of the [first counter](LOAN-COUNTER.md).
It sends the mutable array through `dispatch` before initialization,
runs a second loop inside the countdown, and either breaks out of the
inner loop after a further dispatch or continues the outer one. It
returns the input byte as a 16-bit count and performs the same exact
array update. The empty entry point, unreviewed local status and
S0 classification are unchanged.

## What the kernel checks

[Control.sound](LoanControlTotal.lean) applies to arbitrary types for
state, primitive blocks, replies and schedule choices. Its input is
[the local predicate](LoanControl.lean) on a structured body. It requires
defined primitive operations for every choice, Boolean branch and
loop tests, defined return slots, and an invariant with strictly
decreasing natural rank at every back edge. A jump to an outer loop
can leave an inner loop without decreasing its rank. A break consumes
the matching loop. Continuation of an outer loop must prove the
decrease there. Every satisfactory start terminates with a permitted
outcome at every sufficiently large recursion bound.

[The second semantics](LoanControlStack.lean) stores pending blocks
and loop restarts explicitly. It unwinds one frame per transition,
counting only loop frames when resolving jumps. [The simulation](LoanControlSimulation.lean)
maps every successful recursive computation into transitions from
any surrounding stack. For every reachable configuration of a checked
program it gives a path to the same answer and a successor unless
the configuration is already terminal.

[The Core reader](LoanControlCore.lean) checks statement forms and
jump depths. Head code is straight-line. Dispatch and step are the two
accepted call forms. A schedule supplies a permutation function per
primitive block, which can also distinguish the nested borrower and
the call site. The syntax bound only limits traversal of finite
source. The execution proof permits arbitrary nesting and loop counts.

[Local effects](LoanControlEffects.lean) state type and range requirements
and compute the successor frame. Reads require initialized scalar slots.
Ordinary writes cannot replace the input or the exclusive argument.
A step requires a positive byte and a full two-pair array, and the result
may replace the previous step's slot. The [typed obligations](LoanControlVC.lean)
use these effects without an execution premise. They derive the general
rules and preservation of slot zero. [The interface proof](LoanControlLayout.lean)
recovers both call plans independently of the enclosing control shape.
It checks the step helper's body, decodes the borrower graph, and relates
the new return and dispatch semantics to the earlier checked operations.

`Structured.from_bytes` quantifies over arbitrary Core bytes with a
successful projection, this interface and the local `Valid` proof.
It gives progress and a unique successful return for each schedule,
including every reachable prefix. It requires the specified graph and
callee layout. It does not require a match to the original scalar Count
procedure. [The first derivation](LoanControlDerive.lean) uses the
original seven locals. [The second](LoanControlNestedVC.lean) uses
nine locals and the original statement list of the nested release.
Its inner loop has no back edge, so its rank can be zero. The outer
invariant tracks the remaining count, the accumulated sum and the
final array contents for every initial row value.

[The rejection proofs](LoanControlReject.lean) cover overflow,
underflow, missing scalar, missing exclusive loan, protected writes,
absent destination, wrong width, non-Boolean guard, missing result,
escaping jump and a loop that repeats an unchanged true guard.

## Measured coverage

| Measurement | Original counter | Nested counter |
| --- | ---: | ---: |
| Core bytes | 17,510 | 19,581 |
| Ofuda bytes | 9,916 | 10,843 |
| Witness bytes | 7,242 | 8,283 |
| Verified obligations | 24 | 27 |
| Open obligations or assumptions | 0 | 0 |
| Real Rust interpreter steps | 1,622,357 | 3,156,478 |
| Satisfied runtime checks | 264,186 | 427,390 |
| Structured modules checked with Lean and leanchecker | 6 | 7 |
| Source-matched dependencies used in the recorded check | 426 | 432 |
| Theorem declarations audited in those modules | 139 | 106 |

Each production run verified an ordinary release and a locked rebuild
with identical artifacts, the cache disabled, and no Lean installation
on the tool path. Each rejected three source edits and a corrupted
witness. Each differential run checked all 256 arguments of `count`
and 255 of `step` with one array per argument. Both implementations
of structured control were evaluated on `count`. The comparisons include
all 14,308 output bytes per release and nine mutations per run. The
first [VM suite](LoanControlDifferential.lean) additionally exercises
six nested control examples, eight rejected syntax forms and four
execution or bound failures. [The second VM suite](LoanControlNestedVM.lean)
checks the dynamic schedule cursor as well as the array and returned value.

[The instrumented interpreter](LOAN-TRACE.md) traces the actual child
calls, returns and vacant roots in both releases. [Order independence](LOAN-ORDER.md)
covers every verified body using this interface. It proves equality
of the complete history, final frame, cursor and result under every
permitted permutation. It also compares all finite prefixes and every
evaluation bound.

The [nested receipt audit](loan_nested_sparse.py) reads all 27 files
and checks the first 16 transfers against their original borrower
formulas and observations. Lean replays the remaining 11 scalar files
on the observed signed matrices and confirms all 16 calls to the
embedded matrix interface, totaling 426 rows. The [Makoto reader](loan_cases/src/receipts.mkt) compares the observer’s
display profile `makoto-linear/3` separately from the canonical
`makoto-linear/4` evidence bytes. It reconstructs every selected row
as a sign and two unsigned limbs per coefficient. The proof of these 11
literal statements uses arithmetic in Lean independently. It retains
the original aggregate premises, including the conditional equalities
omitted by the direct reader. This distinguishes validity of the complete
claims from correctness of an arbitrary production translation.

[The later sparse replay](LOAN-SPARSE.md) directly connects 44 active
rows to scalar facts, supplies the four constant cases from the original
premises, and derives typed execution from the complete manifest.
Its binding, flow and sparse drivers use `--work` for fresh proofs.

## Reproduction

For a local check of the signed row conversion, replay and rejection
cases, run `sh formal/lean/audit/S1/loan_cases/check.sh`. This uses a
synthetic receipt independently of the archived proof closure.

Use the extracted `prior` and `packet` from [the counter guide](LOAN-COUNTER.md).
The following data checks need Python 3.12 and Kamotsu built from this checkout. For full rechecking replace
each `--archive` directory with `--out` and a fresh directory, and put
Lean 4.30.0 and leanchecker on the path. Repeated `--trusted DIR`
arguments enable incremental proofs with matching proof sources.

```sh
x=formal/lean/audit/S1
s="$packet/s1"
python3.12 -OBS "$x/loan_counter_final.py" --stage control --bundle "$prior/s1" \
  --combined "$s/combined" --trace "$s/rust.json" --archive "$s/control"
python3.12 -OBS "$x/loan_counter_final.py" --stage nested --bundle "$prior/s1" \
  --combined "$s/combined" --nested "$s/nested" \
  --trace "$s/nested-rust.json" --archive "$s/nested-proof"
python3.12 -OBS "$x/loan_nested_sparse.py" --stage claims --bundle "$prior/s1" \
  --nested "$s/nested" --observed "$s/nested-observed.json.gz" --archive "$s/nested-claims"
```

To regenerate the second release with the frozen tools and run Rust,
set `work` to a new directory and use the same compiler and observer as
the first release.

```sh
python3.12 -OB "$x/loan_counter_final.py" --stage nested --release --kamotsu "$compiler" \
  --observer "$observer" --nested "$work/nested" --trace "$work/nested-rust.json"
diff -qr "$work/nested" "$s/nested"
cmp "$work/nested-rust.json" "$s/nested-rust.json"
```

## Scope

These are semantic verification conditions with independently supplied
proofs. General correspondence between production Ukehi goals and these
conditions is still required. The reader covers scalar copies, zero
initialization, the two arithmetic tests and updates, recognized borrower
calls, branches, loops, jumps and returns. The functional interpretation
assumes validated declarations. It does not execute every Core contract
or model arbitrary moves, drops, host interactions or concurrency.
The comparisons to Rust are differential tests.
