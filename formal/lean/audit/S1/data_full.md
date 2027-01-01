# Every ordinary value operation in Core

The earlier [data interpreter](RAW-DATA.md) evaluates addition,
subtraction, multiplication, comparisons, arrays, ordinary structs and
unboxing. This extension evaluates every `Rvalue` and every statement
whose effect stays inside one frame. It has its own value type, with
`Option`, enum variants and exact fault classes, and it runs on the
unchanged [control machine](RAW-SEMANTICS.md).

A successful run of the old interpreter is a successful run of the new
one with the same trace, stores and result
([entryAgrees](DataFullAgree.lean)). An existing symbolic rule for the
old interpreter therefore gives a successful new run
([carries](DataFullAgree.lean)).

## What is proved

All theorems quantify over arbitrary operands. Those about numbers also
quantify over the width and signedness. Core's eleven integer types are
instances.

* [DataFullNumber](DataFullNumber.lean) defines the arithmetic on
  mathematical integers. `residue` characterizes the wrapped result as the
  only representable integer congruent to the exact one modulo 2^w.
* [DataFullArith](DataFullArith.lean) proves in `faults` that each fault
  class occurs exactly under its stated condition. A checked left shift
  reports its count before its product. `arithFits`, `complementFits` and
  `convertFits` keep every successful result in range. `convertOk` and
  `convertError` say that a checked cast succeeds exactly when the value fits.
* [DataFullWords](DataFullWords.lean) proves in `machineBits` that every
  successful operator equals the `BitVec` operation at that width.
  `wrappingResidue`, `division`, `floorQuotient` and `lossless` state the
  corresponding facts about integers.
* [DataFullStore](DataFullStore.lean) and [DataFullOps](DataFullOps.lean)
  define places, operands, statements and pattern bindings. A place may end in
  a range `l[i..j]`, which names a row of elements (`Row`, `rowAt`). `take` moves
  a value or a row out and leaves holes, and `give` puts it back.
* [DataFullFaults](DataFullFaults.lean) lifts the exact fault conditions to
  complete statements in `performBreaks`. Its left side ranges over every
  class except `invalid`, which marks a program or state outside the model.
* [DataFullRange](DataFullRange.lean) proves that every statement keeps the
  integers in the store representable. `delivered` places each payload in
  its own local and leaves the other locals alone.
* [DataFullConserve](DataFullConserve.lean) proves `lawful`. Every successful
  effect conserves the multiset of retired, live and returned box
  identities. This includes boxes inside `Some`, variants, arrays, linear
  structs and pattern bindings. `picked` proves that `Switch` takes the
  first accepting arm.
* [DataFullSwitch](DataFullSwitch.lean) follows that choice into the control
  machine. `entered` proves that the body of the chosen arm runs next.
* [DataFullDrive](DataFullDrive.lean) and [DataFullRule](DataFullRule.lean)
  contain the driver, trace theorem and invariant rule once, for any
  primitive interpreter that satisfies `Lawful`. `simulates` relates the
  program counter and suffix machines for all outcomes.
* [DataFullRun.sound](DataFullRun.lean) starts with bytes, a function index
  and arguments. A successful answer identifies the unique canonical
  program. Every argument box is returned or retired exactly once.
  `reached` and `refused` give the same conservation at every earlier
  store, including the store at which a run is rejected.
* [DataFullInstance](DataFullInstance.lean) contains two complete symbolic
  programs. `allParcels` takes the second of two boxes out of an enum, for all
  names and contents. `allShifts` gives the exact outcome of a checked
  shift for all operands.

`computeSound` and `performSound` assume that literal array lengths are
below 2^64 and variant numbers below 2^32. The field types of the interpreter in Rust ensured the
bound for repeat counts and variant numbers. An array literal stores a list of
operands, so its bound follows from the size of memory. The Lean syntax uses
unbounded numbers.

The proofs use at most `propext`, `Classical.choice` and `Quot.sound`.

## What is tested

The [observer](../../../native/raw_runs/observe/run_full.mkt) builds the [programs](../../../native/raw_runs/observe/full.txt),
validates them and runs the unmodified interpreter. [DataFullVM](DataFullVM.lean)
decodes the same Core bytes and compares the returned value or fault class,
the fault site and the step count.

* All twenty binary operators, negation, complement and constants run for
  each integer type they accept. Operands include both ends of the type,
  their neighbours, small values and a fixed pseudorandom sample. Shift
  counts include 0, w-1, w and 2^32-1.
* Checked and wrapping casts run for all 121 pairs of integer types.
* Boxes move through `Option`, enums, payload places, arrays, structs, a
  linear struct, a refinement, nested switches and loops.
* Three functions with loops run in total. Two of them also run under
  explicit step limits, which exercise exhaustion at different statements.

Returned boxes carry distinct payloads, so an exchange of two boxes changes
the result. Lean also checks that the retired and returned names are exactly
the argument names.

The [Makoto scalar checker](../../../native/raw_runs/src/arithmetic.mkt)
recomputes all 37,288 scalar rows with mathematical integers. It takes the
operation and cast widths from Core and compares the returned tag and
value or the fault and its exact site. It uses neither interpreter.

Programs refused by the validator are recorded with their diagnostic codes.
Lean's answer for them is printed for information. They never count as
agreement. Several of them succeed in Lean, because this interpreter does
not repeat the validator's static checks.

These comparisons are finite tests. They do not prove that the interpreter
implements the Lean definitions.

## Controls

Twenty-one changes to the Lean definitions must fail at a named theorem. They
include a shift bound, division of the smallest integer by -1, a wrapping
cast, a lost box, a copied box, a box retired twice, the wrong arm and
exchanged arm bodies, a reversed range and a row that is taken but kept. Every module before the named theorem must still
compile, and every error must lie inside that theorem.

Six changes to the interpreter must fail the comparison. A seventh
control exchanges two arm bodies in recorded Core. For every recorded run the
comparison also rejects a changed answer and a changed step count, except
that a step-limit result has no answer to change.

## Not covered

* Calls, intrinsics, loans and reference parameters. [data_call](data_call.md)
  and [data_loan](data_loan.md) add them.
* Contracts and ghost locals. A ghost statement has no effect here, as in the
  interpreter when it does not check contracts. Only the [static harness](data_static.md) runs one, `Assert`.
* `Vec`, `Shared`, box allocation, byte strings and other heap operations
* `Spawn`, `WithLock`, atomics, tasks and scheduling
* Console input, output and other host effects
* Static preservation. No theorem says that a program accepted by the
  validator never reaches `invalid`.
* The interpreter, validator and compiler themselves

A reached operation from the first four groups is rejected as `invalid`. It
cannot produce a successful answer.

## Reproduction

Build Kamotsu and `makoto-seed` from this checkout. `KAMOTSU` names the first,
`MAKOTO_TOOLS` the directory of the second (`target/toolchain`). A fresh run also needs Lean 4.30.0
and `leanchecker` on the path.

```sh
audit=formal/lean/audit/S1/data_full.sh
work=$(mktemp -d)
sh "$audit" --work "$work/full" --jobs 2
sh "$audit" --archive "$work/full"
```

`--work` builds the [observer](../../../native/raw_runs/observe/run_full.mkt) from the modules of the
interpreter and the validator, runs the [97 programs](../../../native/raw_runs/observe/full.txt), checks 35 Lean
modules and their assumptions, compares the executions and runs every
control. `--archive` uses Makoto alone to check sources, observations,
scalar arithmetic, totals and the report digest. It reads the proof
and mutation logs from that report.

| Record | Report SHA-256 |
| --- | --- |
| Interpreter in Makoto | `30332a0377ef4dbe8732e612a0cc91566b24f559ee8127219c52fa7b140161b7` |
| December 23, in Rust | `8938dca50b7c307f9efd9844e13429ebb79bdf5a85010a2d4802f2635ebc4509` |
| December 25 snapshot, in Rust | `dabb8c10235ccf4f8b0643ed3c3eb214866e3863f7ff78522ee03273f872cafb` |

The reader accepts only the first digest. It covers everything in
the report except the digests of the observer's own modules. The sources of
the snapshot, including the observer in Rust, are in Git revision `7013f4fc`. The
numbers of programs, runs, steps, scalar rows and rejected changes are the
ones published for the former records. The new observations and Lean messages
give exactly the digest of the snapshot when the report has the old form, the
source digests and the 1,587 audited theorems of that revision, and
the list of source files that the [control report](RAW-SEMANTICS.md) describes.
