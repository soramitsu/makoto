# Vectors, and loans from outside

[Slices](data_slice.md) keep their length. This packet adds `Vec`, whose length
changes, with the operations of the heap that need no allocation. It also lets the
function that is called from outside borrow its arguments.

## What the machine does

* A vector is a node with its elements, its capacity and the identity of its
  storage. The storage counts as one box. `Drop` of a vector retires the elements
  and the storage. A vector without capacity has no storage.
* A call of an intrinsic is one step (`serve` in
  [DataCallFrame](DataCallFrame.lean)). It lends the arguments like every call,
  applies `operate` of [DataCallHeap](DataCallHeap.lean) to their values, writes the
  exclusive ones back and stores the result. A shared argument has to stay the same.
* `operate` covers `VecNew`, `VecPush`, `VecPop`, `VecInsert`, `VecRemove`,
  `VecSwapRemove`, `VecTruncate`, `VecExtendFromSlice`, `VecReverse`,
  `VecCapacity`, `SliceSwap`, `MemReplace` and `MemSwap`. `operateHeap` proves that
  each does what [Heap](Heap.lean) says about lists. A clear of a vector is
  `VecTruncate` to the length 0.
* An operation whose precondition fails is ill-formed. The interpreter reports an
  internal error for it.
* The entry function may have parameters of all modes but `Ghost`. The values that
  it borrows are in its first slots. At the end each exclusive one is a complete
  value of its type, and each shared one is as before. Everything else is gone.

## Which facts stay

An array or slice keeps its length, so its checked indices stay. A checked index or
range of a vector holds only while the vector keeps its length. The entry has no
length then, and `St.clobber` in [DataStaticCheck](DataStaticCheck.lean) removes it
in the cases that follow.

* The vector, or a place around it, is written, dropped or lent exclusively. The
  name of the place may differ, if it can mean the same element.
* A range of vectors is lent exclusively. It may hold the vector.

A loan of a vector to a slice parameter keeps the length of the vector and removes
the facts about everything below it. A new check of the same index does not bring an
old one back, because an entry belongs to one local.

The validator had three defects here, which are repaired. Each has a refused
program with an ill-formed run.

| Before the repair | Refused program | Its ill-formed run |
| --- | --- | --- |
| only a place with the same spelling lost its facts | `nest another` | `nestInvalid` |
| a range of vectors that was lent kept their lengths | `nest ranged` | `nestInvalid` |
| a later check of the same vector made every older index valid | `held (rechecked 3)` | `revivedInvalid` |

## The obligation

A run needs two things at every call that it reaches. `Sound` in
[DataCallStep](DataCallStep.lean) and [DataCallPlaces](DataCallPlaces.lean) has both.

* `Disjoint` is the claim of [data_slice](data_slice.md).
* `Asks` says that the precondition of the operation holds for the values that the
  arguments lend. Ukehi emits a goal of the class `precondition` for each clause of
  the published record. `published` in [DataCallAsk](DataCallAsk.lean) proves that
  these clauses are enough, for the records of
  [HeapRecords](HeapRecords.lean) and arguments of the declared types.

Both are premises of the theorems. Nothing here proves them for a program.

`VecPop`, `VecInsert`, `VecSwapRemove`, `VecTruncate`, `VecReverse` and `MemSwap`
have no published contract. Ukehi refuses a program with one of them (`U0007`), so it
cannot be released. The machine and the checker cover them nevertheless.

## Theorems

The names of the main results have not changed. They now cover vectors, operations
and entry functions that borrow. They use at most `propext`, `Classical.choice` and
`Quot.sound`.

* `placesFromBytesAt` in [DataCallBytes](DataCallBytes.lean): let `decodeAt k bytes =
  some p` and `accepts places p = true`. An entry function with `Admissible`
  arguments returns with `Ensures` and `Lengths`, or stops with one of the six
  language faults or a spent budget, if each call that the run reaches satisfies
  `Sound`.
* `sureFromBytesAt`: the same without a proof obligation, for programs whose loans
  never need one and whose operations have no precondition.
* `Ensures` in [DataCallRun](DataCallRun.lean): the result is a complete value of the
  return type, each exclusive argument is a complete value of its type, each shared
  argument is unchanged, and each identity of the other arguments is in the result, in
  an exclusive argument or retired, exactly once.
* `Lengths` in [DataCallSafe](DataCallSafe.lean): a slice that is lent exclusively
  from outside keeps its number of elements.

[The call-context rule](DataCallContexts.lean) derives `Sound` along
every running path. Each `Point.Valid` checks the caller and target,
regenerates every loan row, proves the rows under the symbolic facts
and checks any [published heap clauses](DataCallClauses.lean) on the
values actually lent. The invariant `Tracks` must hold on entry,
identify each call by site and arguments, and survive each running step.
It must also supply initialized indices. The symbolic store alone
permits a hole to agree with an arbitrary term.

[The two-loan program](DataCallGenericRun.lean) passes two different
elements of one mutable byte slice to `MemSwap`. The general proof
assumes only that the length fits in 64 bits and the two positions
are distinct and in range. It identifies the bytes at both positions
and preserves every other byte. With depth at least one, four steps
and four units of driver fuel suffice. Every smaller allowance gives
`limit`. This is constructed Core. The published intrinsic list omits
`MemSwap`.

[The single-loan program](DataCallGenericSlice.lean) instead lends
one whole slice to `SliceSwap`. It proves both published bounds on
the actual arguments. Equal indices are valid here. Both programs
use the byte decoder and establish their own call invariants.
[The Windows audit](real_goals.md#windows-call-obligations-and-function-graphs)
checks these results along with malformed calls and heap clauses.

[The guarded vector caller](DataCallCapacityRun.lean) reads the
capacity, checks the current length and pushes one byte only when it
fits. The caller establishes its own invariant and uses the published
records for both calls. The full branch takes five ticks, including
at capacity zero. The successful push takes six and retains the
original identity and capacity. [The limits proof](DataCallCapacityLimits.lean)
covers zero depth and every shortage of steps or fuel.

[DataVecInstance](DataVecInstance.lean) and [DataEntryInstance](DataEntryInstance.lean)
have programs for every premise. The kernel evaluates their runs.

* `growRuns` compares the length with the capacity before it pushes, so its
  obligation is proved. `fullInvalid` is the same push without the comparison. The
  checker accepts it, the obligation is false and the run is ill-formed.
* `visitedRuns` lends a vector as a slice and keeps its checked index. It is safe for
  all arguments.
* `turnedRuns` exchanges two options from outside, and `shrinkRuns` shortens a vector
  and refills an element of a slice. Both are safe for all arguments.

| Refused program | Its ill-formed run |
| --- | --- |
| a vector that is not dropped, also an empty one | `leakInvalid` |
| an index that was checked before an assignment, an operation or a call changed the length | `staleInvalid` |
| an exclusive argument that is empty at the return, or a shared one that is dropped | `turnedInvalid` |
| a slice from outside with a missing element at the return | `shrinkInvalid` |

## What is tested

[The generator](../../../native/raw_runs/generate/gen_vec.mkt) has
[69 directed programs](../../../native/raw_runs/generate/gen_vec_case.mkt). Among them are ten ways to
change a vector after a check of its index, each followed by a read, a write and a
loan. The generator writes functions that push, remove, insert, exchange and drop
elements, lend vectors and parts of vectors, branch and loop. Half of the generated
entry functions borrow from outside. The comparison is the one of
[data_loan](data_loan.md), with the final values of exclusive arguments and the
preconditions of every operation. Each published operation of a program has to be the
record of [HeapRecords](HeapRecords.lean).

The corpus has 309 groups with 901 functions. Rust accepts 242 groups, and the
checker accepts the same functions as Rust in every group. Of the 2342 runs of
accepted programs, 2282 are well formed and agree with Rust in value, fault,
site and steps. The other 60 are ill-formed after a call whose obligation does
not hold. Of the 979 runs of refused programs, 463 are ill-formed. Ukehi emits
247 goals for the calls of 56 accepted programs and refuses 57 others with
`U0007`, because they use an operation without a published contract. They are
exactly the obligations of the checker, in the same order.

These comparisons are finite tests. They do not prove anything about the Rust
validator, the interpreter or Ukehi.

## Controls

* Twelve changes to a definition or a statement must fail at a named theorem.
* Six changes to the Makoto validator make it accept directed programs with an
  ill-formed run. Three of them bring one of the repaired defects back. The others keep
  a length after an exclusive loan, return an exclusive argument that is not whole, and
  drop a shared argument.
* A changed answer, a changed final value of an exclusive argument, a weaker
  precondition of a push and a missing goal must be rejected.

## Not covered

* Allocation: `VecTryReserve`, `BoxTryNew`, `SharedTryNew`, and `SharedClone`
* `Shared`, `Mutex`, `Atomic`, tasks, and the environment
* `Arg::Const` and `Arg::Scratch`
* The proof of a `disjoint` or `precondition` goal, and the step from it to the premise
* The validator, interpreter, Ukehi and compiler
* Termination

The validator rejects a `VecTruncate` record with a linear element
type (`E0925`). This agrees with the Lean call checker and the front end's
restriction on vector elements (`E0666`). The validator also rejects
`BoxTryNew` and `SharedTryNew` with a linear payload because allocation
refusal drops the input. [The regression](../../../../toolchain/validate/cases/profile_02.txt)
covers nested types, task handles, Copy values and affine values.
Ukehi still lacks a published `VecTruncate` contract.

## Reproduction

Use Kamotsu built from this checkout. The [Makoto driver](data_cases/src/main.mkt)
selects the comparison plan and generates the changes to the Lean proofs,
[Makoto validator](../../../../toolchain/validate/val_body.mkt) and recorded
observations. A fresh replay needs Lean 4.30.0 and `leanchecker` on the path,
and builds the generator with `makoto-seed` from the directory `MAKOTO_TOOLS`, by
default `target/toolchain`.

```sh
cd formal/lean/audit/S1
sh data_call.sh --family vectors --work /path/to/new/folder --jobs 1
sh data_call.sh --family vectors --archive /path/to/new/folder
```

The [native replay](../../../native/raw_runs/src/packets.mkt) checks
the original logs and constructs the complete report. The digests of the
generator, the interpreter and the validator stand beside the report.
`--archive` accepts only the report with SHA-256
`4fa0377bde270367d12dea0a1c2322f1e5a7352849a8d2fa724caadb9e2a1b8f`.

A Rust generator wrote these programs first. Its report on the proofs of
`99ee3e40` with the plan of `64e4720f` has SHA-256
`27a345a526bf002082f4b322d36028586682f162dd18f802e0e42cebe45e4618`
and contains a digest of each generated file. On 2027-01-01 the files of the
Makoto generator gave the same report. That comparison took over the lines on
the rejected proofs, which were not run again, and did not run `leanchecker`.
[generated.txt](../../../native/raw_runs/generated.txt) keeps digests of these
files and of those of each changed validator. This command writes them anew and
compares them without Lean:

```sh
sh data_call.sh --family vectors --generated /path/to/new/folder
```

`--work` makes the same comparison before Lean starts. An archive stays valid
when the generator, the interpreter or the validator changes later. `--archive`
then names the changed files on standard error and refers to the command above.

`--work` replays all modules, also those of the earlier packets, and runs the
comparisons and all controls. `--archive` needs no Lean.
