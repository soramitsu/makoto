# Slices and ranges

[Loans](data_loan.md) of checked places give each argument one part of a local.
This packet lends rows of elements: an array as a slice, a range of an array or
slice, and a slice again. The definitions are those of the earlier packets. New
here are the programs, the comparison and the theorems for package bytes of any
size.

## What the machine does

* A parameter of type `&[T]` or `&mut [T]` holds the row that was lent, as a
  value of its own. It has no other home, because no local, field or element may
  have a slice type (`flat` in [DataStaticCheck](DataStaticCheck.lean)).
* `RangeCheck` evaluates its two bounds, then the length, and stops with `bounds`
  unless `0 ≤ lo ≤ hi ≤ len`. It records both ends together with the place and
  the length. A range `l[a..b]` needs both records (`rowAt` in
  [DataFullStore](DataFullStore.lean)). Rust does not test them in a run. The
  machine is stricter and calls such a run ill-formed.
* An exclusive loan of a row moves the elements out and leaves a hole for each.
  The array around them stays, so its length and its other elements can be used by
  another argument. The write-back needs a row of the same length.
* `Len`, `BoundsCheck` and `RangeCheck` accept a range as their place. No place
  continues below a range, so an index that was checked against one has no use.

## Which facts stay

The validator remembers which indices, ranges and variants were checked.

* The length of an array or of a slice never changes, so a checked index and a
  checked range stay valid after every loan and every call. `Fixed` and `Sized` in
  [DataCallStep](DataCallStep.lean) prove it for a slice: its number of elements is
  the same at every statement of its function, and at the return.
* A checked variant of an element ends when an element of the same row is
  written, dropped or lent for itself, under any name. A range counts as all
  elements of its array.
* A dropped element has to be filled before the row, or a range of it, is lent, and
  before a function returns its exclusive slice.

## Two loans of one array

At the first projection where two paths differ, the names may still mean the same
elements. Ukehi emits a goal of the class `disjoint`, and `duties` in
[DataCallZone](DataCallZone.lean) has the same claims in the same order.

| Paths | Claim | Meaning |
| --- | --- | --- |
| `Index i`, `Index j` | `.differ i j` | `i ≠ j` |
| `Index i`, `Range lo hi`, in either order | `.outside i lo hi` | `i < lo ∨ hi ≤ i` |
| `Range a b`, `Range c d` | `.between a b c d` | `a = b ∨ c = d ∨ b ≤ c ∨ d ≤ a` |
| the same range twice, or a range and its whole array | refused | |

`Disjoint` says that all claims hold in the store before the call. It is a premise
of the theorem for every call that a run reaches, and nothing here proves it.

## Theorems

[DataCallBytes](DataCallBytes.lean) states the results for package bytes. The
reader of JSON has a fuel, which was fixed to 256 before and refused a list of
about 250 entries. Now it is a parameter `k`. [DataBytes](DataBytes.lean) proves
that two amounts of fuel never give two programs.

* `placesFromBytesAt`: let `decodeAt k bytes = some p` and `accepts places p =
  true`. An entry function with value parameters and `Admissible` arguments
  returns with `Ensures`, or stops with one of the six language faults or a spent
  budget, if each call that the run reaches satisfies `Disjoint`.
* `sureFromBytesAt`: the same without a proof obligation, for programs whose
  loans never need one.
* `fromBytesAt`, `valuesFromBytesAt` and `soundAt`: the other results of
  [data_call](data_call.md) for every fuel.

They use at most `propext`, `Classical.choice` and `Quot.sound`.

[DataSliceInstance](DataSliceInstance.lean) has programs for every premise and
every rule. The kernel evaluates their runs.

* `wholeRuns` is safe for every array of three options and every index.
  `wholeReturns` and `rangeReturns` show that a write through a slice reaches the
  caller. `rangeStops` has the three ways to miss the bounds.
* `rangesRun` and `besideRuns`: two ranges, and a range beside an index. The
  obligation is proved. `rangesMeet` adds ranges that touch and an empty range.
* `rangesInvalid`: the same accepted programs with a common element. The claims
  are false and the runs are ill-formed, so the premise cannot be left out.

| Refused program | Its ill-formed run |
| --- | --- |
| a range without a check, or with its ends exchanged | `uncheckedInvalid` |
| an index checked against another slice | `otherInvalid` |
| a variant that was checked before a loan of the slice | `staleInvalid` |
| an element that is missing at the return | `dropsInvalid` |
| one range twice, or a range beside its whole array | `sameInvalid` |

## What is tested

[The generator](../../../native/raw_runs/generate/gen_slice.mkt) has
[38 directed programs](../../../native/raw_runs/generate/gen_slice_case.mkt) and
seeded functions that check indices and ranges, read, write and drop elements,
lend parts of parts, branch and loop. It sometimes uses an unchecked name, a name of another
container, a stale fact or two loans of one part. The comparison is the one of
[data_loan](data_loan.md): verdicts for each function, runs, step counts and the
obligations of every call.

The corpus has 338 groups with 991 functions. Rust accepts 256 groups, and the
checker accepts the same functions as Rust in every group. Of the 2592 runs of
accepted programs, 2389 are well formed and agree with Rust in value, fault,
site and steps. The other 203 are ill-formed after a call whose obligation does
not hold. Of the 894 runs of refused programs, 301 are ill-formed. Ukehi emits
98 goals for the calls of 113 accepted programs and refuses 1 other. They are
exactly the obligations of the checker, in the same order.

`case_slice_measured` checks an index and a range against a range. The validator
accepts it, and Ukehi refuses it with `U0002` and says that the validator should
have refused it. A release is not possible, so nothing unsound follows.

These comparisons are finite tests. They do not prove anything about the Rust
validator, the interpreter or Ukehi.

## Controls

* Seven changes to a definition or a program must fail at a named theorem. The
  packets of the modules have more, among them a range without its check, a
  reversed range, a row that stays with the caller and a slice in a local.
* Six changes to the Makoto validator make it accept directed programs with an
  ill-formed run. The comparison must report each of them. The changes forget
  the check of a range, use an index of another slice, allow one range twice, keep
  variant facts after a loan, lend a row with a dropped element, and return a
  slice that is not whole.
* A changed answer, a changed bound of a range, a missing goal and a goal with its
  ranges exchanged must be rejected.

## Not covered

* `Vec`, whose length changes
* Loans that enter from outside. The entry function has value parameters.
* `Arg::Const` and `Arg::Scratch`
* The proof of a `disjoint` goal, and the step from it to the premise
* Intrinsics, heap operations, tasks and ghost code other than `Assert`
* The validator, interpreter, Ukehi and compiler
* Termination

## Reproduction

Use Kamotsu built from this checkout. The [Makoto driver](data_cases/src/main.mkt)
selects the comparison plan and generates the changes to the Lean proofs,
[Makoto validator](../../../../toolchain/validate/val_body.mkt) and recorded
observations. A fresh replay needs Lean 4.30.0 and `leanchecker` on the path,
and builds the generator with `makoto-seed` from the directory `MAKOTO_TOOLS`, by
default `target/toolchain`.

```sh
cd formal/lean/audit/S1
sh data_call.sh --family slices --work /path/to/new/folder --jobs 1
sh data_call.sh --family slices --archive /path/to/new/folder
```

The [native replay](../../../native/raw_runs/src/packets.mkt) checks
the original logs and constructs the complete report. The digests of the
generator, the interpreter and the validator stand beside the report.
`--archive` accepts only the report with SHA-256
`d835776fdcc60f63c65cf326f0f94a1e053e2a36a164ff448fb40a64480d896f`.

A Rust generator wrote these programs first. Its report on the proofs of
`99ee3e40` with the plan of `64e4720f` has SHA-256
`651a825d6fbe21926a89e9ef1f57bd97b369896ca620a0ff1c4d482108207b80`
and contains a digest of each generated file. On 2027-01-01 the files of the
Makoto generator gave the same report. That comparison took over the lines on
the rejected proofs, which were not run again, and did not run `leanchecker`.
[generated.txt](../../../native/raw_runs/generated.txt) keeps digests of these
files and of those of each changed validator. This command writes them anew and
compares them without Lean:

```sh
sh data_call.sh --family slices --generated /path/to/new/folder
```

`--work` makes the same comparison before Lean starts. An archive stays valid
when the generator, the interpreter or the validator changes later. `--archive`
then names the changed files on standard error and refers to the command above.

`--work` replays all modules, also those of the earlier packets, and runs the
comparisons and all controls. `--archive` needs no Lean.
