# Calls with loans

[Calls](data_call.md) with value arguments use a stack of stores. This packet
adds shared and exclusive loans of whole locals and of checked places. The
machine is the one of [DataCallFrame](DataCallFrame.lean). New are a rule for
arguments and its proof in [DataCallPlaces](DataCallPlaces.lean). Which paths of
two loans are apart is in [DataCallZone](DataCallZone.lean). The definitions also
cover slices and ranges, which have [their own packet](data_slice.md).

## What a loan does

The machine follows `bind` and the write-back of `complete` in
`toolchain/interp/int_exec.mkt`.

* `Arg::Shared` lends the value at a place. The callee can read it and cannot
  move or change it. The box identities still belong to the caller. The
  interpreter shares a whole local and copies the value of a projected place.
  Core cannot tell the difference, because neither side can change the value
  during the call.
* `Arg::Mut` moves the value into the parameter and leaves a hole. When the
  callee returns, its final value is written to the same place. The interpreter
  copies the value of a projected place and leaves the old one. The machine is
  stricter here: another argument that uses the place finds a hole.
* The write-back reads the index locals of a place again, as the interpreter
  does. The index of a checked place is an immutable temporary, so it cannot
  have changed.
* Loans are written back from left to right, before the result is stored.

## Two loans of one array

`l[i]` and `l[j]` are different places if `i ≠ j`. Core does not decide this.
Ukehi emits a goal of the class `disjoint` for it, in `disjoint` of
`toolchain/obligations/ob_call.mkt`. For each pair of loans of one local with an
exclusive one it looks at the first projection where the paths differ.

| First difference | Ukehi | Here |
| --- | --- | --- |
| `Index i` and `Index j` | `i ≠ j` | `.differ i j ∈ duties args` |
| two fields or two variants | nothing | nothing |
| none, one path contains the other | refused | refused by `settled` |
| an `Index` or `Range` and a `Range` | bounds of both | `.outside`, `.between` |

`Disjoint s args` says that every claim in `duties args` holds. The claim
`.differ i j` says `s.nat i ≠ s.nat j`.
It mentions only the store before the call. It is a premise of the theorem for
each call that a run reaches:

`side : ∀ c m, Begins p fid args b f c m → Obliged (fun _ _ _ s args => Disjoint s args) p f b c (boot fid m b)`

Nothing here proves it. A Ukehi goal also has hypotheses about the path and the
contracts, and this packet does not prove that these hold in the reached store.

## Theorems

`placesWithLend` and `sureWithLend` now take a flag for shared byte
constants. The existing rules `places` and `sure` keep it disabled.
The host stack enables it for calls that can mix byte constants with
exclusive loans. A constant must be a checked byte array passed to a
shared byte slice. It adds no caller location to the loans restored on
return.

* `placesLend`: the rule `places` is lawful with the obligation `Disjoint`.
* `placesFromBytes`: for package bytes that decode to `p` with
  `accepts places p = true`, an entry function with value parameters,
  `Admissible` arguments and the premise `side`, a run returns with `Ensures`,
  or stops with one of the six language faults or a spent budget. It never
  reaches `invalid`.
* `sureFromBytes`: the same without `side`, for the rule `sure`. This rule
  accepts loans of whole locals and all other loans whose separation needs no
  index, so nothing is left to prove.

`neverInvalid`, `progress`, `outcome` and `decided` of
[DataCallSafe](DataCallSafe.lean) apply to both rules. Conservation of boxes is
`lawful`, `reached` and `sound` of the earlier packet and needs neither the
checker nor `Disjoint`. The theorems use at most `propext`, `Classical.choice`
and `Quot.sound`.

[DataLoanInstance](DataLoanInstance.lean) has programs for every premise.

* `emptiedRuns` and `emptiedReturns`: a callee takes a box out of an exclusive
  loan and leaves `None`. All premises of `sure` hold and the run returns.
* `staleInvalid`: a callee ends the variant that the caller had checked, and the
  caller then reads the payload. The run reaches `invalid`. `staleRefused`
  proves that the checker refuses the program.
* `twiceInvalid` and `twiceRefused`: one local for two exclusive loans.
* `pairRuns`: `l[0]` and `l[1]` are lent together. The obligation is proved and
  the program is safe, for all contents. [DataCallMeet](DataCallMeet.lean) proves
  that the obligations of a finite run can be tested along it.
* `pairInvalid`: the same accepted program with the index 1 twice reaches
  `invalid`. The premise `side` cannot be left out. `pairUnsure` proves that
  `sure` refuses the program.

## The rules and the Rust validator

| Checker | Validator |
| --- | --- |
| `places`, `lendAt` | `lend_args`, `loan` |
| `settled`, `fork` | `conflicts` (E0905), `path_rel` |
| `refill` | `clobber` of each exclusive loan after the call |
| `St.gap`, `St.fill` | none. The validator keeps a lent place initialized |

The validator judges every loan in the state before the call, and so does
`lendAt`. An exclusive loan ends the facts about checked variants below it.

## What is tested

[The generator](../../../native/raw_runs/generate/calls.mkt) adds to the programs of
[data_call](data_call.md) directed cases for loans, and seeded programs that lend
whole locals, fields and checked elements of any depth. It records the verdict of
the unmodified validator and the runs of the unmodified interpreter.
[duty](../../../native/raw_runs/generate/duty.mkt) runs Ukehi on each accepted
program and records the function, the statement and the index locals of every
`disjoint` goal. All of them come from the Makoto toolchain.
[DataLoanVM](DataLoanVM.lean) reads the same Core bytes, runs `accepts places`
and the machine, and tests the obligation at each call that a run reaches. It
fails if

* the goals of Ukehi and `duties` differ in number, order, place or index locals
* a run of an accepted program is ill-formed and no obligation was broken before
* a well-formed run differs from the interpreter in value, fault, site or step count
* the interpreter reports an internal error where Lean does not reach `invalid`
* a box is lost or repeated.

The corpus has 410 groups with 1200 functions. Rust accepts 236 groups, and the
checker accepts the same functions as Rust in every group. The accepted programs
have 1820 runs.

| Runs of accepted programs | Number |
| --- | --- |
| match Rust in value, fault, site and steps | 1746 |
| reach a call whose obligation does not hold | 76 |
| of these, ill-formed in Lean | 74 |
| of these, an internal error in Rust | 2 |

Every ill-formed run of an accepted program had a broken obligation before. The
two other runs are `place_two_fields`, which lends different fields of two
elements. They stay well formed with equal indices, but Ukehi still asks for
`i ≠ j`. Of the 1262 runs of refused programs 399 are ill-formed.

Ukehi emits 39 `disjoint` goals for the 126 accepted programs. They are exactly
the obligations of the checker, in the same order.

With equal indices the interpreter does not notice a broken obligation in most
programs. The second write-back replaces the first one, and the run returns. A
release needs a proof of the goal. Such a run contradicts the goal if the goal
describes the reached store, which is not proved here.

Several directed cases have a callee that changes the variant which a place of
the caller depends on. A payload that is used after such a call is refused by both
sides, and its run is ill-formed: `variant_ended`, `variant_deeper`,
`place_check_ended`, `place_check_other`, `place_check_root` and
`place_check_deeper`. If the variant is checked again after the call, or if the
loan is shared, both sides accept the program and the runs agree. The
corresponding case for the length of a container needs `Vec` and is not covered.

These comparisons are finite tests. They do not prove anything about the Rust
validator, the interpreter or Ukehi.

## Controls

* Sixteen changes to the machine, the checker or a statement must fail at a
  named theorem. They include a loan that stays with the caller, a skipped
  write-back, equal places, an index read from a lent local, a byte constant
  accepted as a slice of 16-bit integers, and a missing proof obligation.
* Four changes to the Makoto validator make it accept directed programs with an
  ill-formed run. The comparison must report each of them. The changes remove the
  conflict rule, keep the variant facts after an exclusive loan, lend a place with
  a dropped part, and return an exclusive loan that is not whole.
* A changed answer, a changed index of a loan, a missing goal and a goal with its
  indices exchanged must be rejected.

## Not covered

* `Vec`
* Loans that enter from outside. The entry function has value parameters.
* The proof of a `disjoint` goal, and the step from it to the premise `side`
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
sh data_call.sh --family loans --work /path/to/new/folder --jobs 1
sh data_call.sh --family loans --archive /path/to/new/folder
```

The [native replay](../../../native/raw_runs/src/packets.mkt) checks
the original logs and constructs the complete report. The digests of the
generator, the interpreter and the validator stand beside the report.
`--archive` accepts only the report with SHA-256
`16eb7f41440b4cf169da40ab2bd4ab5d56ae71a11fd7ae9f737106d7e09b6ff4`.

A Rust generator wrote these programs first. Its report on the proofs of
`99ee3e40` with the plan of `64e4720f` has SHA-256
`f81cf35a43da8acd3e22122dfd0b7e40f739774aa74432a5b2541d4c08769dd8`
and contains a digest of each generated file. On 2027-01-01 the files of the
Makoto generator gave the same report. That comparison took over the lines on
the rejected proofs, which were not run again, and did not run `leanchecker`.
[generated.txt](../../../native/raw_runs/generated.txt) keeps digests of these
files and of those of each changed validator. This command writes them anew and
compares them without Lean:

```sh
sh data_call.sh --family loans --generated /path/to/new/folder
```

`--work` makes the same comparison before Lean starts. An archive stays valid
when the generator, the interpreter or the validator changes later. `--archive`
then names the changed files on standard error and refers to the command above.

`--work` replays all modules, also those of `data_call`, and runs the comparisons
and all controls. `--archive` needs no Lean.

The historical report digest applies to its original source and controls.
The current proof controls include the new byte-constant test. See the
[replay requirements](data_goal.md) before replacing a report digest.
