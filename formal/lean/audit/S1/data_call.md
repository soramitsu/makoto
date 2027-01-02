# Calls with value arguments

The [data semantics](data_full.md) and its [static checker](data_static.md)
stop at a call. This packet adds calls between functions with bodies: a stack of
stores, value arguments and results, recursion and the depth limit. It proves
conservation of boxes over the whole stack, and that a program accepted by the
extended checker never reaches `invalid`. [Loans](data_loan.md) use the same
machine and the same theorems with another rule for arguments.

## The machine

[DataCallFrame](DataCallFrame.lean) defines it. `State` is a stack of
activations and the number of calls that may still be nested. An activation has
the store of one function, the parameters that are shared loans, the exclusive
loans that a return has to write back, and the local that receives the result.
The driver, the control machine and the effects inside one function are the
unchanged ones of `data_full`.

The order follows the interpreter in `toolchain/interp/int_exec.mkt`.

* Arguments are evaluated from left to right. Then the depth limit is tested.
* `Return` first evaluates its operand and closes the frame. Then exclusive
  loans are written back from left to right, and the result is stored last.
* The step count continues across calls.

A return is `invalid` if the callee still owns a box in a local that is not a
shared loan. A call is `invalid` if a later argument changes the value that an
earlier shared loan sees.

## Dynamic theorems

They have no static premise.

* `lawful` in [DataCallConserve](DataCallConserve.lean): every step keeps the
  boxes of all stores of the stack, each once. A box is live in one store,
  returned, or retired.
* `sound` in [DataCallRun](DataCallRun.lean): if a call from package bytes
  returns, then `Ensures` holds. The control machine takes the same path with
  the same answer. One activation is left, its locals own nothing, and the
  returned and retired boxes are exactly the argument boxes, each once.
* `reached`: every store on the way has these properties too, also when the run
  later faults or does not end. `Synced` says that the data stack and the
  control stack have the same height and the same functions.
* `deepest`: the data machine reports `limit` at a call exactly where the
  control machine stops for its depth budget.
* `refused`: a rejection names the store, the statement and the step count.
* `entryAgrees`: for a program without calls, each successful run and each named
  fault of `data_full` is the same run or fault of this machine.

## Static theorems

`accepts r p` in [DataCallCheck](DataCallCheck.lean) checks every function with
a body once, from its signature. The parameter `r` is the rule for arguments.
`Lends r needs` is what a rule has to prove. `needs` is a proof obligation about
the store before a call, and it stays a visible premise. The rule `values`
allows value arguments only, and `valuesLend` proves it with the obligation
`True`.

The statements are in [DataCallSafe](DataCallSafe.lean).

* `neverInvalid`: a store that is reached from an accepted program fails only
  with `bounds`, `overflow`, `divZero`, `shift`, `variant`, `unreachable`, or
  with `limit` when the step budget or the depth budget is spent.
* `progress`: each such store takes a step, returns a complete value of the
  declared type, has spent a budget, or stops with one of the six faults.
* `outcome`, `decided` and `fromBytes` say the same about whole runs, for every
  budget and every fuel. If a call returns, `Ensures` holds.
* `valuesFromBytes` is `fromBytes` for the rule `values`.

The premises of `valuesFromBytes` are:

* the bytes decode to `p` and `accepts values p = true`
* the entry function has a body and only value parameters
* the arguments are `Admissible`: right in number and type, complete, with
  distinct boxes.

No premise mentions a reached store or preservation. The theorems use at most
`propext`, `Classical.choice` and `Quot.sound`.

[DataCallInstance](DataCallInstance.lean) shows that the premises can be met and
are needed.

* `deepRuns`: they hold for a recursive program that owns a box, for every
  budget. `deepStops` proves that a run with depth 2 ends with `limit`.
* `relayReturns`: a box goes through a callee and comes back.
* `doubleInvalid`: one box for two parameters reaches `invalid`.
  `doubleRefused` proves that the checker refuses it.
* `lossInvalid` and `lossRefused`: the same for a callee that returns while it
  owns its argument.

## The rules and the Rust validator

| Checker | Validator |
| --- | --- |
| `callee` | the `Call` case of `stmt`, `call_dst` |
| `values` | `lend_args` for value arguments |
| `gentle` | `writable`, and the rule that a shared parameter is not moved or changed |
| `leave` | `return_rule` |
| `function` | `func` |

The checker differs on purpose in two points.

* The validator refuses a total function that calls one that may diverge (E0926). The
  checker does not, because termination does not affect the theorem.
* The validator refuses mutual recursion (E0910). The checker does not.

## What is tested

[The generator](../../../native/raw_runs/generate/calls.mkt) builds the programs.
It records the verdict of the unmodified validator and, for accepted programs, the
runs of the unmodified interpreter, both from the Makoto toolchain.
[DataCallVM](DataCallVM.lean) reads the same Core bytes and runs `accepts` and the
machine above. It fails if a program accepted by the checker reaches `invalid`, if
a well-formed run differs from the interpreter in value, fault, site or step count,
or if a box is lost or repeated.

The corpus has directed programs for argument order, dropped and moved
arguments, results, recursion at several depth limits and callees that keep a
box. A seeded generator adds groups of functions that call each other or
themselves. It keeps each function below 200 locals: `decode` in
[RawPackage](RawPackage.lean) reads JSON with a fixed fuel of 256 and refuses a
program with a list of about 250 entries, so the theorems do not cover one.

A Rust generator wrote these programs first, for the validator and interpreter in
Rust. Its counts are given below. The Makoto generator keeps the seeds and the order
of the choices and has to give the same counts.
[The test](../../../native/raw_runs/generate/test.sh) compares them, the stored
digests of edited records and the programs that each control lets through.

The corpus has 321 groups with 925 functions and 2219 calls. 1091 of the calls
are recursive.

* Rust accepts 195 groups. All their 1496 runs match: 727 return, 447 stop at the
  depth limit, 89 at the step limit and 233 at a language fault.
* Rust refuses 126 groups. 346 of their 934 runs are ill-formed in Lean.
* The verdicts agree for each function, except that Lean accepts
  `case_total_caller`. The group `case_mutual` is refused by Rust only as a whole.
  These are the two rules named above.
* No run of a program that the checker accepts is ill-formed.

These comparisons are finite tests. They do not prove anything about the Rust
validator or interpreter.

## Controls

* Fifteen changes to the machine or the checker must fail at a named theorem.
  They include an argument that is moved but kept, a callee whose locals are
  forgotten, a call that costs no depth, a return that leaves a box, and a local
  that holds a slice.
* Four changes to the Makoto validator make it accept directed programs with an
  ill-formed run. The comparison must report each of them.
* A changed answer, a changed step count, a changed depth limit and a changed
  argument order in the records must be rejected.

## Not covered

* Entry from outside with loans. The entry function has value parameters.
* `Vec`, heap operations, intrinsics, tasks and ghost code other than `Assert`
* Types deeper than 64 levels and recursive types
* The validator, interpreter and compiler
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
sh data_cases/check.sh
sh data_call.sh --family values --work /path/to/new/folder --jobs 1
sh data_call.sh --family values --archive /path/to/new/folder
```

The [native replay](../../../native/raw_runs/src/packets.mkt) checks
the original logs and constructs the complete report. The digests of the
generator, the interpreter and the validator stand beside the report.
`--archive` accepts only the report with SHA-256
`3c0c35ed18a6e1aa0cdd98695f4836181b4e29144735343af8d167a06e77afea`.

A Rust generator wrote these programs first. Its report on the proofs of
`99ee3e40` with the plan of `64e4720f` has SHA-256
`419af83f78556adff99f24c66eb34962ab8ef8983451c3c2b9bd773b62837782`
and contains a digest of each generated file. On 2027-01-01 the files of the
Makoto generator gave the same report. That comparison took over the lines on
the rejected proofs, which were not run again, and did not run `leanchecker`.
[generated.txt](../../../native/raw_runs/generated.txt) keeps digests of these
files and of those of each changed validator. This command writes them anew and
compares them without Lean:

```sh
sh data_call.sh --family values --generated /path/to/new/folder
```

`--work` makes the same comparison before Lean starts. An archive stays valid
when the generator, the interpreter or the validator changes later. `--archive`
then names the changed files on standard error and refers to the command above.

`--work` builds the generator, replays all modules with `leanchecker`, audits
their assumptions and runs the comparisons and all controls. A changed module of
the validator lies in the new folder, not in the checkout. `--archive` needs no
Lean. It checks the report digest, the selected sources and every recorded
observation.

The focused fixture `sh data_cases/check.sh` compares 50 Lean edits, 20 Makoto
validator edits and 16 observation edits with the independently recorded
outputs for all four families. Each validator edit must find its place once
and change the recorded lines. The fixture also checks three altered invariant
certificates and rejects misplaced diagnostics. To check freshly emitted
records, pass `--observed DIR` with the four generated record directories
under `DIR/values`, `DIR/loans`, `DIR/slices` and `DIR/vectors`.

Run `sh data_cases/check.sh --require-history` to require all 20 historical
validator comparisons as well. The [Makoto reader](data_cases/src/main.mkt)
checks the lengths and SHA-256 digests of the original plan and validator
streamed from local Git objects at `ba7a73b93`. It hashes each prefix,
replacement and suffix in order without writing the retired sources.
The default command performs these comparisons when both objects are
available and reports them separately as unchecked when either is absent.
