# A static checker that excludes ill-formed states

The [data semantics](data_full.md) stops with `invalid` when a program
reads an empty place, loses a box, uses an unchecked index or leaves the
fragment. This packet defines a checker for such programs and proves that
an accepted program never reaches `invalid`.

## The theorem

`accepts : Program → Bool` in [DataStaticCheck](DataStaticCheck.lean) works
on the decoded Core of a complete program. The main statements are in
[DataStaticRun](DataStaticRun.lean).

* `neverInvalid`: let `accepts p = true`. Take any start `Begins p fid args
  b f c s` and any store that is `Live` from it. If that store `Fails` with
  `why`, then either `why` is `limit` and the step budget is spent, or `why`
  is one of `bounds`, `overflow`, `divZero`, `shift`, `variant` and
  `unreachable`.
* `progress`: at every such store the run takes a step, returns a complete
  value of the declared type without a live owner, has spent its budget, or
  stops with one of those six faults.
* `outcome`: a call with `Admissible` arguments returns or is rejected with
  one of the six faults or `limit`. It holds for every budget and every fuel.
  `Admissible` says that the arguments match the parameters in number and
  type, are complete and hold distinct boxes.
* `decided`: with fuel above the rank, `limit` means that the step budget of a
  reached store is spent.
* `fromBytes`: the same for package bytes that decode to `p`. If the call
  returns, `Ensures` from [DataFullRun](DataFullRun.lean) holds, no local keeps
  a box, and the returned and retired boxes are exactly the argument boxes,
  each once.

The premises are `accepts p = true`, a function index with a body and, for a
call from outside, `Admissible` arguments. No premise mentions reached stores
or preservation. Conservation comes from `lawful`, which has no static premise.

The proofs use at most `propext`, `Classical.choice` and `Quot.sound`.

## The invariant

The checker computes an abstract state for each program point: locals that are
initialized on every path, locals that may be initialized on some path,
dropped places with a mark, variant checks in force, and checked indices.
`Models` in [DataStaticModel](DataStaticModel.lean) relates such a state to a
store. The mark of a dropped place says that nothing below it owns a box.

* [DataStaticType](DataStaticType.lean) and [DataStaticPlace](DataStaticPlace.lean)
  define typed values with holes and prove that reads, writes and drops at a
  place keep them typed. [DataStaticEdit](DataStaticEdit.lean) says which paths
  a write leaves alone, for one node and for a row of elements.
* [DataStaticOps](DataStaticOps.lean) covers operands and right-hand sides.
  [DataStaticStep](DataStaticStep.lean) covers each statement, pattern
  bindings and exhaustiveness.
* [DataStaticFlow](DataStaticFlow.lean) follows the state through the control
  stack, including loop heads, `Break` and `Continue` of any depth and
  `Return`. `statement` is the preservation step.

## Forms covered

* Operands: constants other than byte strings, `Copy`, `Move`.
* Right-hand sides: `Use`, `Coerce`, `Unary`, `Binary`, `Cast`, `Load`, `Len` of
  an array or a range, `Struct`, `Array`, `Repeat`, `Some`, `None`, `Variant`, `Tag`,
  `Unbox`, `Unpack`.
* Statements: `Let`, `Assign`, `Drop`, `BoundsCheck`, `RangeCheck`, `VariantCheck`, `If`,
  `Switch`, `While`, `Break`, `Continue`, `Return`, `Unreachable`, `Assert`.
* Places: any path of `Field`, `Index`, `Variant` and `Deref` of a box. `Drop`,
  `Len` and the checks also take a path that ends in a `Range`.
* Patterns: all seven forms.

These are all forms that the data semantics executes. The checker refuses
`Call`, `Spawn`, `WithLock`, other ghost statements, ghost locals, byte strings,
reference and ghost parameters, slices, `Vec` and `Shared`. A program
is accepted only as a whole, so one such form in any function refuses it.
Intrinsic declarations without a body are allowed because they cannot be
entered. Types must unfold within 64 levels, which excludes recursive types.

## The rules and the validator

The left column names definitions in `DataStaticCheck`, the right column
functions of the former Rust validator. The
[flow](../../../../toolchain/validate/val_flow.mkt) and
[body](../../../../toolchain/validate/val_body.mkt) modules replace it.

| Checker | Validator |
| --- | --- |
| `St`, `begin` | `Init`, `Init::new` |
| `St.set`, `St.forget` | `Init::set`, `mentions_index` |
| `merge`, `meet` | `Init::merge`, `join` |
| `St.clobber` | `Init::clobber`, `may_contain` |
| `St.ready` | `place_init`, `path_rel` |
| `St.reaches`, `St.fill` | the `Assign` case of `stmt`, `may_contain` |
| `St.gap` | `drop_stmt` |
| `collapse`, `surround` | `normalise_holes` |
| `copies`, `plain`, `linear` | `is_copy`, `needs_drop`, `is_linear` |
| `place` | `place_ty`, `payload_of` |
| `operand`, `rvalue` | `operand`, `rvalue` |
| `bind` | `fresh_dst`, and the `Assign` case for a whole local |
| `atomic` | the matching cases of `stmt` |
| `arrive`, `binders` | the `Switch` case of `stmt` |
| `label`, `tidy`, `covered` | `check_arms` |
| `round`, `settle` | `loop_round`, the `While` case of `stmt` |
| `closed` | `return_rule` |
| `block` | `block`, and the fall-through rule of `func` |

The checker differs on purpose in these points.

* The validator requires `decreases` on a loop of a total function. The checker
  does not, because termination does not affect the theorem.
* The validator refuses a `Let` into a local that is already initialized. The
  checker refuses it only if a box could be lost.
* The checker limits the depth of types.

The older modules [DropJoins](DropJoins.lean) and [DropFlow](DropFlow.lean)
prove the join of definite and possible holes for a tree of paths with an
abstract store. They have no values, types, indices or variant checks, so this
proof does not import them. The mark on a hole is the same idea.

## A defect in the validator and its repair

The first run of this comparison found that the validator accepted Core that
reads or writes a dropped or changed place. Let `k1` and `k2` be two checked
indices of one array `l`. When both are equal, `l[k1]` and `l[k2]` are one
element, but two rules compared places by their spelling.

* `Init::clobber` ended only facts whose place had the written place as a
  prefix. A write or drop at `l[k2]` kept a `VariantCheck` of `l[k1]`.
* The `Assign` case looked only for dropped places that were a prefix of the
  written place. After a drop of `l[k1]` it accepted a write through `l[k2]`.

Four minimal programs show the effect. In each of them the run with equal
indices is ill-formed.

| Program | Statements | Interpreter in Rust |
| --- | --- | --- |
| `case_alias_read` | check `l[k1]` is `Some`; `l[k2] = None`; read the payload of `l[k1]` | internal error |
| `case_alias_write` | the same with a write to the payload | internal error |
| `case_alias_box` | check `l[k1]` is `Some`; drop `l[k2]`; `l[k2] = None`; read through the box in `l[k1]` | internal error |
| `case_alias_dropped` | drop `l[k1]`; write through the box in `l[k2]`; refill `l[k1]` | returns normally |

In the last row that interpreter writes into the storage of a dropped box and
continues.
Lean stops with `invalid`.

The repaired validator asks in both places whether two paths may overlap
(`may_contain`), as `covers` does in the checker. It refuses all four programs.
`case_alias_deeper` and `case_alias_fields` write through a second index
without touching the checked tag. Both sides accept them.

| Generated functions | Spelling rules | Repaired |
| --- | --- | --- |
| Validator accepts | 720 | 681 |
| Validator refuses | 453 | 492 |
| Accepted by the validator only | 40 | 1 |
| of these with an ill-formed run | 33 | 0 |
| Accepted by Lean only | 2 | 2 |

The driver restores the spelling rules in a copy of the validator and measures
the left column again. With the same two rules in the checker, the checker
agrees with that validator on every changed batch and differs from the repaired
one in exactly the same 39 functions. The defect therefore has no second cause
in this corpus. Lean then reports an ill-formed run of an accepted program for
all four programs above.

`aliasInvalid` proves for the first program, without a box, that its run
reaches `invalid`. `aliasRefused` proves that the checker refuses it.

The validator also kept the wrong length facts for `Vec`. A new bounds check
made an index valid again that had been checked against an earlier length, and
a source program could reach this. `Vec` is outside this fragment, so nothing
here covers that defect or its repair. Its tests are in
`toolchain/validate/cases/profile_02.txt`.

## What is tested

The [observer](../../../native/raw_runs/observe/run_static.mkt) reads the [directed
programs](../../../native/raw_runs/observe/static.txt) and generates the others.
It records the verdict of the unmodified validator and, for accepted programs,
the runs of the unmodified interpreter. [DataStaticVM](DataStaticVM.lean) reads
the same Core bytes, runs `accepts` and executes the Lean semantics. It stops
if a program accepted by the checker reaches `invalid`, if a well-formed run
differs from the interpreter in value, fault, site or step count, or if a box is lost or
repeated.

* The 97 programs of [data_full](data_full.md): Lean accepts the 72 that the
  validator accepts. Of the 25 that it refuses, Lean refuses 21 and cannot
  decode 4.
* Twenty-one directed programs for joins, drops of parts, refills, loop heads
  and equal indices.
* 1152 functions from a seeded generator with nested branches, switches with
  bindings, loops, `Break` and `Continue` of several depths and drops of
  struct fields and array elements. The generator tracks live boxes and
  sometimes ignores what it knows.

The validator accepts, Lean refuses: 1 of 1173 functions. `case_recursive_type` has a
recursive type. Its run is well formed.

Lean accepts, the validator refuses: 2 functions.

* `case_no_measure` has a loop without `decreases`.
* `case_second_let` binds a plain local twice.

No run of a function that the validator accepts is ill-formed, and every such run
matches.

These comparisons are finite tests. They do not prove anything about the
validator. The theorem is about `accepts`, not about the validator. The programs here have
no ranges. Those of [data_slice](data_slice.md) do.

## Controls

* Thirty-three changes to the checker or to a statement must fail at a named
  theorem. They include both spelling rules, joins that keep one side, a loop
  that is checked once, a lost `Break` or `Continue` edge, a missing arm, an
  overwritten box and an open `Return`.
* Five changes to the validator make it accept directed programs with an
  ill-formed run. The comparison must report each of them. The first change
  restores the spelling rules.
* A changed answer, a changed step count and a removed `Drop` in recorded Core
  must be rejected.
* [DataStaticInstance](DataStaticInstance.lean) proves the premises for a
  program with two boxes, for any names and contents, and for a loop that
  empties and refills a field. It also proves for three refused programs that
  a run reaches `invalid`, so the premise `accepts` is needed.

## Not covered

* Calls, intrinsics, loans, heap operations and tasks, and ghost code other than
  `Assert`
* Types deeper than 64 levels and recursive types
* The validator, interpreter and compiler
* Termination. A run may use its whole step budget.

## Reproduction

Build Kamotsu and `makoto-seed` from this checkout. `KAMOTSU` names the first,
`MAKOTO_TOOLS` the directory of the second (`target/toolchain`). A fresh run also needs Lean 4.30.0
and `leanchecker` on the path.

```sh
cd formal/lean/audit/S1
work=$(mktemp -d)
sh data_static.sh --work "$work/static" --jobs 2
sh data_static.sh --archive "$work/static"
```

`--work` builds the observer from the modules of the validator and the
interpreter, replays all modules with `leanchecker`, audits their assumptions,
runs the comparisons and all controls. `--archive` runs neither the observer nor Lean.
The [Makoto reader](../../../native/raw_runs/src/verdicts.mkt) checks the report digest, the current
sources and every recorded observation.

| Record | Report SHA-256 |
| --- | --- |
| Validator and interpreter in Makoto | `56e2fcdf1edfd3093d3cbaed590e7afbb85b981599bb53027cb5c01ee1bd1146` |
| December 23, in Rust | `4d08224aca603cc52c230fadf6e67ce62df1371844cfb1d1329f8a93b8909301` |
| December 25 snapshot, in Rust | `8e3777dd2561c259b3977576f86ae84d530f6e037426173b4b050eda7f4d118f` |

The reader accepts only the first digest. It covers everything in
the report except the digests of the observer's own modules, which the
report also has. The sources of the snapshot, including the observer in Rust, are
in Git revision `7013f4fc`. The numbers of accepted and refused functions are
the ones published for the former records. The new observations and Lean messages
give exactly the digest of the snapshot when the report has the old form, the
source digests and the 1,274 audited theorems of that revision, and the list
of source files that the [control report](RAW-SEMANTICS.md) describes.
