# Data execution and field destruction in Core

[DataBridge.sound](DataBridge.lean) starts with arbitrary bytes, a
function index, actual values, a resource budget and execution fuel.
A successful answer identifies a unique canonical Core program,
function, initial state and typed return. It determines the control
stream and complete store history from the input. No caller supplies
a branch decision, projected path, retirement certificate or result.

## What is proved

* [DataTree](DataTree.lean) distinguishes a hole from a live unit
  value. Filling holes with units preserves every successful live
  read. Replacing a subtree commutes with this representation and
  leaves disjoint siblings alone.
* [DataStore](DataStore.lean) resolves an index through a ticket for
  the current root, array path, destination, width and actual index.
  A successful indexed step is in bounds. Dropping a complete owned
  field retires its identities, installs a logical hole and corresponds
  to writing a unit at the physical coordinate. [DataSuffix.assigned](DataSuffix.lean)
  proves the corresponding write after a hole is filled. At a whole
  local, a hole models an uninitialized slot.
* [DataOps](DataOps.lean) evaluates operands in order. A successful
  move takes the whole local and clears its slot. A conditional reads
  an actual Boolean, including at a loop head. Checked integer operations
  and array bounds can fail before the next store exists.
* [DataBalance](DataBalance.lean) counts each box identity separately
  through arbitrary nested replacement, drop and operand evaluation.
  [DataConserve](DataConserve.lean) proves that every successful primitive
  effect conserves the multiset of retired, live and returned
  identities, including the contents of unboxed values. The old
  retirement list remains a suffix of the new list. These results
  require no input uniqueness, inventory comparison or shape check
  on the new store.
* [DataRun](DataRun.lean) derives distinctness and conservation at
  every reached store of a successful execution from distinct input
  identities. Only the input is checked for duplicate identities.
  The driver checks slot shapes dynamically and requires a live
  return with no surviving owners in the slots or result. Consequently
  the final retirement list contains each original identity exactly
  once. This is a logical record of when a subtree leaves the model.
  It does not specify the allocation addresses or physical destructor
  order inside the interpreter.
* [DataSuffix.simulation](DataSuffix.lean) relates two deterministic
  drivers for all inputs, including rejected executions. The second
  driver reads the heads of remaining statement lists. Its outcome,
  returned value, erased control, stores and choices equal the
  PC driver's projection. The two use the same primitive operations.
  The [control theorem](RAW-SEMANTICS.md) also relates every prefix of
  the computed choices to the underlying raw control semantics.

Supported effects include value parameters, mutable locals, conditionals,
loop heads, break, continue, return, explicit drop, bounds checks,
integer addition, subtraction, multiplication and comparisons, arrays,
ordinary structs, field and checked-index writes, dereferences, lengths,
unboxing and whole-local moves. The type traversal has a depth limit
of 64. Unhandled reached operations, missing tickets, exhaustion and
invalid data cannot produce a successful answer. The byte reader is
restricted to its canonical JSON subset.

The theorem concerns executions accepted by this driver. It does
not establish that every program accepted by the production validator
succeeds, or that all production traces agree with Lean. In particular
there is no static preservation theorem for arbitrary Core. Contracts,
ghost locals, calls, fresh box allocation, owner-bearing results,
loans, slices, task and host effects need further proofs. The byte
reader and program projection do not discharge those obligations.

## Interpreter regression

The validator permits consuming a struct by dropping every field.
Before the repair of `drop_place` in the [interpreter](../../../../toolchain/interp/int_exec.mkt),
a projected drop only borrowed the field. After the last field drop,
the frame could still contain stale boxes and report a missing drop at
return. A nonempty path consisting entirely of field projections now
stores a unit in that field. Validation prevents reads of the hole
until replacement. The ordinary root drop, other projection cases
and the independent missing-drop check are unchanged.

Three tests of the interpreter exercise nested fields, replacing and dropping
a field again, and genuinely missing sibling or replacement drops.
The last test runs intentionally invalid Core through both validation
and the unvalidated interpreter to ensure that the diagnostic survives.

## Measurements

The [observer](../../../native/raw_runs/observe/runs.mkt) runs eight
[Core programs](../../../native/raw_runs/observe/programs.txt) on the interpreter and on a copy without
the repair. The three accepted programs cover both orders of
field destruction, a whole-struct drop after replacement and a
checked array countdown. All 44 executions matched the two Lean
drivers on return values or fault class and site, plus per-run ticks.
There were 27 byte returns, 12 arithmetic overflows and five bounds
faults over 4,984 ticks. The only difference between the two interpreters was the removal
of eight stale diagnostics on successful field-by-field destruction.

The validator rejected the other five programs before execution. On the
68 corresponding inputs, Lean reported 59 invalid operations or
final stores. Four overflows and five bounds faults occurred before
reaching a missing drop or an unproven access. None returned.
[DataVM](DataVM.lean) also rejects 116 changes to outcomes, step
counts, bytes, fuel, arity, budgets and input ownership. The repaired
interpreter reproduced every one of the [earlier control packet](RAW-SEMANTICS.md)'s
1,046 recorded positions and all 192 control mutations were rejected.

## Reproduction

Build Kamotsu and `makoto-seed` from this checkout. `KAMOTSU` names the first,
`MAKOTO_TOOLS` the directory of the second (`target/toolchain`). A fresh run also needs Lean 4.30.0
and `leanchecker` on the path.

```sh
work=$(mktemp -d)
sh formal/lean/audit/S1/raw_semantics.sh --work "$work/core" --jobs 2
sh formal/lean/audit/S1/raw_data.sh --parent "$work/core" --work "$work/data" --jobs 2
sh formal/lean/audit/S1/raw_data.sh --parent "$work/core" --archive "$work/data"
```

The run rebuilds the twelve parent modules and eight data modules,
checks assumptions on 459 theorem declarations in the eight new
modules, requires all 44 named results and runs each observation in a separate
temporary folder. The [Makoto comparison](../../../native/raw_runs/src/aggregate.mkt)
checks each input, outcome, value or fault, tick count and diagnostic.
The report has the form of the [control report](RAW-SEMANTICS.md). The
reader accepts only the digest

`99bc86db6e2fe728e90a66708b3d4e0b020a2b4170fe15059e13af6e18681424`

The record of 22 December 2026 compared the interpreter in Rust before and
after its repair. Its report has the digest
`469c7e720397991bc8aee8b087f27f03b49f8791a1b0318c881bd6978ddd4513`. Its
sources, including the observer in Rust, are in Git revision `75826d8b`, the
interpreter from before the repair in `8dd6025b`. The counts above are the
same in both records. With the list of source files that the
[control report](RAW-SEMANTICS.md) describes, the new observations in the form
of the old report give exactly the old digest.

For local iteration `--checked DIR` reuses already built parent
objects after checking their sources. Omit it for independent replay.
