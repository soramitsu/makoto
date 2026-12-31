# Operands of the fixed-width runtime helpers

This package reads the generated C model as text. It bounds the operands of
each `lib/sail.c` helper on fixed-width bitvectors and compares them with
the preconditions of the [helper theorems](../RuntimeRepairFixed.lean). It
is a lexical analysis and proves nothing about C.

| Command | Output |
| --- | --- |
| `rows MODEL` | each use with its finite set of operand tuples |
| `report MODEL SAIL...` | the settled report |
| `MODEL SAIL...` | the report, then three changed inputs that it refused |
| `aliases MODEL` | calls of helpers whose theorem excludes a shared cell, then two changed calls that it has to count |

`MODEL` is the generated `armv9.c`. The `SAIL` files are `v8_base.sail`,
`instrs64.sail` and `instrs32.sail`. They must still contain the guards
that settle the calls outside a bound.

* [program.mkt](src/program.mkt) indexes functions, parameters and calls.
* [algebra.mkt](src/algebra.mkt) evaluates expressions over finite sets.
* [trace.mkt](src/trace.mkt) and [solve.mkt](src/solve.mkt) follow a value
  through assignments, conditions and callers until its set is finite.
* [plan.mkt](src/plan.mkt) has the helpers, preconditions and guards.
* [report.mkt](src/report.mkt) settles each use and refuses an open one.
* [aliases.mkt](src/aliases.mkt) follows shared cells through parameters.

The analysis ignores branch conditions, so a bound also covers paths that
cannot run. Two simplifications are trusted. A variable that is assigned
several times keeps one value within one length expression. Zeroing scratch
storage with `RECREATE` is not an assignment. A use whose bound misses the
precondition has to name the Sail guard that excludes it.

The reader is stricter than the script it replaces. A model has to be ASCII.
A helper has at most two operands, and an expression with a value above 128
bits is refused. A parameter list has to stay on one line.

## Check

From the checkout, with a Kamotsu built from it, run

```sh
sh formal/native/reconciliation/runtime_sites/test.sh
```

An executable can be given as the argument. The two fixtures contain whole
functions of the generated model with every caller they need. The reports,
digests and refusals of 90 edits come from the script. It refused 12 of them
without a reason. `own` holds the reason of this package for these.
