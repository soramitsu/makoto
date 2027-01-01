# Core interpreter

`core-run run FILE [options]` runs the entry point of a stored Core program,
and `core-run test FILE [options]` its tests and companion examples. Both
validate the program first. Build and check them after
[bootstrapping](../README.md#start-without-rust) with

```sh
sh toolchain/interp/check.sh target/toolchain/makoto-seed
```

In `core-run`, `println()` flushes standard output and checks for write
errors, as in every program that the seed compiles. The [pipe
test](check.sh) waits for [`talk`](cases/talk.core.json) to print `first`
before sending input. This exercises the same executable build as the
package driver, with default buffering.

The stored answers in [cases](cases) come from the Rust compiler and its
tests, or were worked out by hand from the specification. No answer comes
from this interpreter.

## Known differences from the Rust interpreter

- If standard output cannot be written, the program ends with status 101 and
  `Makoto runtime check failed`. The Rust interpreter ends with status 1. The
  language has no write to standard output that returns an error, and an
  operation for this case alone is not worth its cost.
- A failed read of standard input ends the same way, except for a directory.
  A directory is recognized before the run, and the first read reports it as
  the Rust interpreter does (K0507, status 1). With standard input closed,
  Windows reports a failed read (status 101). The POSIX host recognizes
  the missing descriptor before the run and supplies end of input.
- A new coverage report is readable by its owner only (mode 0600). The Rust
  tool leaves the mode to the umask.
- An existing coverage report is removed and written again. The Rust tool
  replaces it in one step, and also replaces one that it may not read.
- A world file that is a symbolic link is refused. The Rust tool follows it.

## Limits

Expressions, types and values may nest without a limit of their own. The
validator refuses blocks and proof steps that nest deeper than 600 calls of
its walk, which is far beyond the 64 levels that source text may have, and
`Map` keys that nest deeper than 8,192 levels. A proof step whose nested
`forall` binders and steps need more than 1,024 calls ends the program with
status 101.

A run ends with `resource limit` when it passes 10,000,000 steps, 2,000 active
calls, 64 MiB of output, or 2,097,152 bytes of `scratch_bytes` loans at one
time. One specification expression may take 2,000,000 steps and 1,000 nested
calls. The numbers are in [int_state.mkt](int_state.mkt). They bound the
interpreter only. A compiled program has the limits of its host.

A run keeps the first 1,000 records of each kind, such as failed or undecided
checks, and counts the others.

## What a check is called

A failed or undecided check has the name of the obligation that it belongs to
when there is one ([chapter 04](../../kotowari/04-verification.md)). Three kinds
have no obligation of their own.

- `ITEM#entry.CLASS.N` is a `requires` clause, or the predicate of a refined
  parameter, that the runner checks when it calls a function itself.
- `LEMMA#d.lemma.N` is a conclusion of a called lemma that has a body. An axiom
  has none, because nothing proves it.
- At a call, the numbers of the `refinement` checks of the contract continue
  those of the ghost arguments.

An example first evaluates its stated values and the `requires` clauses with
them. The run after that does not check the clauses again.

`assert forall` runs its proof once for every value of the ranges. A binder
with a type and no range gives an undecided check with the text `unbounded
assert forall`.

A recursive specification function keeps its latest result within one run. A
call with the same arguments takes this result when enough steps and depth are
left, and it is charged the same steps. So a limit stops the same programs with
and without it.
