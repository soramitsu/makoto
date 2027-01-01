# Canonical Core as JSON

This program reads framed Makoto source, builds Core with the modules of
[core/](../core/README.md), and prints the canonical Core JSON of
[kotowari/03-core.md](../../../kotowari/03-core.md) section 5 with its digest.
The text and the digest are those of `makotoc emit-core`, byte for byte.

    sh build.sh SEED writer
    { echo '#package sample'; sh ../../input.sh src module...; } | ./writer

The first line names the package. The JSON goes to standard output and
`Core sha256:<hex>` to standard error. Status 1 is a refusal, 2 an unreadable
source and 3 an error of the program itself. Nothing is written to standard
output unless the status is 0. Positions in messages count from the line after
the package.

## How it works

`canon.mkt` makes a second set of Core tables from those of the builder. The
builder keeps every value in a temporary of its own and returns or stores
inside the arms of a conditional. Canonical Core names constants and whole
locals where they are used, gives an operation directly to the `let` or the arm
that wants it, and joins the arms in one result. `print.mkt` writes the tables,
`kinds.mkt` numbers the declared types and `sections.mkt` the files.
`writer.mkt` runs these steps.

Core does not record everything that the JSON has. These parts come from the
tokens of the source:

* parentheses around a value, the semicolon of a statement, the keyword of a
  clause, and the type in the span of a parameter
* the declarations of constants, of which Core has only the values where they
  are used
* the types of numbers and constants in clauses
* the start of a type declaration with its attribute, and the arms of a match

## What is covered

Integers, `bool`, calls, `if`, `while`, `match`, printing, `read_byte`, arrays,
slices, constants, modules, structs, enums, options, and contracts without
quantifiers, as far as the builder accepts them.

The reference is language 0.1, because the production compilers here accept no
other. The writer therefore refuses what only language 0.2 has: vectors,
`alloc`, `for`, `break`, `continue`, `partial fn`, `let _`, `?`, byte strings
as values, borrowed elements and parts of slices, a call with `&mut` inside a
larger expression, a `return` arm without braces, enums with payloads, and the
types that 0.1 does not nest. It does not check the other rules of 0.1. Its
input should be a program that the production compiler accepts.

## What is open

* `assert`. Core has only the local with the value of the condition, and
  canonical Core has the condition as a specification.
* Companion files. Core drops examples, lemmas, spec functions and proofs. All
  packages behind the golden files have them, so none is accepted.
* Tests, quantifiers, `old`, and division in clauses, which the builder
  refuses.
  Seven golden packages stop at their first `#[test]`. Without the tests,
  `codec` stops at an array as a result, `divrem` and `transfer` at the
  companion file, `fill` at `forall`, `ledger` at `ghost let`, `mask` at a
  `proof` block and `search` at a spec function. The eighth, `norito`, cannot
  be framed, because its `src` has no `payload.mkt`.
* Clauses that compare different integer types with `==` or `!=`.
* Everything of language 0.2.

## Checks

    sh check.sh SEED [OUTPUT_DIRECTORY]

This compares the text and the digest for the programs in `tests/proved`, and
the digest for those in `tests/open`, where the production compiler prints no
text because a proof is open. `tests/refused` must be refused. `tests/waiting`
has programs of language 0.1 that are refused so far. Each must agree with the
production compiler as soon as it is accepted.

`tests/errors.mkt` puts one error at a time into the Core that the writer
receives, at every place of `tests/proved` where it can be: operators,
constants, operands, branches, spans, names, types, callees, clauses, arms,
fields, variants and lost assignments, once without their value and once with
it. An error is noticed if the digest
differs, if the writer refuses or stops, or if the checker of Core, which runs
before the writer, rejects it. The last case is counted apart: the JSON does
not have the type of a temporary that canonical Core does not keep, so only the
checker can see an error there. `tests/mutants.txt` has errors in the source of
the writer. The check fails if one error is not noticed.

Without a production compiler (`MAKOTOC`, by default
`target/makoto/bin/makotoc`) the comparisons are open and the status is 4.
