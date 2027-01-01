# Source assumptions

From `formal/lean`, with the audit modules built, run

```sh
bash audit/NativeProof/source_assumption_cases.sh
lake env bash audit/NativeProof/parsed_assumptions.sh --lean-output /tmp/ObservedSources.lean
bash audit/NativeProof/lowering.sh source_assumptions --mutations
```

Both fixture drivers accept `--kamotsu PATH` to select the compiler under
test. The default is the `kamotsu` on the path. Each driver
freezes a single executable, creates a fresh directory per fixture and
runs compiler operations with the evidence cache off and Lean outside
the path. Set `KAMOTSU` to a compiler carrying this checkout's standard
library to select it for both, and to build the readers. The variables `ASSUMPTION_CASES` and
`PARSED_ASSUMPTIONS` can name prebuilt readers.

## Source and diagnostic checks

[fixtures.mkt](src/fixtures.mkt) constructs the first 30 programs from
source fragments. The 25 statement sites and one declaration are checked
together and separately. Each nonempty ledger has one matching diagnostic
per entry at audit, check and release. A refused release must leave no
artifact. The assertion-only control passes audit, check, release,
independent verification and a locked rebuild with byte-identical
executable and Ofuda. Removing the assumption from a false claim must
leave an open obligation at the assertion.

[cases.json](cases.json) supplies the remaining 68 cases. Each row names
the action and label, source bytes, diagnostic crate, symbolic code,
location marker and optional companion source. The reader takes
the codes from [codes.tsv](codes.tsv), which records the published ones. These cases cover executable positions, restricted
contexts and their statement-free controls, five profile boundaries and
ten regressions involving unreachable operands and constant repeat lengths.
They sample the language forms modeled in [SourceAssumptions](../SourceAssumptions.lean).

The source check compares the multiset of keyword and location pairs
and requires distinct nonblank IDs. It exercises five ledger changes and
four changes to compiler diagnostics on a real failing program.

## Ordered parser and ledger checks

[parsed_assumptions](../parsed_assumptions/src/main.mkt) checks 61 packages,
including Unicode columns, equal propositions at distinct locations and
modules whose file, registration and implementation orders differ. The
[observer](../production/assumptions.mkt) exports records of the production
lexer, parser, checked Core and assumption ledger, and walks Core itself. The reader scans source bytes, orders paths, matches
bodies to specification slots and checks each source range, owner, statement
and local site against both ledgers. A file index and byte offset form the
origin, independently of Core numbering. The corpus yields 92 entries and
15 empty ledgers. Ten changes must be refused by the same reader.

Only known syntax constructors, booleans and checked numerals enter the Lean
templates. The generated module checks ordered origins, numbered entries and
the gate decision for every package, plus changed order, a missing declaration
and renumbered sites. Lean and `leanchecker` must both accept it before
`--lean-output` saves a copy. These checks connect observed finite fixtures
to [ParsedAssumptions](../ParsedAssumptions.lean). The parser and compiler
are still trusted for their treatment of other inputs.
