# Linked table projections

From the audit directory, use the validated `core.json` retained by the
linked store audit. The default runs the 511 table projection controls.
Use `--updates` and `--history` to count rejected Core edits, or
`--edits` to run the 714 public edit controls. Use `--module`
to print any of the twelve proof bodies that the store audit
passes to Lean and leanchecker. The test compares the complete generated
proofs with the reference digests and checks refusal of changed inputs.

```sh
bash table_projection/check.sh --core DIR/core.json
bash table_projection/check.sh --core DIR/core.json --updates
bash table_projection/check.sh --core DIR/core.json --history
bash table_projection/check.sh --core DIR/core.json --edits
bash table_projection/check.sh --core DIR/core.json --module AppendCore
bash table_projection/check.sh --core DIR/core.json --module GetAllocation
bash table_projection/check.sh --core DIR/core.json --module SearchExecution
bash table_projection/test.sh DIR/core.json
```

Set `KAMOTSU` to a compiler from this checkout, or set `TABLE_PROJECTION`
to a previously built executable. The default build uses a temporary copy.
The proof driver supplies the imports, compiled dependencies and Lean path.
Each mode checks the digests of its own model, bindings and edits.

## Table operations

`functions.json` gives each symbol a stable position. The seven mutations
come first, followed by the table constructor, reads and heap operations.
The four heap names for `empty`, `bytes`, `reserve` and `store` document the
linked instance. The reader resolves those operations by intrinsic and
signature. It also requires the exact names of the two selected helpers.
Every heap binding must be unique.

`model.json.in` records the expected types, declarations and executable
blocks from the independent update model. The reader substitutes the
linked nominal and function numbers in the model. It checks the actual
blocks against that model before printing instructions from those blocks.
The printer also runs on the 21 changed paths in `edits.json`, across
`AppendCore`, `SelectedCore` and `MutationCore`.

The 511 controls cover 74 local types with both flags, 14 Boolean indices,
15 argument lists, 26 erased calls, 68 raw omissions, 68 unsupported
instructions, 68 omissions after decoding, and 30 missing or doubled
template markers. The 68 omissions after decoding must change the Lean
instruction text independently of the body comparison. The other 443
cases must fail. These tests check the projection boundary. The generated
Lean proofs and the compiler's verification of the linked program remain
separate checks.

## Store history and constructors

`--updates` checks eight table bodies against the independent model and
alters nine operands in the raw input. `--history` checks eleven store and
String bodies against `history_model.json.in` and alters 24 operands.
`history_functions.json` identifies the methods, read dependencies and
heap specializations. Each change in `updates_controls.json` and
`history_controls.json` has to decode successfully and fail the matching
body comparison. Numeric selectors inside statement lists count executable
rows only. In other arrays they count every element.

`FreshCore` checks both sets of declarations, then translates the four
fresh buckets, the table and the refined store. `fresh_edits.json` covers
seven changes in constructor order, ownership and initialization.
`CloneCore`, `ByteLoop` and `EditHelpers` print the two String constructors,
the byte push and copy loop, and the depth check and node link.
`history_edits.json` changes six, seven and four paths respectively before
the same printers run again. The reader retains the loop head, condition
and body while the separate linked proof audit checks the loop invariants
and decreasing measure. The first temporary in the head or body sets the
scope boundary at the back edge.

## Undo, restore and public edits

[The operation reader](src/operations.mkt) produces `RestoreCore`,
`UndoCore` and `EditCore` from raw methods. It keeps the order of each
branch, call mode, register, projection, cleanup and exit. Both swap
specializations have the same Lean encoding. A control exchanges the
table and history targets and requires rejection at the destination
type check before that information is erased.

The `operationTypes` and `operationNames` tables in `history_model.json.in`
bind local types and names to the linked declarations. For `put` and
`delete` the reader derives mutable locals from actual writes and ghost
locals from erased bindings. The `operationEdits` rows include six
restore paths, four undo paths and six public edit paths, plus the swap
refusal and ten malformed edit programs with expected diagnostics.

`--edits` tests the projection independently of the history body check.
It changes the types and both flags on 93 locals, tries an unsupported
and a disguised instruction at all 117 sites, changes three fields of
each of 18 calls, alters 24 patterns and removes or doubles three markers.
Removing the sole update in either operation leaves an unused mutable
flag. The other 115 omissions must still render and change the Lean
instructions after whitespace normalization. The result is 599 refused
cases and 115 observed instruction changes.

## Read and search projections

`read_functions.json` names the linked methods used by `GetAllocation`
and `SearchExecution`. `read_model.json.in` records their signatures,
the table layout and the five independently constructed search bodies.
The reader resolves nominal and function indices from the supplied Core.

[The read interpreter](src/read_trace.mkt) tracks each move, checked
index, length, reserve, copy and result payload through the branch that
reaches it. An early return skips the remaining instructions. Eight
changes in `read_edits.json` must fail with the expected diagnostic.
The same interpreter prints two inverted guards and a false miss as
counterexamples for `GetAllocation`.

The search shape check erases source locations and proof annotations.
The separate linked collection proofs cover the annotations. The check
compares both string accessors, the hash loop, the equality loop and
the first-match lookup loop with the independent model. Four operand
changes must each fail that comparison. [The loop printer](src/search.mkt)
then translates both the original and changed instructions. The audit
checks `SearchRead` before the generated `SearchExecution`, including
the four concrete counterexamples, in Lean and leanchecker.
