# S1 observations and counterexamples

The [production driver](../../../../native/s1_production/README.md) checks
the identities from the [production observer](../observers/production.mkt) before the renderers emit Lean.
It also checks the compiler diagnostics for changed sources, release bytes
and verifier results when requested. The [Lean check](../check.sh) elaborates
the completed files and runs the kernel checker.

## Reproduce a case plan

From this directory, build into a disposable folder with a current Kamotsu.

```sh
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
./build.sh "$tmp"
export S1_RENDER_DRIVER="$tmp/target/debug/s1_render"
"$S1_RENDER_DRIVER" --plan fixtures/SignedSlice.json
./test.sh
./matrix/test.sh
```

The [fixtures](fixtures) give the digest, edit sites, expected changed
positions and concrete witnesses for each family. Row and premise positions
in fixtures are one-based. The generated Lean lookup uses zero-based
indices. Ordinary flow witnesses use the complete binder order, including
placeholders. Multi-site witnesses supply a map of binder names to values.
Every key must occur in the observed row. Names ending in `_p` and `_q`
select the two declared root sizes.

For the signed fixtures the same decimal tokens supply the source and
Lean bounds. Some of the expected mathematical results exceed the machine
range. A source edit can open multiple obligations, each with its own
witness. A null slice witness selects the helper's independent write check.
The [decoder edits](../inputs/controls/rules) start from observed bytes
and apply each change to a fresh copy.

## Quote the observed terms

The [Makoto term printer](src/terms.mkt) reads the original rule-2
inventory. The flow grammar checks the binder widths and scalar operators.
The projection grammar also checks carriers and operand types, including
the bound variable in a universal quantifier. Signed inputs explicitly
enable negative literals. Original statements keep their line delimiters.
For a chain, the printer reconstructs the statement from its term and
checks every byte before sharing declarations across source edits.

The host uses `S1_RENDER_DRIVER` when supplied. Set it to the absolute path
of an `s1_render` built from this checkout. Otherwise the host builds a
disposable copy with the selected Kamotsu. For an observed inventory
`inventory.json` containing signed projection terms, run

```sh
jq -c '{mode:"inventory",projection:true,signed:true,data:.}' inventory.json > request.json
"$S1_RENDER_DRIVER" --terms request.json
```

Use `projection:false` for the scalar grammar. The focused test compares
both forms with the independent printer digests. It checks changed names,
types, declarations and statement bytes, including reuse of the same row.

## Check arithmetic and flow witnesses

[The arithmetic renderer](src/arithmetic.mkt) checks the Core identity and
ordered inventory for the addition, straight-line and flow modules. The
addition fixture uses observed statements as theorem types. The renderer
accepts only its arithmetic vocabulary. The other fixtures store those
statements as quoted strings. The two schema controls append a second
copy of the addition function and change the equality postcondition to a
weak inequality before the independent Core tree serializer runs.

The focused test checks the original addition module digest and rejects
changed statements, invalid binders, integer literals with leading
zeroes and a changed inventory. The complete observation commands use
the [production host](../production.sh) and the independently checked
[Lean modules](../check.sh).

## Check branch, loop and recursion cases

The [chain renderer](src/chain.mkt) consumes one JSON packet per case
through `--chain`. The host observes each source edit, checks its expected
changed rows and submits the original Core bytes, independent tree and
ordered Ukehi inventory. The renderer rechecks the tagged Core digest and
shares one typed declaration table across those inventories. Each changed
goal gets its own probe. Binder names select the assigned scalar, flag,
optional grant and concrete list. Explicit byte arrays must match the
declared root length and every element must fit a byte.

The focused test checks the complete module against the previous printer,
including two probes for one edit. It also exercises rejection of changed
Core bytes, statements, lengths, grants, byte values and probe counts.
Run the [full audit](../README.md) to have Lean check the resulting terms.

## What the two programs check

* [s1_render](src/main.mkt) checks source edit multiplicity, expands
  signed arguments, selects premises by index, and renders the original
  bytes, projected terms and samples through [templates](templates).
  The heap checks compare the complete canonical inventory digest before
  emitting any of its statements. A missing-contract diagnostic must match
  its operation, code and first caller.
* [s1_matrix](matrix/src/main.mkt) checks unchanged obligation identities,
  classes, binder names and carriers, the exact ordered list of changed
  digests, and a changed Core identity. It emits both the three-argument
  source programs and the Lean legality examples. It also checks the exact
  sequence of drop decisions of the validator before the host publishes the Lean file.
  To include all 1,104 decisions in the focused regression test, pass
  `./matrix/test.sh` the path of a compiled [observer](../observers/drops.mkt).

The renderer accepts the template directory and a JSON request, followed
when needed by separate files for raw Core, the independent Core tree,
the projected inventory, the failing row and the expected shape. Rejection
can happen after the first fields have been emitted. The host captures
each command's output and discards it on any nonzero status.

## CoreVC statement proofs

[The bridge](src/bridge.mkt) uses [the audit fixture](fixtures/corevc.json)
and [Lean templates](templates/corevc) to generate the sample, widths,
call table, recursion and loop modules. The native driver checks the
ordered statement count and SHA-256 of the compact UTF-8 JSON string
array before using the statements as Lean types. It quotes each goal,
projects the hypotheses in declaration order and instantiates Boolean
arguments from their raw carrier facts. Source edits require the exact
occurrence count, failing goal identifier and counterexample arity.

Run the [sample](../CORE-VC.md), [widths](../CORE-VC.md#every-integer-width),
[calls](../CORE-VC-CALLS.md), [recursion](../CORE-VC-REC.md) and
[loop](../CORE-VC-LOOP.md) checks through [the shared host](../core_vc.sh).
The production observer supplies Core and the rule-2 inventory. An independent
reader proposes the Core JSON tree for Lean's serialization check.
The separate direct receipt audit invokes only the witness renderer and
derives validity from the receipts. The focused shell test checks the
ordered 292 conclusion names and source-edit guards without invoking Lean.

## Direct receipts

[The direct proof generator](src/direct.mkt) sizes branch reductions from
the actual matrices and nonzero weights. It separates the input and wire
proofs and produces an individual kernel declaration for each expensive
branch. The [link derivation](src/direct_link.mkt) checks typed variable slots and
operator arities before constructing the individual proof terms.
The [templates](templates/direct) use the original receipt data
and target theorems. The generator reuses the statement examples after
removing the statement-proof import. The direct derivation depends on the
receipt ledger. It checks the exact assumption lines against the
[reviewed names](fixtures/direct.json) for each inventory mode.

Use [the direct audit commands](../CORE-VC-NATIVE.md#reproduction) for
real release checks. The shell regression checks both branch budgets,
the original proof fragment digests and refusal of changed proof inputs.
It also exercises the [reservation plan](src/reserve.mkt) and
[task source controls](src/worker.mkt). The corresponding full checks are
[vector storage](../README.md#vector-reservation-and-storage) and
[task ownership](../TASK-RIGHTS.md).
