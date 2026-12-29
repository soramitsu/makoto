# Core projections for the deferred and adaptive batches

`delta_verify.py` checks the release identities and supplies canonical Core
JSON. Makoto compares the seven typed routines with an independent
[reference](program.json). It checks each signature, parameter origin and
local type, mutability and ghost flag. It compares every executable
statement, retaining operands, argument order and control flow. It checks
site uniqueness separately so that the comparison can ignore spans, site
numbers and proof annotations.

The interpreter then reads the actual Core. It follows arithmetic guards,
mutable field writes, helper calls and both exits. In the fallback a helper
fault short-circuits the call. Ordinary overflow is an option matched later
at the actual switch. The room helper returns two limbs and its row also
takes a remaining count.

## Reproduction

Run these commands from the repository root with a Kamotsu and makotoc
built from this checkout. Set `KAMOTSU` and `MAKOTOC` to the binaries if
they are outside the shell path. Install jq for the adaptive fixture tests.

```sh
sh formal/native/reconciliation/delta_rows/test.sh
CHECK_LEAN=1 sh formal/native/reconciliation/delta_rows/test.sh
```

The second command uses Lean 4.30.0 and leanchecker to build and replay
20 modules in a fresh directory. The reference contains synthetic Core
wrappers and representative site numbers around the original independent
typed patterns. The local [row fixtures](fixtures) compile the benchmark
helper bodies under small contracts, with function stubs reserving the
release indices. The tests compare their terms and the full Lean module
with golden bytes from the previous interpreter. The original archive
is required to establish release identity, check the original preconditions
and repeat the machine and fast-row checks.

The regression covers all 484 typed sites and 60 [changed bodies](changes.json).
The checked and room projections cover 147 and 103 sites. The column
projection covers 79 sites including 16 bound tokens. These counts overlap.
All 16 [room edits](edits.json) and 57 column edits must change executable
syntax. Each wrong column and each wrong row index must fail at the
corresponding load or bounds check. The 25 remaining column edits and
all 16 room edits produce Lean counterexamples. The checked module also
matches the independent digest in `vector_verify.py`.

## Checker interface

Use templates and reference data from the trusted checkout. The following
commands assume the reconciliation directory and a `delta_rows` executable
on the path. Use compact or pretty JSON with canonical object key order.

```sh
ref=delta_rows/program.json
delta_rows publish "$ref" "$ref" delta_rows/changes.json DeltaPublish.lean.in
delta_rows checked "$ref" DeltaChecked.lean.in GroupedCore.lean.in
delta_rows checked-release "$ref" "$ref" DeltaChecked.lean.in GroupedCore.lean.in
delta_rows compare "$ref" "$ref" DeltaChecked.lean.in GroupedCore.lean.in
delta_rows room "$ref" DeltaRow.lean.in delta_rows/edits.json
delta_rows columns "$ref" DeltaColumns.lean.in
```

`publish` takes the program and reference separately. It returns the
publication module and typed report. `checked` prints the fallback source.
`checked-release` first compares the two typed helpers with the reference.
`compare` requires equality with a second projection, normally the count-first
release. `room` returns the Lean source and changed instructions, each with
its label, function, site and replacement kind. `columns` adds the projected
site and bounds counts.

The [adaptive caller](../adaptive_batch.py) checks a 196-site loop body
against the [three schedules](variants.json). It retains the shared
preconditions, runs 75 syntax changes per schedule, and projects the
short-circuit predicates and two row helpers. Before reusing the regular
row proof, the checker compares all common expressions across the four
releases. To repeat these stages on the corresponding canonical inputs,
use the following commands.

```sh
delta_rows adaptive residual current.json previous.json "$ref" delta_rows/changes.json delta_rows/variants.json
delta_rows adaptive-terms current.json
delta_rows adaptive-module projections.json AdaptiveBatchRows.lean.in DeltaRow.lean.in
```

The other schedules are `leading` and `collected`. The projection document
maps `adaptive`, `valid-first`, `payment-first` and `residual` to their
respective `adaptive-terms` objects. The shell regression reconstructs
all four from the fixture source.
