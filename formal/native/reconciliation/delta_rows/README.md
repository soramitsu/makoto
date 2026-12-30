# Core projections for reconciliation batches

[`delta_verify.sh`](../delta_verify.sh) runs the native archive and projection
readers. They check all three manifest hashes and the exact count-first and
Delta Core bytes before normalizing JSON. Makoto compares the seven typed routines with an independent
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

The driver asks `carry_run.py --delta-source` to reproduce the benchmark
inputs with their original source generators. It then emits 14 modules with
69 dependency reports. `--induction` adds three modules for 88 reports in
all. The induction remains conditional on the four local path equations.
`std::lean_project` selects locally authored and generated modules in the
[proof plan](../proof_series/derivations.json) order. It writes each source
exclusively into a fresh directory. The proof-series checker compares the
staged sources and records the hashes of Lean sources, logs and objects.

## Reproduction

Run these commands from the repository root with a Kamotsu and makotoc
built from this checkout. Set `KAMOTSU` and `MAKOTOC` to the binaries if
they are outside the shell path. Install jq for the scalar and adaptive
fixture tests.

```sh
sh formal/native/reconciliation/delta_rows/test.sh
CHECK_LEAN=1 sh formal/native/reconciliation/delta_rows/test.sh
```

For an archived release, set `v` to the validation bundle containing
`run`, `count-run`, `delta-run` and `tools`. Use a fresh output directory.

```sh
PYTHON=python3.12 sh formal/native/reconciliation/delta_verify.sh \
    --archive "$v" --lean-bin "$LEAN_BIN" --output proof --induction
```

The `CHECK_LEAN=1` command uses Lean 4.30.0 and leanchecker to build and replay
28 modules in a fresh directory. The reference contains synthetic Core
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
matches the independent digest in [the grouped projection](../grouped_project/src/main.mkt).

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

The [adaptive caller](src/typed.mkt) checks a 196-site loop body
against the [three schedules](variants.json). It retains the shared
preconditions, runs 75 syntax changes per schedule, and projects the
short-circuit predicates and two row helpers. Before reusing the regular
row proof, the checker compares all common expressions across the four
releases. The [selector check](../adaptive_checks/README.md) also
requires all program terms to agree, records each helper digest and
checks that the leading and collected rows match the residual terms.
To repeat the row checks on the corresponding canonical inputs,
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

## Scalar releases

The [audit driver](../verify.py) checks the release pins and the
unchanged parts of each program. The [scalar reader](src/scalar.mkt)
translates the checked Core and the preceding release independently.
The [interpreter](src/translate.mkt) follows each executable site, tracks
the column and index of each bounds check and produces separate terms
for loop entry and each iteration. The [typed reader](src/typed.mkt)
compares the headroom, grouped and count-first releases with the
independent patterns in [headroom.json](headroom.json), [payment.json](payment.json)
and [program.json](program.json).

| Profile | Compared with | Executable sites | Bounds checks | Controls |
| --- | --- | ---: | ---: | ---: |
| baseline | Original batch specification | 234 | 8 | 13 |
| carry | baseline | 230 | 8 | 4 |
| payment | baseline | 249 | 8 | 9 |
| room | payment | 452 | 16 | 7 |
| grouped | room | 450 | 16 | 12 |
| count | grouped | 450 | 16 | 31 |

The baseline controls include five structural errors and eight changed
expressions. The [independent checker](../baseline_checks/src/main.mkt)
supplies the edit offsets and renders Lean examples from the changed
terms. Use compact sorted JSON without a trailing newline when applying
the plan to the same Core bytes.

```sh
printf '[13,6,7]' > ids.json
delta_rows scalar baseline base.json > baseline.json
jq -cSj '.[0]' baseline.json > terms.json
baseline_checks translate base.json ids.json > plan.json
delta_rows baseline-controls base.json terms.json plan.json > changes.json
jq -cSj '.[0]' changes.json > trees.json
baseline_checks examples trees.json CoreControls.lean.in > examples.lean
delta_rows baseline-module terms.json CoreRow.lean.in examples.lean > CoreRow.lean
```

For the other five profiles, `related-controls` returns the generated
Lean source and control names together with site counts and sorted
bounds. Use `related` to skip the controls. The headroom pass checks that
both fallback helpers and the slow iteration match the payment release.

```sh
delta_rows typed-headroom room room.json delta_rows/program.json delta_rows/headroom.json delta_rows/payment.json
delta_rows related-controls room room.json payment.json RoomCore.lean.in > result.json
jq -j '.[0][0]' result.json > RoomCore.lean
```

The [scalar fixture](fixtures/scalar.json.gz) contains baseline Core,
the independent mutation plan and examples, and a fixture `Linked` module
using the reference entry and iteration. The test reconstructs all six
programs, generates each Lean module and compares its bytes with the
original interpreter's output. Historical comments in `CoreRow.lean.in`
and `RoomCore.lean.in` retain the previous generator filenames because
archived reports pin the generated source hashes.

## Carry and count-first projections

[Carry](src/carry.mkt) compares the baseline and candidate row, entry and
iteration expressions. The [typed reader](src/typed.mkt) checks the old
signature and argument origins, then compares the new locals and body
against the independent `add_wide` pattern in `program.json`. The interpreter
checks all 16 sites of the new helper and all 11 sites of `add_room`.
The carry audit covers 230 executable sites including eight bounds checks.
Its four edits distinguish checked addition faults, an incorrect carry and
an incorrect high-word refusal.

[Count](src/count.mkt) retains the shared grouped definitions and checks
the call to the new fast row. It constructs 31 changes to the observed
instructions. The checker applies each change in isolation, checks that
the executable body differs from the validated one and reruns the
[interpreter](src/translate.mkt). All 16 mismatched bounds must fail at
the corresponding load. The remaining ten row and five loop edits must
change the generated term and have a distinguishing example in Lean.

The commands below use canonical JSON from the checkout and the two
audit drivers. The carry term file pairs the baseline and candidate
expression maps. The count term file adds the sorted bounds and the
observations in edit order. Each observation contains the edit name,
grammar rejection, interpreter failure flag and either an error or a
term. For a run without controls, use `carry-module` and `count-module`
and pass an empty observation list for count.

```sh
delta_rows carry-check add.json before.json delta_rows/program.json
delta_rows carry-term add.json
delta_rows room-term room.json
delta_rows carry-controls add.json carry-terms.json CarryCore.lean.in
delta_rows count-edits count.json bounds.json
delta_rows count-observe count.json bounds.json
delta_rows count-controls count-terms.json CountCore.lean.in
```

The [fixture](fixtures/carry-count.json.gz) stores the original
interpreters' expressions and observations, the old helper and the two
changed count bodies. The shell test reconstructs both helper inputs
from `program.json` and checks both generated modules with and without
controls. These fixtures exercise the Core proofs independently of the
measured ARM64 release archive.

## Payment and grouped rows

The [payment](../pay_verify.py) and [grouped](../grouped_verify.py)
drivers check the release identities and unchanged routines. The
[typed reader](src/typed.mkt) checks each `record_one` against the
original independent patterns in [payment.json](payment.json) and
[program.json](program.json). The [interpreter](src/translate.mkt)
requires an immediate option match in the 132-site payment row. In
the 131-site grouped row it propagates a fault as soon as a call fails
and defers the option match until the corresponding switch. The fast
grouped row has 98 sites and calls `add_room`.

The [module generator](src/records.mkt) compares the shared terms with
the previous release and edits the actual operands and operators for
nine payment and twelve grouped examples. The [regression data](fixtures/records.json.gz)
contains both original expression pairs and the two grouped bodies.
The shell test checks the complete Lean source with and without controls.
For individual checks, supply canonical functions and the earlier and
current expression maps in the same order as the audit drivers.

```sh
delta_rows payment-check record-one.json delta_rows/payment.json
delta_rows payment-term record-one.json
delta_rows payment-controls payment.json payment-terms.json PayCore.lean.in
delta_rows grouped-check grouped-one.json delta_rows/program.json
delta_rows grouped-term grouped-one.json
delta_rows grouped-room grouped-room.json
delta_rows grouped-controls grouped.json grouped-terms.json GroupedCore.lean.in
```

Here `payment.json` and `grouped.json` are the full program inputs.
Use `payment-module` and `grouped-module` to omit the example proofs.
