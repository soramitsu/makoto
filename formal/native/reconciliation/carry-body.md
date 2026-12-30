# AddWithCarry in Sail and generated C

[CarryBodyChecked.agrees](CarryBodyChecked.lean) proves that either
extracted body returns exactly the result and NZCV of
[SailAddition.addWithCarry](SailAddition.lean). The operands may be
any two bit strings of the same positive width. The input carry is
zero or one. The theorem proves success as well as equality.
`CarryBody.same` compares the two returned pairs directly.
`CarryBody.implements` permits arbitrary natural-number operands,
truncates them to the selected width and optionally complements the
second before comparing with `RetailDecode.arithmetic`.

[CarryBodySites](CarryBodySites.lean) substitutes those computations
for the adder in both immediate and register plans. Its `sites`
theorem covers every plan and register file. `agreesHandler`
checks the resulting effect at the 181 sites identified by
[SailAddition.count](SailAddSites.lean), including PC, discarded
register writes, optional NZCV updates and absence of memory effects.
The plan and caller conventions are the ones in that module.

## Reproduction

Use Kamotsu built from this checkout and the Lean 4.30.0 directory
containing `lean` and `leanchecker`. Set `src` to the `arm-v9.4-a/src` directory from sail-arm commit
`329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8`. It must contain
`instrs64.sail`, `v8_base.sail` and `prelude.sail`. Set `snapshot`
to the pinned `armv9.c.gz` from the [grouped qualification](grouped-arm64.md#sail-execution).
Run from the repository root with `kamotsu` on PATH. The small tests
use `jq` and synthetic inputs. The full audit needs `gzip` and the Arm
inputs.

```sh
d=formal/native/reconciliation
sh "$d/body_programs/test.sh"
sh "$d/sail_arguments/test.sh"
sh "$d/carry_audit/test.sh"
work=$(mktemp -d)
sh "$d/carry_body.sh" --sail "$src/instrs64.sail" \
  --snapshot "$snapshot" --lean-bin "$LEAN_BIN" \
  --out "$work/body" --controls
```

The standalone check rebuilds 13 modules, including the controls.
To include the site theorem, set `bundle` to the directory holding
the [authenticated trajectory sources](retail-trajectory.md#reproduction)
and run the following command. The reader selects the 63 dependencies
of `SailAddSites` from that bundle and the separately pinned handlers.
The 72-module run covers this dependency set, the eight body modules
and the controls. The remaining trajectory modules have their own replay.

```sh
sh "$d/carry_body.sh" --sail "$src/instrs64.sail" \
  --snapshot "$snapshot" --lean-bin "$LEAN_BIN" \
  --out "$work/sites" --controls --bundle "$bundle/trajectory.json"
```

Each run requires a fresh output directory. It writes `report.json`,
the literal inputs in `lean/CarryBodyObserved.lean`, the regenerated
controls and the per-module axiom reports. The optional `--jobs 2`
allows two independent Lean processes. No object files from the source
bundle enter the replay.

## What is checked

The [driver](carry_body.sh) uses [sail_snapshot](sail_snapshot/src/main.mkt)
to authenticate the Sail sources and both forms of the model. The
[decoder reader](sail_arguments/src/main.mkt) projects the Sail and C
tables independently for standalone replay. With a bundle, the
[audit](carry_audit/src/main.mkt) checks its digest, the twelve local
handler modules and the complete import closure before selecting the
dependencies of `SailAddSites`. The `--modules` mode returns the eight
extension sources to the decoder audit without running Lean.

The [body reader](body_programs/src/main.mkt)
locates complete definitions using [the section boundaries](body_programs/carry-sections.json), verifies label
uniqueness and forward jumps, and separates each trimmed nonempty line
into string fragments. Concatenating these fragments must recover the
whole line. The generated module contains the rows and no arithmetic
answers. The 12 Sail rows include the signature and return. Two
additional rows give the definitions of `IsZero` and
`integer_subrange` from the prelude.

| Generated function | Body rows | Global cells | Startup creates | Shutdown kills |
| --- | ---: | ---: | ---: | ---: |
| `zAddWithCarry` | 170 | 26 | 26 | 26 |
| `zIsZero` | 16 | 2 | 2 | 2 |
| `zinteger_subrange` | 20 | 3 | 3 | 3 |

The [Sail reader](CarryBodySail.lean) resolves the two integer sums,
slice, sign bit, conditionals and ordered concatenations.
The [C reader](CarryBodyC.lean) performs symbolic execution. It follows
the actual operands and both arms of the one-line flag assignments,
inlines both C helpers, follows forward jumps, and checks that cleanup
skips the fallback tuple copy. [Cells](CarryBodyCells.lean) track scope,
kind, initialization and the two tuple fields. A global must be recreated
before use. The startup and shutdown schedules must agree with its
declaration. Names of scratch cells must be disjoint across helpers.

The kernel checks both expression trees by reduction.
[The denotation](CarryBody.lean) distinguishes bit strings, mathematical
integers, signed machine integers, fixed unsigned values and booleans.
[The arithmetic proof](CarryBodyProof.lean) derives signed interpretation
from `BitVec.toInt`, proves the two carry conversions valid, and compares
the three C shifts and ORs with Sail concatenation for all 16 flag
combinations. The C tuple's upper 60 flag bits must be zero.

[Changed-input controls](body_programs/carry-edits.json) operate after file
authentication. Nine changes must produce specified, successful but
wrong results. They change source and C operands, carry interpretation,
flag assignment or packing, and both C helpers. Seven further changes
must fail the reader, covering an unsupported slice, a changed prelude,
incorrect jumps, scratch initialization and tuple copying. A consistent
local rename must preserve the generated expression.

## Scope

The theorem concerns the two concrete definitions under the restricted
readers and value semantics above. The Makoto selector, lexer and serializer
bind file bytes to Lean constants. The [report checker](body_programs/src/reports.mkt)
requires exactly one report per requested theorem and checks every listed
axiom. File authentication, decompression and process execution remain
in the Python host.
The readers specialize the pinned generator's syntax and normal control
flow. The prelude equations and tuple layout and copy routines are
checked against exact supported forms.

The runtime assumptions include initialized, distinct writable storage,
nonaliasing output and scratch cells, no concurrent or reentrant use,
successful allocation, value-preserving deep copies, accurate lengths,
and the specified integer, bit-vector and conversion primitives.
Mathematical widths are unbounded in the value model. Real lengths and
indices must fit their runtime representations. The selected sites use
32 and 64 bits. The proof does not establish GMP internals, C pointer
safety, compiler correctness, global model startup, the rest of the Sail
runtime or hardware behavior.
