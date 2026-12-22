# Arm register accessors

The [reader](register_access.py) parses all 743 Sail bitfield
declarations and 5,836 field names in the pinned model. It checks every
indexed `z_get_` and `z_update_` body in each complete C emission.
259 source types have emitted helpers. A field can be declared without
the compiler retaining a reader or an update procedure.

| Build | Getters | Updates | Managed helpers | Scratch cells | Native calls |
| --- | ---: | ---: | ---: | ---: | ---: |
| Stock Sail 0.19.0 | 1,477 | 480 | 496 | 2,482 | 219,610 |
| Repaired compiler | 1,477 | 480 | 496 | 2,482 | 219,610 |
| Stock without constant folding | 1,479 | 480 | 496 | 2,518 | 219,874 |

The control also emits `MDCR_EL2.EBWE` and `MDSCR_EL1.EMBWE` getters.
The union has 1,959 named helpers. Four readers concatenate fields,
including the two opposite orders for TTBR0 and TTBR1 IRGN. The
DBGOSLSR OSLM update deposits bit 1 at bit 3 and bit 0 at bit 0.
The no-fold implementation computes both shift distances with 108
extra statements. The reader evaluates those statements, checks
every temporary including unused upper bounds and verifies the
resulting shifts 1 and 0. The check compares full definitions under
consistent renaming of compiler temporaries and labels.

## Value and lifetime proofs

[Single ranges](RegisterSlice.lean) cover the direct mask and shift,
the wide GMP division and normalization, and the per-bit update loop.
For every valid range, `n - (m - 1ul)` has exactly the required length,
including the double wrap at `m = 0`. The loop invariant gives the
value of every bit at every iteration. The output fits the enclosing
width, so conversion back to 64 bits loses no value on the scalar path.

[Field layouts](RegisterAccess.lean) cover the complete value for reads
and the specification of each written or untouched bit for updates.
For split fields the two portions must be disjoint. Their order is
significant. [Read after write](RegisterRoundTrip.lean) recovers the
input value for every fitting register and operand. It also checks
that the high part of a concatenation fits before the C bitwise OR.
The synthesized `RegisterTable.lean` lists the actual helpers with
their widths and source intervals in 31 pages and specializes the
general theorem to each entry.

[Scratch lifetime](RegisterLifetime.lean) projects a helper schedule
onto the cell it owns. The reader checks the globals in the complete
translation unit, the startup and finish hooks, the corresponding
calls from `model_init` and `model_fini`, and each instruction using
a cell. All other textual references to these scratch names are
excluded. The two [observed sequences](RegisterCell.lean) are
reset, store, read and reset, store, replace, read. In the second
case a copied wide record has its field replaced. For any finite
sequence of these sequential helpers, including zero uses between
startup and finish, every projected prefix has a legal transition.
All reads and field replacements require a stored value. The final
state is dead. Six negative lifetime examples are kernel checked.

[Sequential composition](RegisterSequence.lean) gives a separate
arithmetic specification of a field update by splitting the old value
into high, replaced and low portions. The proof equates this result
to the generated bit loop. Every prefix of a policy selecting table
operations from its complete result history gives the same read
history and final register bank on both sides. A policy can stop or
access overlapping fields of the same key. Each selected field must
belong to the table and have the width of its register. When applying
the theorem to a specific build, select only its emitted helpers. The
two extra no-fold readers cannot be used in the optimized builds. Register
selection by the Arm implementation remains outside this proof.

The run checked seven Lean modules, 23 named dependencies and the
complete table. The reader rejected 5,873 changed bit positions,
1,488 aliases of distinct integer cells and one changed unused
bound across the three emissions.

## Native comparison

The [test generator](register_trials.py) links a separate driver to
the corresponding unmodified Arm object and the Sail runtime. The
independent oracle enumerates bit positions from low to high. Each
accessor receives zero, all ones, two alternating patterns, each
single set bit and each single clear bit. Updates also receive each
single set and clear field bit. The driver checks wide inputs remain
unchanged and verifies the wide destination length, address and range.
All 659,094 returned words agreed. The stock and repaired outputs
are byte-identical. The archived replay regenerates each input and
expected result without invoking the emulator.

## Reproduction

Set `packet` to the Sail qualification directory, `arm` to the
dispatch qualification's `arm64` subdirectory, and `root` to the
new qualification. The first command checks the archive on its own.
For a native rerun use the matching Apple Clang, LP64 GMP and Lean
4.30.0 toolchain. Set `leanbin` to the folder containing both Lean
executables and `gmp` to the GMP prefix. Use fresh output paths.
The [object build](register_objects.py) pins the three object hashes.
It also supplies the first two objects for the [barrier check](barrier-effects.md).

```sh
d=formal/native/reconciliation
python3.12 -OBS "$d/register_access.py" --packet "$packet" --arm "$arm" \
  --archive "$root/registers"
work=$(mktemp -d)
python3.12 -OBS "$d/register_objects.py" --packet "$packet" --arm "$arm" \
  --gmp "$gmp" --out "$work/objects"
fixed_object="$work/objects/fixed/armv9.o"
nofold_object="$work/objects/no-fold/armv9.o"
stock_object="$work/objects/stock/armv9.o"
python3.12 -OBS "$d/register_access.py" --packet "$packet" --arm "$arm" \
  --objects "$fixed_object" "$nofold_object" "$stock_object" --gmp "$gmp" \
  --lean-bin "$leanbin" --jobs 3 --out "$work/registers"
```

## Scope

The reader and runtime-to-operation mapping are trusted. The proof
assumes the usual nonnegative GMP integer semantics, fresh successful
allocation, storage separation, valid arguments, no external access
to scratch and no interleaving within a helper. The bitfield templates
are separate from the machine's register selection and access checks.
Storage safety inside GMP, allocation failure, call-site provenance,
hardware ordering and general instruction execution remain open.
The stock counterexamples in the [decode wrapper](thumb-reset.md)
are independent of these accessor results.
