# RS16 geometry and recovery

Run from the Makoto workspace root with Python 3.11 or later, a C11 compiler
and the pinned `libraries/iroha_primitives` Git object. To reproduce the
Apple ARM64 run, use the same [compiler settings](../../../../docs/native-proof-tasks.md#library-host-effects)
for both tools in a fresh target directory.

```sh
cargo build --release --locked --offline -p kamotsu -p makotoc
python3 -B libraries/studies/host-callers/rs16/check.py --sanitize --controls
```

Pass `--kamotsu PATH --makotoc PATH` for a separate target directory.
Omit `--sanitize` on other hosts. The [runner](check.py) verifies the
pinned upstream tree and the [trial patch](../sources.toml) and runs in a
temporary directory with the evidence cache disabled and Lean hidden.

## What is checked

* **Isolated release.** The 0.2 library contains all seven public functions,
  their private helpers and the complete specification. It leaves the six
  named upstream test functions in the [full linked trials](../README.md).
  An unexpected test list stops extraction. All 486 obligations must replay,
  all 14 examples must pass in each requested mode and the unreviewed
  Ofuda must verify with no assumptions or capabilities. The locked rebuild
  must reproduce all 489 files including the lock.
* **Negative cases.** The controls change a lookup-table bound, reject a
  product that fits exactly, miscount stripes and check a row against the
  wrong offset. Each must reopen the expected postconditions with K0201
  and retain the item's original obligation inventory.
* **Encoded bytes.** The [comparison](compare.py) links the C emitted by
  `makotoc` to a small adapter. A Python implementation uses arbitrary
  precision integer division for geometry and elimination of a Vandermonde
  matrix over GF(2¹⁶) for parity. It checks five pinned Rust vectors before
  testing recovery, padding, extra rows, insufficient input, scratch space
  and byte preservation outside the output. The inventory includes 3,053
  shapes, 9,478 range queries, 190 compact mask cases, 320 wide mask cases
  and 364 corruptions of surplus rows. The wide cases use all 64 masks for
  four data and two parity rows at widths 2, 8,190, 8,192, 8,194 and
  262,144 bytes.

## Independent arithmetic model

Use the repository's Lean toolchain separately from the release. From
the workspace root, run

```sh
work=$(mktemp -d)
cp libraries/studies/host-callers/rs16/Rs16Geometry.lean "$work/"
cd formal/lean
toolchain=$(lean --print-prefix)
cd "$work"
export LEAN_PATH="$PWD"
"$toolchain/bin/lean" -DwarningAsError=true -o Rs16Geometry.olean Rs16Geometry.lean
"$toolchain/bin/leanchecker" Rs16Geometry
```

[Rs16Geometry.lean](Rs16Geometry.lean) proves that the two-limb multiplication
model returns the exact product for a representable word and reports overflow
otherwise. It relates the capacity and terminal-row equations to the previous
ones, bounds the workspace and shows that each in-range chunk lies inside a
representable encoding. A bit-vector proof covers the change from shift
and polynomial reduction to checked doubling for every 16-bit input.

The model assumes the displayed arithmetic equations and word widths.
It does not extract the implementation from Core or establish recovery
correctness for arbitrary codewords. The native obligations and the
differential comparison answer those separate questions only to the extent
of the contracts and inputs above.
