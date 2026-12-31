# RS16 geometry and recovery

Run from the Makoto workspace root with a C11 compiler and an export that
contains `iroha_primitives`, made with `--original` as in the
[trial instructions](../README.md#reproduce-the-trials). To reproduce the
Apple ARM64 run, use the same [compiler settings](../../../../docs/native-proof-tasks.md#library-host-effects)
for both tools in a fresh target directory.

```sh
cargo build --release --locked --offline -p kamotsu -p makotoc
sh libraries/studies/proofs.sh "$work/proofs"
sh libraries/studies/host-callers/rs16/check.sh target/release/kamotsu "$work/proofs" "$work/iroha_config" \
    --sanitize --controls
```

Omit `--sanitize` on other hosts. The [runner](check.sh) verifies the
pinned upstream tree and the [trial patch](../sources.toml) and runs in a
temporary directory with the evidence cache disabled and Lean hidden.

## What is checked

* **Isolated release.** The Makoto 0.2 trial contains all seven public functions,
  their private helpers and the complete specification. It leaves the six
  named upstream test functions in the [full linked trials](../README.md).
  An unexpected test list stops extraction. All 600 obligations must replay,
  all 14 examples must pass in each requested mode and the unreviewed
  Ofuda must verify with no assumptions or capabilities. The locked rebuild
  must reproduce all 603 files including the lock.
* **Negative cases.** Seventeen edits must produce exactly 24 K0201
  failures across 22 distinct obligations. Two offset edits each reopen
  the same two `locate_chunk` postconditions.
  The geometry edits change a table bound, product overflow, stripe count,
  shape validation, terminal width, the chunk limit and four offset checks.
  Five edits change the field polynomial, multiplier, inversion exponent
  and two plan acceptance conditions. Allowing marker 2 reopens a loop
  invariant in `prepare`. Ignoring a failed `prepare` call reopens the
  marker assertion in `reconstruct`. Each edit must retain the item's
  original obligation IDs and classes and reopen only the expected goals.
  A separate control zeros the weights in a bounds certificate for
  `denominators` and recomputes its address. Verification must reject
  the arithmetic with K0207.
* **Encoded bytes.** The [comparison](compare.mkt) compiles the module
  together with an [independent reference](reference.mkt). The reference
  uses 128-bit integer division for geometry and elimination of a Vandermonde
  matrix over GF(2¹⁶) for parity. It checks five pinned Rust vectors before
  testing recovery, padding, extra rows, insufficient input, scratch space
  and byte preservation outside the output. The inventory includes 3,053
  shapes, 9,478 range queries and 3,260 rejections of inconsistent shapes.
  It also covers 190 compact mask cases, 320 wide mask cases and 364
  corruptions of surplus rows. The wide cases use all 64 masks for
  four data and two parity rows at widths 2, 8,190, 8,192, 8,194 and
  262,144 bytes. The comparison also exercises all 256 supported data and
  parity dimensions with 1,279 recovery masks. It checks the first and last
  possible sets of consecutive sources, every row supplied, one missing
  source too many and a bit above the last row when it fits in the mask.

Run the comparison alone with a package that holds `src/rs16.mkt` and with
`conformance/rs16_vectors.txt` of the same `iroha_primitives` export.

```sh
sh libraries/studies/host-callers/rs16/compare.sh PACKAGE VECTORS
```

`BIN` names the Makoto tools. The default build [leaves out](../plain.awk) the
contracts and loop invariants of a scratch copy, as a release does. With
`CHECKED=1` it evaluates them all, and `SANITIZE=1` adds the address and
undefined behavior sanitizers.

## Linked assertions

The complete module replays 617 of 624 obligations, including 17 of 24 in
the six original tests. The previous trial replayed 593 of 601. Seven test
assertions about codeword reconstruction, parity checks, padding and
column recovery remain open.

The new proof establishes that `reconstruct` rejects the marker array
`[2u8, 1]` in the original one-byte payload test. For any stripe, a
successful `prepare` call guarantees that each of its `k + m` markers is
either 0 (missing) or 1 (supplied). When at least one stripe exists, the
public `reconstruct` contract guarantees this property for the first stripe
on success. The proof preserves it through the remaining loop iterations.

The terminal chunk assertion covers a 13-byte payload with two data rows,
two parity rows and a maximum row width of four bytes. Chunk 7 occupies
bytes 28 through 31 and chunk 8 is absent.

The `chunk_range` contract checks the entire supplied shape against the
dimensions computed from the payload, data and parity counts, and maximum
row width. A mismatched shape or an index outside the chunk count returns
`None`. The offset calculation uses the maximum row width for every
preceding stripe. Within the selected stripe it uses the terminal width
only for the last stripe. A row ending exactly at the encoded length
fits. The controls separately check that case and a row crossing the limit.

The field contracts specify reduction by the primitive polynomial, the
16 multiplication steps and exponentiation to 65,534. The plan contracts
specify which dimensions and masks succeed and the returned plan metadata.
The recovery loop counts up to the first `k` supplied rows, while the next
phase builds interpolation tables for the other rows. The source proofs
leave the table contents and general recovery result unspecified.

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

## Field multiplication

[Field.lean](Field.lean) compares the 16-bit `multiply` recurrence with
carryless multiplication over unbounded polynomials. Bit `i` represents
the coefficient of Xⁱ. The reference product XORs a full shifted copy of
the multiplicand for each set multiplier bit. `carryless_complete` proves
that a 16-bit multiplier contributes no further terms after 16 steps.

`prefix_correct` relates the accumulator, current multiple and remaining
bits to that product after every step. `product_correct` proves that for
every pair of 16-bit inputs the returned word is the unique remainder
modulo X¹⁶ + X¹² + X³ + X + 1 (`0x1100b`). The proof uses the leading
coefficient of every nonzero multiple of the modulus to establish uniqueness.

The model assumes the unsigned word operations and the equations for
`times_x` and `multiply` in `rs16.spec.mkt`. It does not connect those
equations to compiled Core or prove irreducibility, inversion or recovery.
The module uses only Lean's standard library. From the workspace root, run

```sh
work=$(mktemp -d)
cp libraries/studies/host-callers/rs16/Field.lean "$work/"
cd formal/lean
toolchain=$(lean --print-prefix)
cd "$work"
export LEAN_PATH="$PWD"
"$toolchain/bin/lean" -DwarningAsError=true -o Field.olean Field.lean
"$toolchain/bin/leanchecker" Field
printf 'import Field\n#print axioms Rs16Field.product_correct\n' | "$toolchain/bin/lean" --stdin
```

Lean 4.30.0 reports only `propext`, `Classical.choice` and `Quot.sound`
for `product_correct`.
