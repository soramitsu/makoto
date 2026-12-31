# Structured operands from Sail

Use the [grouped prerequisites](../grouped-arm64.md#reproduction) and the
[launcher](../vector_fields.sh). Set `py` to the Python interpreter containing
the pinned Capstone and Z3 packages. Set `sail` to the pinned
`instrs64.sail` and `e` to the evidence root.

```sh
d=formal/native/reconciliation
for kind in chain slices; do
  PYTHON="$py" sh "$d/vector_fields.sh" --image "$e/niuepay-vector/$kind/measure" \
    --kind "$kind" --sail "$sail" --mutations
done
```

The launcher reads one private image snapshot. The [Mach-O reader](../../image)
selects the batch and `_mk_fn7`. The [trial reader](../vector_trials/src/batches.mkt)
checks the measured batch address and digest. The
[frame reader](../timed_closure/src/frames.mkt) checks the scalar digest,
branch destination and stack depth. All selected bytes remain data.
Trusted prebuilt packages may be supplied through `PATH_CONTROLS`,
`MACHO_IMAGE`, `VECTOR_TRIALS`, `TIMED_CLOSURE`, `SAIL_MASKS` and
`VECTOR_OPERANDS`. Otherwise Kamotsu builds the packages in temporary directories.

The [native driver](src/main.mkt) creates the exact word lists from the
7,812-byte address and instruction packet. The independent
[Capstone and Z3 observer](../vector_isa.py) exposes typed operands and
the base increment for LD1R. The [Sail selector](../sail_masks) supplies
the first matching clause and its named fields. The
[operand reconstruction](src/fields.mkt) consumes each named field once,
checks constant selectors and rejects leftover fields. It computes
register aliases, immediate masks, PC-relative targets, SIMD arrangements
and indexed memory operands independently of
[Capstone normalization](src/observed.mkt).

With `--mutations`, nineteen single-bit edits preserve the selected clause
but must disagree with the original operand. Both decoders also see a BL
targeting the second scalar instruction. Their operands must agree, and
the separate callee check must reject the call. The comparison covers
decoding. Execution of the instruction semantics is checked separately.

## Portable regression

Run the stored comparison with Kamotsu from this checkout, jq, gzip and
shasum. Set `INSTRS64` to regenerate the observations with the live decoders.

```sh
sh "$d/vector_operands/test.sh"
PYTHON="$py" INSTRS64="$sail" sh "$d/vector_operands/test.sh"
```

The [assembly fixture](fixtures/operands.s) exercises all 68 supported
forms at both address layouts. Its 1,949 instructions include repeated
padding operations to preserve the original field mutation positions.
Each compressed packet holds the little-endian batch address, 1,688 bytes
of code, the scalar address and 6,108 bytes of code. The `.observations.gz`
and `.sail.gz` files contain the respective decoder replies. The uncompressed
JSON reports came from the preceding Python checker with only the linked
region selection replaced. The image digest in each report identifies the
test packet. The chain case includes all twenty controls.

To compare the instruction bytes with the assembly, run in an empty
directory with an absolute `d` and an AArch64 ELF toolchain.

```sh
clang -target aarch64-none-elf -c "$d/vector_operands/fixtures/operands.s" -o operands.o
llvm-objcopy --only-section=.text -O binary operands.o operands.bin
for kind in chain slices; do
  gzip -dc "$d/vector_operands/fixtures/$kind.gz" >packet
  { tail -c 7804 packet | head -c 1688; tail -c 6108 packet; } | cmp - operands.bin
done
```

These synthetic cases check the decoders and their comparison. The original
linked ARM64 images are required to reproduce the measured operand totals.
