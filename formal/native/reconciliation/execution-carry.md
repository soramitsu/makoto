# Paired A32 and Thumb immediate results

The [write inventory](execution-writes.md) contains 17 calls that take
both components of an expansion. Eight A32 and nine Thumb decoders pass
the carry in argument zero and the 32-bit immediate in argument one or
two. These 34 positions are already in the 2,810 write positions.
The extension supplies the two values previously assumed for each
pair. It adds no positions to the inventory.

## Source and generated C

[The Makoto reader](reply_rows/src/main.mkt) checks both histories for a transfer
on the same Sail line at the same execution call. It compares the
Sail tuple order with the actual C tuple construction, copies and
assignment order. It checks the input fields, carry read and the four
normalized write traces against the original source, the repaired C
and the pinned parent packet. Trace 27 returns A32 carry and 28 the
A32 immediate. Trace 29 returns Thumb carry and 30 the Thumb immediate.

The [Makoto evaluator](reply_tables/README.md) in `carry` mode follows the Sail and C
definitions of `A32ExpandImm_C`, `T32ExpandImm_C`, `Shift_C` and `ROR_C`.
Each language yields 128 patterns across the two expansions, both values
of the input carry and 32 values of the high five bits. The low seven
bits remain symbolic. Each pattern has a 32-bit immediate and a one-bit
carry. The no-rotation paths preserve the input carry. When rotating,
the carry comes from the high bit of the result.

[ExecutionCarry.lean](ExecutionCarry.lean) proves that the input fits
12 bits, the table index selects the upper five bits without wrapping,
and both fields fit their declared widths. It combines the arithmetic
and bitwise [assembly theorem](execution-helpers.md) with the existing
write traces. `CarryRows.lean` instantiates the result with the separate
source and C patterns. Its `every_site` theorem computes the same
argument and winning ordinal on either side. The later write at ordinal
one replaces any source initializer. If the common outer condition is
false, neither side supplies an argument in the trace.

The original assumptions about a common opcode, `ConditionPassed`,
PSTATE.C at the read, successful storage operations and mathematical
runtime primitives remain. The value result applies at corresponding
transfers. Other decoder checks can still block the call. This proof
does not establish that both decoders get there on every input. The
Makoto projections and host site binding are trusted.

## Evidence and reproduction

`positions.json` contains the 34 zero-based decoder, call and argument
triples. Each `sites.json` row gives decoder, call, immediate argument,
carry argument and Thumb flag. `patterns.json` holds both projections.
The native test calls the unmodified tuple helpers in the linked, repaired
Arm object for both input carries and all 4,096 immediates. For each
input it records A32 then Thumb. Each of the 16,384 pairs consists of
two little-endian 64-bit values, immediate first. The driver rejects a
pending exception or a high bit outside the declared width.

The [native renderer](operand_trials/src/wire.mkt) checks the paired
tables and expands them into 262,144 expected bytes. With Kamotsu from
this checkout, run `sh reply_rows/test.sh`, `sh reply_tables/test.sh` and
`sh operand_trials/test.sh` from this directory to test the bindings,
proof source, wire tables and observation buffers on synthetic inputs.
The [packet host](operand_proofs.py) authenticates the parent inputs,
calls the generated-token checker and runs the selected replay.

From `formal/native/reconciliation`, use the extracted Sail packet,
dispatch `arm64` directory, retry qualification root, original write
packet, rebuilt repaired `armv9.o`, Lean 4.30.0 tools and a new output
directory. Native replay requires the qualified Darwin arm64 toolchain.

```sh
ulimit -S -s 65520
python3.12 -OBS operand_proofs.py --run-carry --packet "$packet" --arm "$arm" --root "$root" \
    --writes "$writes" --object "$object" --gmp /opt/homebrew/opt/gmp \
    --lean-bin "$leanbin" --out "$out"
python3.12 -OBS operand_proofs.py --run-carry --packet "$packet" --arm "$arm" --root "$root" \
    --writes "$writes" --archive "$out"
```

Fresh replay runs Lean and `leanchecker` on six modules, with 70 audited
declarations including 11 new ones. Both modes reject 34 swapped
trace indices, eight edited helper bodies and six changed tuple
transfers. Offline replay reconstructs the expected native observations
and the proof sources and compares the entire packet, including archived
logs, against its pinned report.
