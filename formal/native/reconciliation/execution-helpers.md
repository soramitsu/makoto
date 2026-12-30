# Helper values at execution entry

[The argument reader](operand_inventory/src/main.mkt) takes the complement of the
[operand](execution-operands.md) and [dimension](execution-dimensions.md)
inventories. Of its 5,848 positions, 372 have a helper or an unspecified
value as their outer operation. They occur at 340 static call sites in
236 decoders. The scope here is the value of an argument at matching
writers in the repaired model. An unreached call contributes no argument.

| Source of the argument | Positions | Relation |
|---|---:|---|
| Current rounding from FPCR | 104 | Equality |
| Explicit FP rounding selectors | 40 | Equality |
| Register shifts, extensions and shift decoding | 50 | Equality |
| A32 and Thumb immediate expansion | 22 | Equality |
| AdvSIMD expansion | 22 | Equality or matched exit |
| VFP expansion | 11 | Equality or rejected width |
| Signed and unsigned byte interpretation | 20 | Equality |
| Incoming PSTATE carry | 1 | Equality |
| Unspecified integer | 94 | C chooses zero |
| Unspecified shift type | 8 | C chooses `SRType_LSL` |

This leaves 270 positions independent of unspecified values. The other
102 satisfy one-way refinement under the interpretation of Sail
`undefined` as a choice of any inhabitant of the declared type. Of the
94 integer arguments, 72 use `undefined` directly and 22 call
`__UNKNOWN_integer()`. The witnesses also work simultaneously. A
different legal integer or shift choice can disagree with the emitted
value. No claim of equality for arbitrary choices follows.

## From source to values

[The packet host](operand_proofs.py) checks the pinned Sail input files,
the repaired C digest, the feature bank, dispatch slices, entry
signatures, operand writers and runtime. It re-reads the source and
C binding at each position. The [Makoto rule reader](reply_rows/src/helper_rules.mkt)
matches both recovered trees with the pinned row and checks the parameter
carrier, selector slices, explicit choices and width guards. The
[table writer](reply_rows/src/helper_tables.mkt) checks the partition,
preserves the first use of each rule and wire, and constructs the
[Lean module](reply_rows/HelperRows.lean.in). The emitted `positions.json` contains
`[decoder, call, argument]` triples with both numbers zero-based.
`rules.json` gives the corresponding Lean terms in the same order.
`deterministic.json` and `choices.json` partition the triples. No
classification is inferred from the decoder name alone.

[The Makoto reader](helper_syntax/src/main.mkt) parses 19 pairs of Sail
and generated C definitions and seven more C definitions. The
[paired evaluator](reply_tables/README.md) in `immediates` mode
follows C labels, temporary assignments and result pointers. It treats
bitstrings as lists of bits, numbered from the low end. Immediate data
bits can be copied or inverted. Control expressions that require an
unknown data bit fail. The emitted `projection.json` records the enum
order and separate source and C results for each table entry.

* The five enum helpers have 24 input cases in total. The FP rounding
  encodings differ between `FPDecodeRM` and `FPDecodeRounding`. The
  reader checks bits 23 and 22 of FPCR for all four values, all 128
  Sail implementation choices and symbolic contents of every other
  bit. Both interpretations of all 256 byte values are checked.
* Each of A32 and Thumb expansion uses 32 cases for the upper five
  input bits, retaining the lower seven as symbols. The incoming carry
  has a separate symbol. It may affect a tuple's other component, but
  it cannot occur in the resulting immediate.
* The three VFP patterns have widths 16, 32 and 64. The two SVE
  decoders reject size field zero before shifting eight. The fixed
  FMOV decoder rejects field two and uses 32, 64 and 16 for fields
  zero, one and three. The pinned `HaveFP16Ext` is true.
* AdvSIMD expansion covers both values of `nRW`, both operations and
  all 16 modes with eight independent data bits. It runs all 16
  assignments of the [four AA64EL features](feature-bank.md) at
  indices 4 through 7. Three distinct banks of 32 patterns suffice.
  With operation one and mode 15, AArch32 raises
  `Error_ReservedEncoding`. The C path sets the pending flag and
  branches out before the caller can consume the dummy return.
  In AArch64 state with all four features absent this case instead
  reaches a failed assertion. This inconsistent state is classified
  separately. Neither outcome supplies an argument.

[ExecutionHelpers.lean](ExecutionHelpers.lean) proves that arithmetic bit
selection, complement and assembly agree with test-bit, shift and OR
operations. It handles split selectors, FPCR extraction, width selection,
feature tests, numeric conversion and unspecified values. For the
generated 26 rule shapes, `HelperRows.lean` proves equality of the two
extracted tables, validity of every site and absence of missing entries.
`fixed_value` holds for any incoming opcode, FPCR, carry, feature bits,
mode and unspecified values at deterministic sites. `allowed_value`
exhibits an admissible source choice at all 372 positions. These theorems
work on the projections.

## Native check

[The native driver](operand_trials/README.md) links the complete
pinned repaired Arm object and checks 34,353 little-endian 64-bit
observations against the source projection. It runs after model and
system initialization in one process. It checks 24 explicit enum
results, one default shift type, 264 FPCR cases, 512 byte conversions,
16,384 A32 and Thumb results across both carry inputs, 768 VFP
values and widths, 16,384 AdvSIMD outcomes, and all 16 AA64EL masks.
For each of 256 reserved encodings the driver verifies the exception
flag and tag, clears the flag, and records zero in place of a missing
value. The invalid architecture assertion is checked symbolically.
The driver never treats its process terminating as a successful test.

Trusted inputs include the host readers, the Makoto parser and evaluator, the
Sail typecheck, correct dispatch and writer pairing, matching register
observations at the read, a clear exception flag on entry, and live
storage with the mathematical behavior of the pinned Sail runtime and
LP64 GMP conversions. The audit does not derive arbitrary decoder
reachability, prove the runtime or memory model, or relate subsequent
instruction execution. Native observations provide a separate check on
the linked object. Full Sail-to-C equivalence and general S1 soundness
remain separate obligations.

## Reproduction

Use Kamotsu from this checkout. From `formal/native/reconciliation`,
run `sh helper_syntax/test.sh`, `sh reply_tables/test.sh`, `sh reply_rows/test.sh` and
`sh operand_trials/test.sh` for the portable parser, table and observation
checks. The reference to the earlier Python reader in the introductory
comment of [ExecutionHelpers.lean](ExecutionHelpers.lean) is part of the
archived proof bytes.

From `formal/native/reconciliation`, set `packet` to the extracted Sail
qualification, `arm` to the dispatch qualification's `arm64` directory
and `root` to the retry qualification containing `execution-operands`,
`execution-dimensions` and `feature-bank`. For a fresh run, use the
pinned `armv9.o` from the repaired rebuild, the GMP prefix, Lean 4.30.0
with `leanchecker`, and a new output directory. The native executable
digest is specific to the qualified Darwin arm64 toolchain.

```sh
ulimit -S -s 65520
python3.12 -OBS operand_proofs.py --run-helpers --packet "$packet" --arm "$arm" \
    --root "$root" --out "$out" --lean-bin "$leanbin" \
    --object "$object" --gmp /opt/homebrew/opt/gmp
python3.12 -OBS operand_proofs.py --run-helpers --packet "$packet" --arm "$arm" \
    --root "$root" --archive "$out"
```

The first command runs Lean and `leanchecker` on three modules. It
audits 41 declarations including 21 from the earlier argument proof.
Both commands reject a changed C tree at every position and 30 edits
to source and C helper bodies or width guards. Offline replay rebuilds
the projections, tables, proof sources, harness and expected observations
and checks all archived bytes against the sealed report. It uses the
archived proof logs and native output without invoking Lean or Clang.
