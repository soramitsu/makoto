# T16 branch condition selection

A complete reset run of the original generated Arm model takes both BEQ and BNE outside an IT block. This persists when the input Z flag is reversed. The two instructions carry different conditions, and the model's own predicate distinguishes them when supplied those fields.

| RAM at 0x1000 | NZCV | Encoded condition | ConditionHolds(encoded) | __currentCond | ConditionPassed() | Next PC |
|---|---|---:|---|---:|---|---|
| 0xd001 BEQ | 0000 | 0 | false | 14 | true | 0x1006 |
| 0xd101 BNE | 0000 | 1 | true | 14 | true | 0x1006 |
| 0xd001 BEQ | 0100 | 0 | true | 14 | true | 0x1006 |
| 0xd101 BNE | 0100 | 1 | false | 14 | true | 0x1006 |

## Where the conditions differ

1. In **fetch.sail**, the instruction wrapper calls __DefaultCond after fetch. For T16 with IT[3:0] zero, it returns 0xe. The wrapper passes that value and the fetched encoding and opcode to __SetThisInstrDetails, which writes __currentCond. SPEPreExecution runs before the decoder.
2. In **instrs32.sail**, the B T1 clause of __DecodeT16 writes SEE 2852 and extracts bits 11 through 8 as cond and bits 7 through 0 as imm8. The C reader independently recovers those field arguments.
3. The first test in decode_aarch32_instrs_B_T1enc_A_txt is ConditionPassed(). In **v8_base.sail** that calls ConditionHolds(AArch32_CurrentCond()). The getter in **fetch.sail** reads __currentCond. The C backend inlines the getter into zConditionHolds(z__currentCond). For code 14 the predicate returns true for every NZCV.
4. The encoded cond argument is used in the assertion and special tests for 14 and 15. Neither affects the ordinary 0 through 13 range. When the gate succeeds outside IT, the decoder passes the signed doubled displacement to execute_aarch32_instrs_B_Op_A_txt. At PC 0x1000 with imm8 equal to 1, the branch target observed after the step is 0x1006.

The branch-taken result therefore agrees with the fetched default in both source and emission. Replacing the compiler's constant-width optimization alone has no effect on this source-level choice. Any proposed change to branch semantics needs a separate Arm source review, including the treatment of IT and reserved encodings. This audit leaves the model unchanged.

## Reproduce

Use a Kamotsu built from this checkout. The [Makoto clause reader](dispatch_clauses/README.md)
recovers all 85 T16 rows from the original source before checking the
3,584 branch encodings against [the native C reader](dispatch_decode/README.md).
The [predicate interpreter](thumb_predicates/README.md) compares the
Sail and C tables, runs all 7,168 branch paths, and checks the wrapper
links used by the generated setup theorem. To exercise it separately,
run `sh formal/native/reconciliation/thumb_predicates/test.sh` from
the repository root with `jq`, `gzip` and `shasum`.

New evidence includes these readers, the [reset reader](thumb_trials/src/main.mkt)
and the launcher. The [archive check](wrapper_records/README.md)
authenticates the original readers in the historical packet and checks
the revised readers and native packages against separate hashes.

Use the pinned unmodified 0.19 emission whose SHA-256 is ab457ba8338739e152a52cc057c2b1f256776736fba93196a8bc6d40ac839748. Set arm to the source directory containing src and c, lib to the Sail runtime, gmp to the GMP prefix, lean_bin to Lean 4.30.0's executable directory and work to private scratch. Run from formal/native/reconciliation or the evidence directory.

~~~bash
python3 -BO thumb_condition.py \
  --arm "$arm" --model "$arm/c/armv9.c" --runtime "$lib" --gmp "$gmp" \
  --lean-bin "$lean_bin" --output "$work/condition"
~~~

The default compiles a fresh model. The optional --object argument accepts a trusted local object already compiled with the C main renamed. The report records that choice and the object hash. No object code is needed for a fresh reproduction.

The recorded qualification used a fresh compilation. Its object matched the earlier build byte for byte. To audit the distributed receipt without recompiling, run from the reconciliation source directory with packet set to the unpacked Sail qualification and evidence pointing to the condition receipt.

~~~bash
sh wrapper_records/test.sh
python3 -OBS dispatch_archive.py "$packet" --condition "$evidence"
~~~

The archive audit pins report SHA-256 17725f185e75c6b107f038fbf706765039c3c93b6001756fcef12098bd8f5e37. It checks the recorded files and regenerates the Lean inputs from the authenticated source, generated model and observations.

## Additional compiler variants

The patched compiler and the stock compiler with constant folding disabled both reproduced the complete 224-row file byte for byte. This gives 672 reset trials across the original and two additional builds. The additional builds call zAArch32_CurrentCond explicitly. The [matrix host](terminal_boot.py) follows that getter to z__currentCond before rechecking the predicates. For the no-fold build it also checks the generated zZeros helper. The model object for each variant is the one recorded in its native build.json.

| Build | Condition report SHA-256 |
|---|---|
| Patched compiler | `55b916d796a6f229cf9636030a833c50aa13ccc7bbbc5f36c06c57540770cb14` |
| Stock compiler without constant folding | `389fe556f0491e9036cf65ba72cbc38ed706315603e5d5881d24e8b8275cde92` |

For an archive replay, set arm64 to the enclosing Arm qualification directory. For a live run, set native to the selected local compiler execution folder containing build.json and native/armv9.o.

~~~bash
for profile in fixed no-fold; do
  python3 -OBS terminal_boot.py --matrix --packet "$packet" --condition "$arm64/thumb/condition" \
    --profile "$profile" --archive "$arm64/compiler/$profile"
done
python3 -OBS terminal_boot.py --matrix --packet "$packet" --condition "$arm64/thumb/condition" \
  --profile fixed --native "$native" --gmp "$gmp" --out "$work/fixed-condition"
~~~

## Coverage and limits

The harness writes only RAM inputs. The twelve A64 boot instructions use MOVK to insert each NZCV value into the value written to SPSR_EL3, then ERET enters AArch32 Thumb at EL0. The harness checks the flags and IT state before the thirteenth step. Each run uses a separate process. The two direct predicate queries occur after the final register observations, with the flags unchanged.

Across 14 encoded conditions and all 16 NZCV values, all 224 branches were taken and 112 encoded predicates were false. Every trial had IT zero, __currentCond 14, branch kind 5 and SEE 2852. The observations file contains 224 rows of 14 fields in the order documented in ThumbCondition.predict. Its SHA-256 is 24cd0657255979ad24498960d90bacba28953166557afd5c9c9179a2c06aa22b.

The static readers compare the two 85-arm dispatchers over every word 0xd000 through 0xddff with initial SEE -1. They evaluate the two predicate definitions for 256 pairs of flag and condition values. For each of the 3,584 in-range words the C gate reader follows both outcomes of ConditionPassed with IT clear, checking the resulting call arguments. Actual reset execution uses imm8 equal to 1.

Lean checks the extracted setup procedures, their flag-independent default outside IT, both predicate tables, the BEQ and BNE formulas for all eight-bit immediates, all recorded rows and the disagreement count. The audit also requires seven source or C edits to change the result or be rejected, and three false Lean claims to fail. The source and tree readers, observation harness, model compiler and runtime remain trusted. The setup theorem concerns the setter and default pair. Using its result later assumes intervening calls preserve the stored condition. The native runs observe that outcome for the listed states. This comparison does not establish the behavior of every intervening call or assert a separate architectural specification.
