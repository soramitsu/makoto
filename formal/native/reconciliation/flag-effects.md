# Three A64 flag updates

[The Sail reader](flag_group/src/sail.mkt) starts from the pinned Sail sources and
the repaired compiler emission. It compares the complete feature guards
and wrappers, reads the four source equations or the single carry
assignment, and [symbolically executes](flag_group/src/execute.mkt) the C bodies
in statement order.
It accepts unsigned 64-bit loads, stores, bitwise operations and the
masked complement on this path. A local must be initialized before use.
An unrecognized operation or a different store order fails the check.

| Word | Instruction | Selector sequence | Feature |
| --- | --- | --- | --- |
| `0xd500405f` | AXFLAG | 66 | FlagM2 |
| `0xd500401f` | CFINV | 123 | FlagM |
| `0xd500403f` | XAFLAG | 703 then 1030 | FlagM2 |

[FlagRetry](FlagRetry.lean) starts in the [decode wrapper](top-control.md)
at address 12 with A64 encoding, condition 14, no pending error and a
nonhalted processor. The direct cases enter their handler with argument
zero. XAFLAG first selects the MSR-immediate decoder with arguments
`[1,0,0]`. The audit checks its first three alias tests through the
exception exit. The second test raises `Error_See("XAFLAG")`. The
wrapper consumes that error and selects the final handler. The retry
model observes the exception kind and abstracts its message.

The [generated](flag_group/src/emit.mkt) `FlagWrite.lean` proves three results per word. The two
selectors reach the same ordered calls. The emitted stores to NZCV agree
with the Sail equations for every tuple of one-bit inputs. The composed
outcome is undefined with unchanged flags if the required feature is
absent and yields the specified new tuple otherwise. The
[feature initialization theorem](feature-bank.md) supplies the read
from the Boolean vector. Four further Lean examples distinguish three
edited C expressions and a missing retry.

## Native observations

The [driver](flag_group/src/reset.mkt) starts a fresh process and calls the system initializer.
It executes MOVZ, MOVK and MSR NZCV to establish each of the 16 inputs
before each word. All 48 runs of the repaired object returned normally.
All 56 fields before and after the update were checked, including
the prior opcode, PC transition from 12 to 16, final selector, exception
status and four flag values. These native trials use enabled features.

## Reproduction

Use absolute paths. Set `packet` to the prior Sail packet, `arm` to the
dispatch packet's `arm64` directory, `root` to the current packet and
`work` to an empty directory. For a fresh check, build `fixed_object`
as in [the register guide](register-access.md), set `leanbin` to the
Lean 4.30.0 bin directory and `gmp` to the GMP prefix. Use the matching
Apple toolchain. Use Kamotsu and Makotoc built from this checkout.
The shell launcher stages files and runs the requested processes. The
C parser is [a Makoto reader](control_syntax/src/main.mkt). The local test exercises small
fixtures. Archive mode checks the saved evidence without running Lean
or the emulator. The final command rebuilds the proof and native driver.

```sh
d=formal/native/reconciliation
sh "$d/flag_group/test.sh"
sh "$d/terminal_boot.sh" --flags --packet "$packet" --arm "$arm" \
  --archive "$root/flag-effects"
sh "$d/terminal_boot.sh" --flags --packet "$packet" --arm "$arm" \
  --lean-bin "$leanbin" --object "$fixed_object" --gmp "$gmp" \
  --out "$work/flag-effects"
```

The measured run added `--checked DIR` to reuse the 89 local parent
objects from the cold [barrier build](barrier-effects.md) after matching
their regenerated source files. The two new modules passed Lean and
`leanchecker`. A fresh check without that option recompiles every parent.

## Port comparison

The original and Makoto readers agreed on the flag cases and rejected
70 edits to source and generated code, 78 edits to expression inputs
and 116 changes to observations or reports. Lean and `leanchecker`
rechecked both modules using the 89 parent objects. The fresh builds
matched on all three output files, including the 48 native observations.
The comparison used a private derivative of the historical C emission
described in the [barrier comparison](barrier-effects.md), with further
source location corrections. Both drivers refused that build and its
report under the published pins. The exact archived inputs were
unavailable.

## Limits

The statement concerns projection through the handler, with feature
queries that return normally and without side effects on NZCV. The
source and C readers, the operation model, successful allocation,
exception copying and the projection of native state remain trusted.
The proof does not extend to fetch, post-handler execution, the rest
of MSR or the physical processor.
