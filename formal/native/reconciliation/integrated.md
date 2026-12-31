# Joint Arm runtime repairs and the constraint policy

The two candidate Armv9.4-A emulators start at the same [repaired dispatch
translation](dispatch.md). Both use the same pinned Sail 0.19 runtime sources
with the arithmetic right shift fix. The first build uses positive copy and
set choices and preserves the original constraint stub. The second also
specializes nine replies to `ConstrainUnpredictable`. These are local
qualification builds. No installed compiler, production runtime, released
receipt or older qualification changed.

## Rebuild the candidates

Run from the repository root on the pinned Apple arm64 toolchain.
Use absolute paths to GMP and the Lean 4.30.0 bin directory. The earlier
[continuous execution guide](regenerated-run.md) lists the tool versions
and the extra Python dependencies needed for a new retail execution.
The portable replay below uses Python 3.12 and matching Kamotsu and makotoc binaries built from this checkout.

```sh
q="$PWD/target/services-02"
d="$PWD/formal/native/reconciliation"
packet="$q/qualification-sail-20261221"
arm="$q/qualification-dispatch-20261221/arm64"
inner="$q/qualification-inner-20261221"
effects="$q/qualification-effects-20261221"
archive="$q/qualification-integrated-20261222"
work=$(mktemp -d)
gmp=/opt/homebrew/opt/gmp
leanbin=$(lean --print-prefix)/bin
ulimit -S -s 65520

arm_check() {
  script=$1
  shift
  python3.12 -OBS "$d/integrated_$script.py" --packet "$packet" --arm "$arm" "$@"
}
arm_check build --gmp "$gmp" --build "$work/joint" --out "$work/build"
python3.12 -OBS "$d/integrated_build.py" --run-policy --packet "$packet" --arm "$arm" \
  --gmp "$gmp" --build "$work/selected" --out "$work/policy"
python3.12 -OBS "$d/integrated_build.py" --trials --packet "$packet" --arm "$arm" \
  --gmp "$gmp" --build "$work/joint" --effects "$effects" \
  --inner "$inner" --out "$work/trials"
python3.12 -OBS "$d/integrated_build.py" --policy-trials --packet "$packet" --arm "$arm" \
  --gmp "$gmp" --build "$work/selected" --effects "$effects" \
  --inner "$inner" --out "$work/policy-trials"
```

[The joint build](integrated_build.py) checks the complete source inventory,
all 15,387 indexed C definitions, the intervening bytes, the two changed
functions and their callers. The runtime patch changes `lib/sail.c`. The
[policy build](constraint_guards/README.md) adds a switch in just one generated
function. The build receipts contain the three review patches. Apply
`build/choices.patch` and `build/arith-shiftr.patch` first against
`armv9.c` and `lib/sail.c`, then `policy/constraints.patch` for the
second build. Applying these independently to fresh inputs and byte
comparing both stages reproduced the compiled source files.

Each build writes a standalone `armv9` emulator, its input source and the
complete `armv9.o`. The link checks the object and runtime identities.
The [joint trial checker](joint_trials/README.md) assembles the probes and
compares the answers for each linked driver. The distribution archive contains
evidence and recipes and does not require executing stored programs.

## What the runtime changes establish

* The [shift and memory proofs](integrated_proof.md) cover all 8,448 A32
  ASR selectors, all ten selected MOPS loop arms, wraparound and destructive
  overlap, ordered effects, termination and the first fault. These proofs
  use the stated GMP, storage, budget and memory contracts.
* The [memory trials](integrated-memory.md) run the original linked execution
  functions from reset, with a separate observer for memory events. Both
  passed 1,536 programs through 40 selectors. The second build also passed
  2,112 negative programs. The SETG result does not establish physical
  allocation tag writes.
* Both passed the earlier 134,500 enabled and 410 disabled count, vector,
  predicate, single-loop and search trials, 77,680 A32 normal cases, 448
  PC writes, 606 in-range conversions and nine out-of-range controls.
  On the first build 28 User returns reproduce the old assertion. On the
  second all 28 raise the expected `Undefined` with the expected exception
  payload and location. PC, PSTATE, branch indication and the 31 GPRs
  are checked. System and Hyp add 28 direct helper calls each. Only EL0
  supports AArch32 on this model, so the latter tests start inside
  `ALUExceptionReturn`.
* The [constraint reader](constraint_guards/README.md) resolves the two
  enums, checks the switch, equality helper, fallbacks and every
  short-circuit test, including the operand and the source location of
  `sail_assert`. [Lean](IntegratedPolicy.lean) checks equivalence of
  the comparisons for every reply and admission of the selected reply
  at all 277 guarded sites. The old default fails the membership test
  at 194 sites if reached. Eight keys take `UNDEF`, and the two
  `LS64UNSUPPORTED` sites take `FAULT`. The other 70 keys retain
  `NONE`. The probe covers all 79. For the 11 unguarded calls the reader
  checks the key counts and unchanged fallback only. Some default
  branches themselves return undefined results. The ALU restore branch
  denotes a request to start with `SPSR_read(32)`. Reading SPSR,
  completing a privileged return and exception entry remain separate.
* The [FP decoder check](conversion_decoder/README.md) reads all 14 clause masks,
  checks first-match routing with ten free register bits, compares the
  generated FPSIMD group and checks all 56 sites. A separate probe replaces
  only the execution body with an argument recorder. From
  `__DecodeA64_DataProcFPSIMD`, 129 fixed upper patterns, four rounding
  controls, two JSCVT settings and 1,024 register pairs give 1,056,768
  cases. Of these, 380,928 raise undefined before the call. There are
  40 reached sites. All 14 static 128-bit calls and the 16- and 32-bit
  JS calls are absent. [The decoder proof](IntegratedFloat.lean) checks
  all recorded classes and execution width assertions for both merge
  settings. MOV uses the observed choices TIEEVEN and false for two
  unspecified fields. [Full-object trials](integrated-float-trials.md)
  check the arithmetic separately.

## From decoding to the normalized execution result

[The Makoto comparison](joint_projection/src/main.mkt) byte-compares all 3,909
decoder and 2,573 execution definitions across the original translation
and both candidates. It repeats the Sail and C graph extraction, the
64 count-family comparisons and the 2,509 value comparisons, including
the generated Lean table. This allows a common table of 11,235 calls.
Any reader bug still affects what that table means.

[The policy proof](binding_tables/src/main.mkt) rebuilds the read tables used
by the decoder and operand banks. Six of seven decoder constants and
four of five operand constants change. The old single-reply lemma has
been replaced by a per-key domain check. The new proof uses
[one-step execution](IntegratedMachine.lean) of the normalized
control stack. Loop tests compare signed indices to inclusive bounds.
On a raise or abort the machine discards pending operations, including
the back edge. Under the primitive model laws every finite step prefix
matches, and the final state is unique. The result covers all 1,500
distinct normalized programs, with 3,133 loop nodes in 1,940 targets.
It includes the projected budget events in the memory programs.

[Dispatch](IntegratedDispatch.lean) retains the decoder index, site
label, operand count, actual arguments and caller exit. It separates
the 64 count bodies from the 2,509 general rows. The [local proof
obligations](IntegratedBridge.lean) suffice to relate concrete executions
to the step machine. They require concrete call paths, a loading relation,
simulation of individual transitions and a return observation. Those
obligations have yet to be proved for the actual C semantics. Normalized
agreement and load/return contracts cannot certify raw Sail or C readers,
the runtime, native compilation, pointer lifetimes or a complete observer.
A fixed resolution of undefined choices also does not prove equality of
all nondeterministic behaviors.

```sh
python3.12 -OBS "$d/effect_graph.py" --joint --packet "$packet" --arm "$arm" \
  --effects "$effects" --inner "$inner" --out "$work/correspondence"
python3.12 -OBS "$d/integrated_build.py" --run-policy --packet "$packet" --arm "$arm" \
  --constraints --lean-bin "$leanbin" --out "$work/constraints"
sh "$d/operand_proofs.sh" --run-policy --packet "$packet" --arm "$arm" \
  --effects "$effects" --lean-bin "$leanbin" --out "$work/lookup"
arm_check proof --effects "$effects" --lean-bin "$leanbin" --out "$work/proof"
python3.12 -OBS "$d/integrated_proof.py" --run-memory --packet "$packet" --arm "$arm" \
  --effects "$effects" --lean-bin "$leanbin" --gmp "$gmp" \
  --build "$work/joint" --policy-build "$work/selected" --out "$work/memory"
python3.12 -OBS "$d/integrated_float_trials.py" --run-decoder --packet "$packet" --arm "$arm" \
  --effects "$effects" --lean-bin "$leanbin" --gmp "$gmp" --out "$work/float"
arm_check float_trials --lean-bin "$leanbin" --gmp "$gmp" --build "$work/joint" \
  --policy-build "$work/selected" --out "$work/float-trials"
```

## Uninterrupted retail execution

Use jq and Kamotsu built from this checkout. The [Makoto checker](retail_views/README.md)
rebuilds the two manifests and reports, checks the stream inventory and
hashes, and verifies the counters from the independent runner. Run its
portable fixture with `sh "$d/retail_views/test.sh"`.

Use the earlier retail evidence tree at `$q/niuepay-machine` and set
`UNICORN_SDK` to the Unicorn 2.1.4 directory that contains `include/unicorn`
and `lib`. Only `--retail` calls the existing Unicorn and trace observer in
[regenerated_run.sh](regenerated_run.sh). Each invocation checks
the source ledger, boot image and prior run. The continuous recorder
links the stated object with instrumented runtime callbacks. No reference
instruction packets steer execution. After the child exits the replay
compares each packet, the 33 checkpoint responses, PC traces, memory
events, branch samples, control bytes, initial register bank and result.

```sh
UNICORN_SDK="$sdk" sh "$d/integrated_runner.sh" --retail --evidence "$q" --build "$work/joint" \
  --gmp "$gmp" --out "$work/retail"
UNICORN_SDK="$sdk" sh "$d/integrated_runner.sh" --retail --evidence "$q" --build "$work/selected" \
  --policy --gmp "$gmp" --out "$work/policy-retail"
sh "$d/integrated_runner.sh" --observations --packet "$packet" \
  --records "$work" --out "$work/observations"
```

Both executions matched all 20,069,979 instructions and 1,303,714,456
packet bytes. Both ended at `0x340000000` with branch type `RET`.
For a full replay from the separate recordings, use the first two
commands with `--archive` in place of `--out` and omit `--build` and
`--gmp`. Keep `--policy` for the second run. This still requires the
earlier retail tree and Python environment. To check the archived
observation manifests alone, run

```sh
sh "$d/integrated_runner.sh" --observations --packet "$packet" \
  --archive "$archive/retail"
```

Add `--records "$records"` to compare both private recording directories.

## Independent instruction replay

The [runner audit](integrated_runner.sh) uses the checked boot request
and the two unpacked recordings. Set `records` to the directory containing
`retail` and `policy-retail`. The executable is built from the five Lean
sources in the restored tree. The command runs Lean and `leanchecker`
and checks the seven printed dependency lists. The records are inputs
to verification. [RetailRunner](RetailRunner.lean) uses the boot state
and [the independent decoder](RetailDecode.lean) to compute the next PC,
register updates, memory accesses and publication. It checks each
checkpoint without installing the recorded snapshot as its next state.

```sh
records="$q/qualification-integrated-20261222-recordings"
sh "$d/integrated_runner.sh" --packet "$packet" --records "$records" \
  --request "$archive/runner/request" --lean-bin "$leanbin" --out "$work/runner"
```

A fresh copy of the boot request can also be taken from
`$q/niuepay-machine/retail-steps/request`. Its identity is checked against
the earlier continuous-run manifest. Each run checks 50,923,864 read
bytes, 418,392 written bytes, 217,952,040 translation table bytes,
18,993,364 changed bank slots and all 96 published bytes. Twenty damaged
instruction streams per build must fail at their expected step and reason
without publishing a result. This remains a native execution of the Lean
checker on a fixed image. It does not discharge the proof that the full
concrete run follows from a theorem in the kernel alone.

## Portable archive verification

Follow the supplied patch and README for historical replay. For the
[current checker](packets/README.md), use a packet matching this checkout.

```sh
sh "$d/semantics_packet.sh" --stage integrated "$archive" --jobs 2
```

This verifies the source snapshot and the nested input archives, rebuilds
the tables and proof sources, checks the saved dependency logs, compares
the native evidence to its expected values, and replays the
[combined Core checks](../../lean/audit/S1/COMBINED.md). For retail it
compares the two build and result reports to the earlier pinned manifest. It also\nchecks the boot bytes and independent runner receipt.
Add `--records "$q/qualification-integrated-20261222-recordings"` after
unpacking the recordings ZIP to check all 105 raw streams and reconstruct the schedule in each run.
Offline verification does not rerun Lean, the emulators, the production
verifier or the reference interpreter. The fresh commands above and in
the linked guides perform those checks.
