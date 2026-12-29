# Terminal Arm decoder bodies and one retry

The [execution call inventory](dispatch.md#from-a-decoder-to-an-execution-routine)
identifies 30 decoders with no surviving direct call to an execution
routine. Their sequential emulator implementations have a unit result
when reached after the guards. The corresponding source operations
include stubs and the emulator's interpretation of barriers. This
qualification concerns the pinned sequential model. It makes no claim
about concurrency or the barrier events of a different interpretation.

## Which premises were discharged

[TerminalStep](TerminalStep.lean) installs these 30 bodies in both
machines. The reader first checks the body shape, ordered use of
guards, local assignments, throw sites, return labels and the terminal
call reduction. [The terminal reader](terminal_group/src/calls.mkt) checks
every position that consumes a condition parameter, the definition
of `EndOfInstruction`, the three feature getter names, and the four
exception tags. The latter helper throws `Error_ExceptionTaken`.
The 256 combinations of NZCV and stored condition and 512 combinations
of IT state and the T32 mode predicate give equal tables. The emitted
predicate code is evaluated again when reading the packet.

The full 138-module replay ran both kernel tools and checked six new
declarations. The history theorem for the repaired compiler now needs
the decoder simulation only for actual calls outside the 30 entries.
This still assumes adequate resources and the projected C and Sail
readers. The worlds must supply corresponding flag, mode and feature
observations. The theorem models a failed assertion or an invalid
predicate input as a contract boundary. It does not prove that those
boundaries are unreachable. The assertion boundary carries no C
process state.

## Real boot trials

[The trial generator](terminal_group/src/decode.mkt) fixes the required opcode bits of
each of the 30 rows and clears all unconstrained bits. It generates
an example for each row. Several examples are selected by earlier
rows. The operator writes only RAM. For 27 A32 or Thumb cases, a
twelve-instruction boot sequence sets the saved NZCV and uses an
exception return to address `0x1000`. Each of the 16 flag settings
is used separately. The three A64 cases run at address zero in
the reset state. The 435 fresh processes all use the same Arm object
as the uninterrupted repaired run. The trial checks the carry bit
as well as N, Z and V. It records 56 fields before the step and
after a returning step.

| Result | Examples | Runs |
| --- | ---: | ---: |
| Returned with the candidate tag and no pending exception | 21 | 291 |
| Returned with earlier T32 CPS tag 3771 | 3 | 48 |
| Pending constrained result on A32 at PC 4096 | 2 | 32 |
| Process exited at an assertion in the DSB operation | 4 | 64 |

The 291 returns include A64 UDF, whose fault is handled at PC 512.
A return here refers to the emulator step. It need not mean ordinary
instruction completion. The 32 pending cases have tags 3892 and 3894.
Two more constrained candidates never reach their own row. The CPS
group also includes the T32 CLRBHB example.

Words `0xf57ff040` and `0xf57ff044` in A32 and `0xf3bf8f40` and
`0xf3bf8f44` in T32 target SSBB or PSSBB entries with high tags.
The earlier DSB entries 2901 and 2902 receive option 0 or 4. Both
values match the bit pattern excluded by the assertion in the default
arm at `src/instrs32.sail` line 3029. Each such process returned
status 1, emitted the same assertion location and supplied only a
pre-state. There is no assumed final state for these runs.

## Selection and retry

The 79-module replay proves 48 individual dispatch results using both
tables. [The retry proof](DecodeRetry.lean) begins in the decode
wrapper with `SEE = -1`, stored condition 14, a nonhalted processor and
the concrete instruction word. It records each ordered argument list
and committed `SEE`. It stops at the last handler entry or the pending
constrained outcome. In 18 cases an earlier T32 branch, T16 IT or A32
immediate MSR decoder raises `Error_See` first. [The reader](terminal_group/src/regions.mkt)
checks the source and C prefixes through the jump and exception return,
including the condition tests, assignments, error payload and location.
The condition table admits code 14 at every flag setting. The actual
one-retry wrapper uses the changed `SEE`. The 89-module replay checks
30 concrete paths. It leaves the effects of the final instruction
to the corresponding body proof. It does not derive the boot state,
model terminal process exits or prove C string ownership in a catch.

## Native reader qualification

The [Makoto package](terminal_group/) constructs the three Lean modules,
the C entry driver and the trial plan. It checks the generated C bodies,
the two predicate tables, the reset observations and the ordered theorem
reports. The shared [launcher](terminal_boot.py) transports the parent
archives, runs the independent Thumb interpreter and invokes the external
compiler, emulator and kernel tools. Build Kamotsu and Makotoc from this
checkout. The standalone fixture uses no Arm packet.

```sh
sh formal/native/reconciliation/terminal_group/test.sh
```

During the port, the complete masked selections and generated proof sources
matched the earlier readers. Both accepted 45 positive comparisons and
refused 276 edits. The 48 boot theorems, 30 retry theorems and six new
composition declarations passed Lean and leanchecker using the controlled
parents described in the [dispatch guide](dispatch.md). Both readers
reproduced the published composition and retry report hashes.

The archived fixed C input was unavailable locally. A separate comparison
used the historical `d65d3d27…` emission with the two wrapper edits and
three width edits adapted to its local names, two source location fixes
and a null runtime coverage callback for Sail 0.19. Rebuilding and running
both drivers gave the same 666,950 observation bytes across 435 processes.
The resulting build report differs from the signed boot receipt. The
archive commands below still require the original fixed C and object
digests.

## Reproduction

Use the directories from [the dispatch guide](dispatch.md). Rebuild
the repaired object using [the compiler guide](runtime-reads.md). For
the three data checks omit `--out`, `--lean-bin`, `--jobs`, `--gmp`
and `--object` and supply `--archive` with the corresponding directory
in `$c`. The last proof uses the archived boot inputs. Reproducing
the native run requires the same object bytes.

```sh
a="$packet/arm64"
c="$a/compiler"
if [ "$(uname)" = Darwin ]; then ulimit -S -s 65520; fi
python3.12 -OBS "$d/terminal_boot.py" --calls --packet "$prior" --arm "$a" \
  --lean-bin "$leanbin" --jobs 3 --out "$work/terminal"
python3.12 -OBS "$d/terminal_boot.py" --packet "$prior" --arm "$a" \
  --object "$work/variant-fixed/native/armv9.o" --gmp "$gmp" \
  --lean-bin "$leanbin" --jobs 3 --out "$work/terminal-boot"
python3.12 -OBS "$d/terminal_boot.py" --retry --packet "$prior" --arm "$a" \
  --lean-bin "$leanbin" --jobs 3 --out "$work/retry"
cmp "$work/terminal-boot/observed.json" "$c/terminal-boot/observed.json"
cmp "$work/terminal/report.json" "$c/terminal/report.json"
cmp "$work/retry/report.json" "$c/retry/report.json"
```
