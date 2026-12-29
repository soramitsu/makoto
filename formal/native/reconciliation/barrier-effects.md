# DMB and DSB in the sequential Arm emulator

The [terminal trial](terminal.md) recorded 64 process exits. A32 and
T32 words selected as examples of SSBB and PSSBB reach the earlier DSB
decoder. Its Sail assertion excludes options 0 and 4. The repaired C
reaches that same assertion. On A64 the decoder treats those values as
aliases whose emulator implementations return unit.

## What was checked

The [driver](barrier_group/src/cases.mkt) starts at the [one-retry decode
wrapper](DecodeRetry.lean) with `SEE = -1` and condition 14. It follows
all 100 concrete words below through the projected dispatch, records
the called names and arguments, then selects a body from the last
entry. A missing call or an unsupported decoder fails the theorem.
The 32 T32 words first call the conditional branch decoder with
condition field 14, then retry at the updated `SEE`. The other 68
reach their handler immediately.

| Mode | Operation | Final tag | First word | Count | Increment |
| --- | --- | ---: | --- | ---: | --- |
| A64 | DMB | 195 | `0xd50330bf` | 16 | `0x100` |
| A64 | DSB | 197 | `0xd503309f` | 16 | `0x100` |
| A64 | DSB nXS | 198 | `0xd503323f` | 4 | `0x400` |
| A32 | DMB | 2899 | `0xf57ff050` | 16 | 1 |
| T32 | DMB | 2900 | `0xf3bf8f50` | 16 | 1 |
| A32 | DSB | 2901 | `0xf57ff040` | 16 | 1 |
| T32 | DSB | 2902 | `0xf3bf8f40` | 16 | 1 |

The [source check](barrier_group/src/source.mkt) matches 15 complete Sail
definitions, including the option lists and the two alias bodies. It
checks the C leaves for enum initialization and comparison, two field
reads, building the barrier value and the emulator outcome. It also
checks the Sail runtime implementation of assertions and unsigned
shifts. The compiler control retains two calls which the optimizer
reduced to unit. The check reads their complete C definitions before
making that reduction.

The [C reader](barrier_group/src/project.mkt) lowers 962 flattened instructions
in 181 blocks for seven decoders and four execution bodies. It uses
typed block arguments, forward edges and return continuations.
[The Sail equations](Barrier.lean) use the domain and access tables,
alias cases, transaction checks, feature flags and ordered domain
upgrades. Each instruction has two checked conclusions, one for the
whole dispatch path and one for equality to an explicit effect tree.
The equality covers both condition outcomes, independently varying
EL and BSU reads, transaction failure returning or raising, and the
undefined instruction branch when nXS is unavailable.

`run_related` permits different implementations and state types for
the two environments. Related initial states must give related
responses and next states for each request. The theorem preserves
that relation and the exit classification. It permits a helper to
stop. [The exit theorem](BarrierOutcome.lean) specializes A32 and T32
to total responses and a passing condition. Under those conditions
only DSB options 0 and 4 fail. The wrapper's predicate check evaluates
condition 14 for all 16 flag combinations. The failed Sail assertion
corresponds to a diagnostic and `exit(EXIT_FAILURE)` in C. There is
no normal successor state.

The full run checked 93 modules with Lean 4.30.0 and `leanchecker`.
There were 204 new dependency checks. Seven C edits preserved parsing
and failed the intended equalities, including an incorrect shift,
a changed feature call, altered domain and upgrade rules, skipped
exception propagation, changed alias and cleared nXS.

## Native observations

The [boot harness](terminal_boot.py) ran the complete repaired and
no-fold objects in separate processes. A64 runs from reset. The other
modes use the same 12-instruction setup and exception return to
`0x1000` with IT clear, once per NZCV combination. Each build gave
996 normal returns and 64 assertion exits. On return the driver checks
all 56 fields, including the exact opcode, final tag and next PC.
The records agree byte for byte between builds. The four failing
words also reproduce all 64 earlier observations.

## Reproduction

Use `packet` for the preceding Sail qualification, `arm` for the
dispatch qualification's `arm64` directory and `root` for the new
qualification. All three paths should be absolute. See the
[compiler guide](runtime-reads.md) for the two object builds. The
saved check uses the checkout's Kamotsu and Makotoc. The Python
3.12 launcher runs the shared C parser, stages inputs, and starts the
requested processes. Makoto checks the [C definitions](barrier_group/src/parts.mkt),
[projection](barrier_group/src/emission.mkt), [observations](barrier_group/src/reset.mkt)
and [report](barrier_group/src/claims.mkt). Offline replay does not
start Lean or an emulator. The fresh run needs the matching objects, Lean tools, Apple
Clang and GMP. Use an empty destination path.

```sh
d=formal/native/reconciliation
sh "$d/barrier_group/test.sh"
python3.12 -OBS "$d/terminal_boot.py" --barriers --packet "$packet" --arm "$arm" \
  --archive "$root/barrier"
python3.12 -OBS "$d/terminal_boot.py" --barriers --packet "$packet" --arm "$arm" \
  --objects "$fixed_object" "$nofold_object" --lean-bin "$leanbin" \
  --gmp "$gmp" --jobs 2 --out "$work/barrier"
```

## Port comparison

The original and Makoto drivers accepted each other's controlled
archives and rejected changes to projected code, controls, diagnostics,
observations and build records. Lean and `leanchecker` checked the four
new modules over 89 previously checked imports. Seven edited cases
failed their intended equalities. Both drivers observed identical
traces in all 2,120 processes. The separately linked executables had
different hashes, recorded in their respective build and summary files.

The comparison used private derivatives of the available historical
C emission with corrected source locations, branch behavior and
constructor spellings, and restored alias calls for the no-fold control.
The exact archived builds were unavailable. Both drivers refused
these substitutes under the published pins. The saved packet identity
and reproduction requirements are unchanged.

## Limits

The Lean equality is for the repaired compiler projection. The
no-fold comparison uses token correspondence and native observations.
The readers, the match of Sail equations to their Lean interpretation,
the runtime contracts and the actual effects of the oracle remain
trusted. The [register audit](register-access.md) checks the bit
operations within the two field helpers. It leaves the system register
selection itself open. The proof assumes initialized registers,
adequate storage and successful primitive operations. It begins at
decode and ends with the handler effects. It does not prove instruction
fetch, post-handler cycle execution, visibility of all native state,
or a concurrent memory model.
