# ARM64 branch state and memory execution

The archived C snapshot and the newer Sail source **disagree on the
branch-type register**. Their projected machines nevertheless produce
the same 96 result bytes in the measured million-row computation.
The distinction matters when specifying the state a translation must
preserve.

## Which models were compared

The [upstream snapshot notes](grouped-arm64.md#sail-execution) identify
Sail 0.17.1 and the earlier Arm source. The [reader](branch_routes/README.md)
checks `v8_base.sail`, `fetch.sail` and `stubs.sail` at both revisions.
The snapshot digest below covers the decompressed model C file before
the adapter is linked.

| Name in Lean | Input | Hint call | Reset continuation |
| --- | --- | --- | --- |
| `prior` | `f7e11ae2622b099bfe5211aa7c37e38b9a653afb` | No write | Local `BranchTaken` |
| `original` | `d65d3d2747bfc627b2b20051b6383aa250cdf836fc1eda3b45113348c001fefa` | No write | Local `zBranchTaken` |
| `recent` | `329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8` | Register write | Register `Branchtypetaken` |
| `candidate` | `71682920ade39731d693ad1b66caf32910fc9d2d408e7ba5ca4022e12c6833ed` | Register write | Register `zBranchtypetaken` |

[The experiment](branch_trials/src/main.mkt) changes just the two assignments in
a temporary copy. It keeps the upstream snapshot intact. The separate
[Sail 0.19 translation](regenerated-sail.md) uses the complete newer
model. Its output begins with SHA-256 `ab457ba8` and contains both
register assignments. The candidate above is retained as a control.
The source of this discrepancy is already present in the **two input
revisions**. A compiler defect does not follow from the comparison.
The [input preflight](sail-preflight.md) compares both complete source
lists, the reached bodies and two official Sail library archives. The
later Arm source requires a translation include absent from Sail 0.17.1.
Sail 0.19 provides the required includes. The [matched comparison](regenerated-run.md)
checks the emitted model on the measured image. Full translation
correctness remains open.

## A concrete difference

The two compiled C models start with their actual reset routines. The
probe checks that reset catch, guarded control stack operation, sampling
and branch recording are inactive. The corresponding feature bits need
not all be clear. It loads the first retail entry's registers, stack,
destination, pointer, header and instruction words. It checks each PC,
normal successor, Boolean taken flag and both validity bits. The expected
PCs are checks, never writes to steer the next step.

| Observation | Archived C | New Sail projection and disposable C candidate |
| --- | --- | --- |
| After reset | `DIRCALL` | `RESET` |
| After instructions 1–6 | `DIRCALL` | `UNKNOWN` |
| After instructions 7–28, including both calls | `DIRCALL` | `DIRCALL` |
| After instruction 29 | `DIRCALL` | `DIR` |

At `0x100184990`, instruction `0x54000082` takes the branch to
`0x1001849a0`. The PC is the same. The register in the archived model
still contains its initialization value. The separate Boolean
`__BranchTaken` is true on both sides. The bit mask of post-step
differences from the newer projection is `0x1000003f` for the archived
model and zero for the candidate.

[BranchChecked.entry](BranchChecked.lean) independently recomputes these
29 steps from the pinned initial state and instruction pages using the
retail evaluator. The kernel checks the call, call and conditional
transfer at positions 7, 27 and 29, and the entire list of mismatching
positions. `start` models the reset branch's projected kind effect before
installing the entry PC. It assumes the disabled reset-catch path.

The probe additionally runs all 116 branch sites from the unknown hint,
using all 16 NZCV combinations at each flag test and two register values
at each compare or bit test. There are 633 taken and 675 untaken cases.
The archived hint differs from the newer rule on all 633 taken cases.
The candidate differs on zero. The probe also checks a reset followed by
an untaken branch. These are 1,308 concrete cases per C model, separate
from the complete projected trajectory.

## What the kernel checks

The projection reads eight pairs of helper bodies, their ordered calls,
guards and updates. It tracks an arbitrary 64-bit target through low
slices and sign or zero extension. It checks all 64 combinations of
exception level, host status, AArch32 translation regime, effective TBI
and selected target bit. Five taken request shapes include the reset case.
An untaken request checks the disabled-sampling path. Address tables for
all four models are generated from their individual projections.

* [BranchHelper](BranchHelper.lean) proves the address result for
  arbitrary targets, the full-width specialization and preservation of
  PC, taken flag, announcement and both validity bits across ordinary
  requests. `Visible` deliberately permits unequal non-reset hint values.
* [BranchChecked.covered](BranchChecked.lean) extracts the final request
  from the ordered tree for every covered successful branch with an
  in-range target. The earlier tree uses a plan to supply the branch
  predicate, target, register reads and link value. The
  [operand extension](branch-operands.md) subsequently checks those
  computations from the projected execution bodies.
* [BranchExecution.combined](BranchExecution.lean) drives each step with
  the [projected memory programs](memory-calls.md) and derives the next
  PC from the branch helper. The computed sequence contains one optional
  branch announcement per instruction. It contains no memory packets.
  The proof allows arbitrary surrounding memory and state-dependent
  LSE2 and DEVPAGE2 choices. It obtains the same flat final state, PC
  `0x340000000`, announced sequence, output and outside memory for the
  three named machines. The candidate and recent projections agree on
  the final hint too.

* [BranchHalt.retail](BranchHalt.lean) proves a stronger negative
  result on the final step. The caller address lies outside all 971
  surveyed sites and all fifteen direct or fall-through exits. The
  successor census therefore forces a register transfer. Decoding it
  and interpreting its events recovers RET and the address from X30.
  The old model preserves the incoming branch kind throughout any
  positive-length projected run ending there. The newer model records
  the final return. For retail, this gives `DIRCALL` and `RET`,
  respectively, for arbitrary surrounding memory and feature choices.
  The two projected terminal branch states are provably unequal.

For these theorems the branch address uses EL0, a 64-bit translation
regime and no top-byte ignore. The formal state omits faults, debug
actions and interrupts. Nonbranch fallthrough and a disabled untaken
branch have the same projected update. The recording functions, reset
handling and effective translation controls use reviewed summaries.
[The profile check](branch_routes/src/sources.mkt) binds the summaries to the
recording function bodies. It also checks all occurrences of the hint
register in the three source files and the generated translation unit.
The source readers, runtime primitives, helper summaries, compiler and
mapping into Lean are still trusted. Full Sail and C execution, MMU
behavior, the other changed files and the authenticity and completeness
of the observations remain open. No whole-machine equality is claimed.

## Reproduce

Use the [809-module archive](decode-bodies.md) plus `arm64/branches.json`
and `arm64/memory/` from this qualification. The branch report SHA-256
is `036f49aa0b9d49d53930406a70b496b978c84c6548786d63b75fa657354be253`.
The archived proof replay uses jq, Lean 4.30.0 and the Kamotsu built
from this checkout. `PROOF_READERS` may name a directory of readers built
beforehand. The [symbolic interpreter](branch_routes/src/machine.mkt),
[table checks](branch_tables/README.md)
and [request checks](branch_trials/src/main.mkt) can also run without
the archive. The request fixture binds a synthetic 29-step entry and
all 1,308 cases to independent byte digests. It checks altered operands,
coverage, entry words, source edits and both expected result summaries.
Only the full run below links and executes the [C probe](branch_trials/probe.c).

```sh
d=formal/native/reconciliation
sh "$d/branch_routes/test.sh"
sh "$d/branch_tables/test.sh"
sh "$d/branch_trials/test.sh"
MAKOTO_TEST_CORRESPONDENCE="$bundle" sh "$d/branch_helpers.sh" --portable
sh "$d/branch_helpers.sh" --replay --bundle "$bundle" \
  --lean-bin "$LEAN_BIN" --jobs 6
```

A changed input counts as refused only if a reader refused it. The
[control test](branch_host_test.sh) checks that a missing or killed reader, a
reply without a verdict and a failed copy stop the run. A program that ends
with status 0 and prints nothing has failed as well.

This rebuilds all 827 modules by default. Use `--replay --sources-only`
without `--lean-bin` to authenticate the stored source and report data.
For the recorded run, the
809 prior modules were reused from an already checked local cache via
`--trusted-objects DIR`, after matching every source and the earlier
reports. All 18 extension modules went through Lean and `leanchecker`
again, with 48 memory and 27 branch conclusions. Only reuse objects
you have independently checked. Matching a source file cannot
authenticate a compiled object.

To rerun the C observation, use the [pinned
toolchain](grouped-arm64.md#sail-execution). Set `old` and `new` to
the respective `arm-v9.4-a/src` directories in the table, `snapshot`
to `armv9.c.gz`, `runtime` to the Sail 0.17.1 `lib` directory and
`work` to a fresh temporary directory. Use the system Clang on
little-endian Apple ARM64.

```sh
sh "$d/branch_helpers.sh" --old "$old" --new "$new" \
  --bundle "$bundle" --memory "$bundle/arm64/memory/memory-calls.json" \
  --snapshot "$snapshot" --runtime "$runtime" --gmp "$(brew --prefix gmp)" \
  --lean-bin "$LEAN_BIN" --jobs 6 --controls --out "$work/branches.json"
cmp "$bundle/arm64/branches.json" "$work/branches.json"
```

Fourteen changed inputs exercise address selection, direction,
extensions, calls, local types, reset handling and register effects.
A fifteenth control asks Lean to prove the false equality of the two
pinned branch models. A separate portable test alters each of the
192 address row fields in all four versions together.
