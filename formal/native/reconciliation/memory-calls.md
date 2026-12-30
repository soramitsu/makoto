# ARM64 memory addresses, values and helper calls

[MemoryCalls.retail](MemoryCallsRun.lean) runs a replacement for the memory
instructions over all 20,069,979 steps of the pinned retail computation.
Under the normal little-endian flat-memory contracts below, either
projection reaches the same return PC `0x340000000`, leaves the same 96
result bytes, and preserves each caller byte outside the reserved area.
The theorem quantifies over arbitrary surrounding memory. LSE2 and the
DEVPAGE2 constraint choice may each be a function of the current state.

For a memory action, [invoke](MemoryCallsRun.lean) takes the execute
request from the existing decoder, looks up the extracted program,
collects its loads from the inner calls, and applies its register writes
and stores. A missing program or unsuccessful read fails the action.
Other instructions retain the [condition and arithmetic
projection](decode-bodies.md). The loop never receives the reference
effect or the next reference state.

## Coverage

The six pairs of instruction bodies account for **323 of 971 sites**,
258 distinct requests and 464 normal paths per side. The path count
includes both pair-packing orders and the split route for every general
pair. The [source reader](body_execution/src/paths.mkt) keeps the original address
adds, 64-bit masks, source register indices, bit ranges, concatenation
order, exact load reply indices and SP writeback. It projects each side
before comparing either one with the retail access plan.

| Execute request | Tag | Distinct requests | Paths per side |
| --- | ---: | ---: | ---: |
| General-register pair | 17 | 103 | 309 |
| SIMD pair | 18 | 43 | 43 |
| Single general, signed offset | 19 | 6 | 6 |
| Single general, immediate | 20 | 96 | 96 |
| Single general, register offset | 21 | 8 | 8 |
| Single SIMD, register offset | 22 | 2 | 2 |

The projected paths contain 223 `Mem_read`, 84 `Mem_read__1`, 181
`Mem_set` and 122 `Mem_set__1` events per side. These are static path
counts. A path through a pair body may contribute two events.

Before projecting each path, the source reader independently reconstructs
the ordered input calls from the decoded request. It checks the extension,
FP and SP guards, access descriptor arguments, source registers and
syndrome fields. The privilege expression is compared symbolically with
`PSTATE.EL != EL0`. On each side this covers 419 GPR and 45 SIMD
descriptors, 323 SP checks, 45 FP checks and 110 syndrome updates.
The endianness guard comes after the joint read or before the joint store.

* [MemoryCalls.tables](MemoryCallsBound.lean) checks both sets of positional
  programs against the plans, row by row, with keys equal to those of
  the previous effect tables. [UXTX.reached](MemoryCallsUXTX.lean)
  connects the register offsets to [DecodeRegExtend, ExtendReg and
  Extend](memory_helpers/src/machine.mkt). The 128 extracted programs cover all 32
  register identifiers, shifts zero and three, and both projections.
  Lean proves the low-slice and zero-suffix result equals the plan's
  64-bit displacement for every register file.
* The [helper reader](body_execution/src/parts.mkt) runs the four entry points,
  `Mem_read__2`, `Mem_set__2` and both unnumbered
  `AArch64_MemSingle` wrappers. It stops at
  `AArch64_MemSingle_{read,set}__1`. For every residue modulo 16 it
  keeps 60 symbolic high address bits, symbolic store data and separate
  symbolic replies for each inner load. It checks the exact address
  increment, slice supplied to each store and assembly of all replies.
  It compares direction, descriptor class, alignment and pair flags.
* These 2,560 symbolic cases cover both implementations, both directions,
  both settings of LSE2, LRCPC3 and DEVPAGE2, and five width/descriptor/pair
  combinations. Width eight includes both descriptor classes. The
  lower-helper domain includes paired requests with LSE2 off even though
  the instruction in that configuration selects the split route. The
  entry points pass `highestAddressfirst = false`. Direction, LRCPC3 and
  the two width-eight descriptor classes were checked before collapsing
  identical partitions. Each projection retains 256 rows, with 88 one-call,
  14 two-call, 42 eight-call and 112 sixteen-call partitions.
* For 64 combinations of side, descriptor class, direction, hint, tag
  check and alignment enforcement, the helper reader follows
  `NewAccDesc`, both ordinary descriptor constructors,
  `AArch64_UnalignedAccessFaults`, `AlignmentEnforced` and
  `TranslationRegime` on the EL0 profile. It checks the Sail bitfield
  and compares the generated C accessor with bit one for a symbolic
  64-bit word. The controls that [sail_packets](sail_packets/README.md)
  writes for the retail run must have `SCTLR_EL1 = 0x30d00805`, with `A`
  clear, and the [expected](body_execution/src/parts.mkt) exception level and
  hypervisor controls. The ordinary descriptors
  have all seven exceptional access flags clear. The reader checks
  the ordered field reads and the resulting Boolean on both sides.
* Repeating all 2,560 helper cases with `A` set reaches
  `AArch64_Abort(address, AlignmentFault(accdesc))` before any inner
  transfer in 1,824 cases. The other 736 retain their normal partition.
  A token follows the original descriptor through by-value calls and
  distinguishes it from its class alone. These additional checks run
  outside Lean. The Lean input contains the same normal partitions as before.
* The [alignment check](memory_helpers/README.md) follows `IsAligned__1`,
  `AllInAlignedQuantity`, their alignment and slice helpers and the
  generated integer division path. Its 288 cases comprise 96 Sail
  cases and 192 C cases, including both outcomes of the unsigned
  numerator's positive test. [Alignment](MemoryCallsAlignment.lean)
  proves the residue tests on the supported widths and checks every
  row's subdivision, including both flags, against the stated rules.
* [Parts](MemoryCallsParts.lean) and [Lower](MemoryCallsLower.lean)
  establish positive-width contiguous partitions, replies equal to
  the corresponding word slices, and equality at every address after
  applying the inner stores in order. [Bytes](MemoryCallsBytes.lean)
  and [Proof](MemoryCallsProof.lean) establish the same result for
  the split and joint outer routes. [Sites](MemoryCallsSites.lean)
  proves that destination writes followed by SP writeback yield the
  reference register state. Pair loads have distinct destinations.
* [MemoryCalls.sites](MemoryCallsSites.lean) applies to any flat state
  with a covered PC and word and a successful reference effect.
  `Exact` specifies what happens when that effect contains a transfer.
  [MemoryCalls.everyStep](MemoryCallsRun.lean) supplies the actual
  pre-state, request, effect and common successor at every proper prefix
  of the retail run. `Detailed` confines every inner call to its actual
  outer transfer and rules out address wrap. `Allowed` and `Loads`
  retain the prior store and load restrictions.

## Reproduce

Use Python 3.12 and Lean 4.30.0. Run from the repository root with
`LEAN_BIN` pointing to the directory containing `lean` and `leanchecker`.
Set `bundle` to the unpacked [previous correspondence
archive](decode-bodies.md#reproduce) containing `trajectory.json`,
`bodies.json` and `effects.json`. Set `memory` to the directory
containing this extension's `memory-calls.json`.

```sh
d=formal/native/reconciliation
work=$(mktemp -d)
sh "$d/memory_calls.sh" --archive "$bundle" \
  --extension "$memory/memory-calls.json" --lean-bin "$LEAN_BIN" \
  --out "$work/cold" --jobs 3
```

The [native archive reader](memory_archive/README.md) uses jq and a
Python observer for the prior source and Lean workers. The default
replay authenticates the prior 809 sources and 14 new
modules before checking the 823-module closure from source in a fresh
directory. It verifies the prior reports separately. The extension
contains ten local proofs and four generated modules for observed routes,
offsets, partitions and controls. Its SHA-256 is
`4932246fa3add5e14032eec75c146e42d31763be49114c1b0e0a75d0d49f0fcb`.
The 48 new dependency reports have SHA-256
`2d2ca0731af677e1b70aad0eac01b0b8f2e2d9b5d902387711e1a8630a82c4f4`.
Their only dependencies reported as axioms are subsets of `propext`,
`Quot.sound` and `Classical.choice`.

To regenerate the programs, use the [pinned source checkout and
snapshot](carry-body.md#reproduction) with Z3 5.5.0. The
[projection driver](memory_sources.sh) needs jq and no Python. The source
directory also needs `v8_base.sail`, `builtins.sail` and `prelude.sail`.
Both the projection and the guard checks run this profile on the unedited
sources before anything else.
Set `Z3` to select another solver executable. The previous
archive supplies `arm64/observations.json`. Regeneration always runs the
changed-input checks. This command compares the resulting source bundle
with the bytes used in the first replay.

```sh
PYTHON="$py" sh "$d/memory_calls.sh" --archive "$bundle" \
  --sail "$src/instrs64.sail" --snapshot "$snapshot" \
  --out "$work/generated" --sources-only
cmp "$memory/memory-calls.json" "$work/generated/memory-calls.json"
sh "$d/memory_controls.sh" --guards --archive "$bundle" \
  --sail "$src/instrs64.sail" --snapshot "$snapshot"
```

`--sources-only` skips Lean. Remove it and supply `--lean-bin "$LEAN_BIN"`
to regenerate and check in one command. For incremental development
add `--objects "$trusted"`, where `trusted` is a previously checked
directory containing the original 809 sources and their compiled Lean
objects. This mode checks the source bytes and prior `all-reports.json`
and trusts the cache's provenance. It cannot derive that provenance
from the presence of matching source files. The recorded extension run
used this mode with one worker and ran Lean and leanchecker afresh on
all 14 new modules.

The [archive reader](memory_archive/README.md),
[mutation checker](memory_challenges/README.md),
[helper interpreter](memory_helpers/README.md),
[report checker](memory_reports/README.md) and
[alignment controls](memory_guards/README.md) have portable fixtures.
Use the Kamotsu built from this checkout. The final command reads the
archived extension and reports without invoking Lean. It exercises 12
failures involving altered programs, dependencies, cache entries and
theorem reports.

```sh
sh "$d/memory_archive/test.sh"
sh "$d/memory_reports/test.sh"
sh "$d/memory_helpers/test.sh"
sh "$d/memory_challenges/test.sh"
sh "$d/memory_guards/test.sh"
sh "$d/memory_calls.sh" --controls --archive "$bundle" --memory "$memory"
```

## Changed inputs and limits

[Six coordinated edits](memory_challenges/src/main.mkt) change both instruction
bodies together. They retain the normal event census and pass the
pairwise comparison. Lean checks that each disagrees with the reference
plan and gives a different successful trace on a concrete input on
both sides. The edits repeat a split address, reverse each joint packing
order, change SP writeback, swap vector destinations or perturb an
immediate address. Sixteen one-sided changes fail the symbolic checks,
including a wrong UXTX type, wrong shift suffix, wrong alignment
endpoint, stale reply and shifted byte loop.

The separate [guard tests](memory_guards/README.md) change the bodies
in memory after source authentication. Six coordinated changes still
pass pairwise comparison but fail the independent request checks.
They alter privilege, tag checking, the SIMD hint, the syndrome,
the SP check or FP check order. Twelve one-sided edits challenge the
alignment guards, fault record, abort address, constructors and control
path. Regeneration produced byte-identical `inputs.json` and
`memory-calls.json`.

The generated `Controls.unitBoundary` theorem shows why the inner
partition needs its own check. A synthetic successful general pair
store at address one has a 16-byte transfer with `unitBytes = 8`.
With LSE2 on, the observed helper program requests sixteen one-byte
calls there. This example uses an arbitrary register state. It establishes
no discrepancy at a retired retail step. The new interpreter uses the
helper partition to update bytes. Agreement with the order of physical
byte events or page-table walks requires separate evidence.

The source and generated C readers, restricted statement semantics, Z3
calculations and translation into Lean data are trusted. Lean checks the
exported programs. This leaves the language front ends, C runtime and
GMP, actual scratch and pointer lifetimes, and general translation
correctness outside the theorem. Register operands use the
[projected register convention](register-body.md), including XZR and
the low 128-bit vector view. The descriptor and fault checks assume
non-secure EL0 outside host mode, AArch64 EL1, no streaming mode or
transactional extension, and an opaque MPAM result. They stop at the
alignment abort call. They leave fault record internals and exception
delivery open. System checks must return normally for the retail
theorem. LSE2 and DEVPAGE2 are common choices within a step.
The outer comparison checks
both packing orders against identical raw replies. Only little-endian
operation is associated with the retail bytes. The final MemSingle
contracts assume a stable, ordinary flat byte map with no intervening
writer or device side effects. Translation, permissions, tags, page
tables, exception behavior, concurrent memory ordering, architectural
atomicity and full hardware equivalence remain open.
