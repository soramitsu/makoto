# Retail execution from the boot state

The base conclusions are `NiuePay.Trajectory.Flat.retail` and
`NiuePay.Trajectory.Flat.everyStep` in [TrajectoryLoaded](TrajectoryLoaded.lean).
They follow from the two results in the generated source archive,
`NiuePay.Trajectory.RetailTrajectory.agreement` and `byteAgreement`.
The first intermediate theorem compares the whole published value
with the checked Core row program. The second compares every little-endian byte at an
arbitrary offset below 96. Both quantify over the projected Sail and C
decoder choices. The input table, entry machine, executable pages,
normal execution profile and instruction budget are fixed. The
conclusions have no execution-success, row-validity, aggregate,
branch-choice, segment-entry or checkpoint hypotheses.

## Reproduction

Use Python 3.12, Kamotsu built from this checkout and the Lean 4.30.0
binary directory. Extract the source JSON from the accompanying
qualification archive. From the repository root, set `bundle` to the directory containing the two source files.

```sh
export KAMOTSU="$PWD/target/release/kamotsu"
d=formal/native/reconciliation
python3.12 -B "$d/trajectory.py" --bundle "$bundle/trajectory.json" \
  --lean-bin "$LEAN_BIN" --jobs 3 --handlers
sh "$d/trajectory_checks/test.sh"
LEAN_BIN="$LEAN_BIN" MAKOTO_TEST_TRAJECTORY="$bundle/trajectory.json" \
  python3.12 -OB "$d/trajectory.py" --controls
```

The [Makoto checks](trajectory_checks/README.md) authenticate the
complete checkpoint stream before extracting any register state.
They also check the pinned report digests, seven theorem names and
axiom lists and the ordered results of the archive controls.

The [reader](trajectory.py) accepts the pinned 141,285,442-byte source
bundle with SHA-256
`53bc0bbda61489ad920295506c85890337d2f6d35ea421e3bba108f8d166c08b`.
It checks the digest before parsing JSON or starting Lean. The
[Makoto reader](kernel_bundle/src/main.mkt) prepares the modules in
a fresh directory and groups them by import dependencies. The
[runner](kernel_bundle/replay.sh) finishes each group before starting
its dependents. It rechecks every module
with `leanchecker` and compares the complete dependency reports. Each
worker may need several GiB of memory. Use one job on smaller machines.
The repeated instructions make this an extended qualification.
The base run without `--handlers` checks 754 modules and 4,580
dependency reports. The report file
has SHA-256 `4218c87e683ea20a8fd7130aec3d0ee17d4316a9e41d1a90b5193615418344d5`.
The `--handlers` option loads 12 more modules from this checkout.
Their canonical source SHA-256 is
`3f4129273d6f5b931a43ed3116a10109eb9d770be325fc93d3abe749be0b2d62`.
The extra 60 dependency reports have SHA-256
`e9d96995a8c84d60f45129f0398b791a1b37d57e03970ec3f330ae1d6866acb3`.
The local qualification checked the extension in two ways. The staged
run matched all 754 base sources before reusing checked objects. A
clean invocation with `--jobs 10 --handlers` then rebuilt all 766
modules together and checked the same 4,640 dependency reports.
The base and extended conclusions depend only on `propext`,
`Classical.choice` and `Quot.sound`.

To reconstruct the archive from the [guarded capture](grouped-arm64.md#guarded-instruction-replay),
use its Python environment, a compiler built with this checkout's standard
library, the earlier source bundle and a new output
path. The final flag limits this command to regenerating and comparing
the input bytes. Omit it and supply `--lean-bin` to run the proofs too.

```sh
e=target/services-02
export KAMOTSU="$PWD/target/release/kamotsu"
sh "$d/trajectory_blocks/test.sh"
sh "$d/trajectory_pages/test.sh"
sh "$d/trajectory_sources/test.sh"
"$py" -OB "$d/trajectory.py" --base "$bundle/retail-kernel.json" \
  --measure "$e/niuepay-vector/chain/measure" \
  --run "$e/niuepay-machine/retail-steps/run" \
  --bundle "$work/regenerated.json" --sources-only
cmp "$work/regenerated.json" "$bundle/trajectory.json"
```

## From instruction words to the return

[TrajectoryMachine](TrajectoryMachine.lean) defines one projected
interpreter. The current PC chooses the code word and the data view.
The caller may read the capture pointer, headers and stack. The vector
routine reads the stack and eight immutable columns. Both can write
the stack. Only the caller can write the result, and only during the
last 34 steps. Data accesses outside these views fail. A state includes
the PC, all 32 integer slots including SP, NZCV, all 32 Q registers, the
4,096-byte stack and 96 output bytes. The interpreter takes no execution
trace or call lengths. It returns to `0x340000000`.

The base [dispatch proof](TrajectoryDispatch.lean) checks all 971 aligned
sites. For 116 branch sites it uses the [projected handler semantics](SailControl.lean).
For the other 855 it reconstructs the exact word from the selected
clause's tag, fixed bits and positional arguments, then applies
[RetailDecode](RetailDecode.lean). The projected C shifts and source
slices yield the same arguments. Only reached groups and the ordinary
decode path are used. The theorem about instruction recovery does not
establish equivalence of arbitrary Sail and generated C handler bodies.

| Part of the execution | Count | Instructions |
| --- | ---: | ---: |
| Caller sections, including publication | 17 | 1,472 |
| Entry and exit code outside the row loops | 16 × (67 + 140 + 67) | 4,384 |
| Groups of 256 rows | 3,891 × 5,121 | 19,925,811 |
| Scalar maintenance rows | 767 × 29 | 22,243 |
| Scalar payment rows | 3,137 × 37 | 116,069 |
| **Total** | **1,000,000 rows** | **20,069,979** |

The [specializer](trajectory_blocks/src/main.mkt) proposes straight-line
expressions for eight blocks. The standalone test compares all eight Lean
modules against two reference outputs and rejects a truncated image and
unsupported instructions. For the six repeated block forms the kernel compares
the expressions to the decoded block on arbitrary incoming states and
readers. [TrajectoryScalar](TrajectoryScalar.lean) factors out the
arithmetic operation to make this comparison tractable.
[The small elaborator](TrajectoryRefl.lean) proposes a reflexivity term.
Only definitional equality can make that term type-check. A negative test
asks for an unequal right-hand side and requires a kernel error.
The other two blocks, the 67-instruction setup and 140-instruction
scalar prologue, are also evaluated directly at each use.

Each full group runs 31 instructions, 32 iterations of the
156-instruction body, then 98 instructions. A wrong PC, bad access or
unsupported operation sets a failure flag. [TrajectoryStep](TrajectoryStep.lean)
proves that a successful tick comes from a successful predecessor
and executes exactly one reference step. [TrajectoryRun](TrajectoryRun.lean)
and [TrajectoryCode](TrajectoryCode.lean) lift this to the block and
loop levels and check each word against the loaded pages. Endpoints
retain the whole register file and stack. [TrajectoryBridges](TrajectoryBridges.lean)
and [TrajectoryTrip](TrajectoryTrip.lean) join the caller and vector
steps with the actual instruction index.

## How the input reaches both programs

The [host](trajectory.py) checks the identities of the 50,542,768-byte
boot request and the step capture, all 33 closing snapshot lengths and
the digest of the complete ordered snapshot bytes. The
[extractor](trajectory_pages/src/main.mkt) reads all eight little-endian
arrays and buffers the step capture in 32 KiB chunks to propose
intermediate states. At each boundary it compares the
reconstructed PC, register slots, stack and result at offsets 16 to
4,991 of the snapshot. It consumes the full 1,303,714,456-byte capture. The 489 proof pages check
3,891 groups. Sixteen additional modules check the edges of the calls.
The standalone fixture compares all 505 modules for a synthetic sparse
trace. It also checks the last two rows of each column, a split record,
truncation, trailing bytes, changed flags and invalid store addresses.
A proposed state is an equality target for the preceding computation.
[Adjacent sections](TrajectorySegment.lean) must agree on the entire
boundary state and the row boundary. The [join generator](trajectory_sources/src/main.mkt)
computes candidate totals with checked 128-bit arithmetic and supplies
no extra state to the final interpreter. Its standalone test compares
all 157 generated modules on a synthetic million-row boot image. The
full source bundle check above still requires the pinned capture.

[TrajectoryMemory](TrajectoryMemory.lean) proves that each successful
packed read agrees with a byte-at-a-time load from the same global
image. [TrajectoryRows](TrajectoryRows.lean) reads the same windows
as typed rows, checks the scheduled-row predicates and computes seven
unbounded sums. [TrajectoryJoin](TrajectoryJoin.lean) combines the two
results. [RetailResult.source](RetailResult.lean) then gives the exact
checked Core execution, one million accepted rows, zero status, sixteen
calls, no failed assertion and the twelve published words. The totals in
order are 199,782 maintenance rows, 83,800,600 scheduled, 79,651,843
received, 4,148,757 waived, 800,218 payments, 1,599,865 qualifying items
and 10,690,050 credited.

## Fetches, reads and writes in one address space

[TrajectoryFlat](TrajectoryFlat.lean) loads the measured pages, input
columns, headers, stack and result area into an arbitrary surrounding
memory. A missing byte outside these regions may remain missing.
Instruction fetch reads four bytes from the same map as data loads.
A store updates that map directly. The flat step receives no step index,
region permissions, PC schedule or reference to the original image.

[TrajectoryLayout](TrajectoryLayout.lean) proves a simulation for every
successful projected run. It shows that fetching from the map recovers
the instruction word, that each successful restricted read returns the
same value there, and that the bitwise stack and result writes coincide
with individual byte writes. The simulation works for both projected
decoders. [TrajectoryFrame](TrajectoryFrame.lean) also recovers the
instruction effect after each proper prefix, including stores that
write the existing value.

For every index below 20,069,979, `Flat.everyStep` first chooses the
common projected state and effect, then quantifies over both decoder
choices and every surrounding memory. Stores fit completely in the
4,096-byte stack or, during the final 34 steps only, in the 96-byte
publication buffer. All other bytes retain their entry values at
every boundary. `Flat.retail` gives the final state, return PC and
each checked Core result byte at its own memory address. The unchanged
bytes include the loaded code. This is a functional memory model with
no page-table walks, asynchronous inputs or caches.

## Direct integer arithmetic handlers

[SailAddition](SailAddition.lean) models `AddWithCarry` in the pinned
`v8_base.sail`. It computes an unbounded unsigned sum and a separate
signed sum, then tests equality with the truncated result for C and V.
The proof derives agreement with the independent interpreter's carry
and sign-bit rules at every positive width for each carry input.

[SailAddSites](SailAddSites.lean) specializes the normal instructions in
`instrs64.sail` for the reached immediate, zero-shift register and
carry forms. It uses the original argument positions from the two
ordered decoders. At 67 immediate and 114 register sites the arithmetic
projection yields the same explicit writes, flags, next PC and absence
of data events for every register file and memory. The controls include
signed overflow, unsigned carry, borrow, a stack-pointer destination,
a discarded destination and exclusion of nonzero shifts.

## Direct handlers for every reached site

[SailDirect](SailDirect.lean) proves that each reached address selects
exactly one of the five groups below. Its machine fetches the next
word from writable memory. Each handler uses a tag and arguments from
the projected Sail or C decoder. The machine has no fallback to
`RetailDecode.execute`. The `faithful` theorem relates the two semantics
on every loaded site for arbitrary registers and memory. The run uses
that equality at the PC derived by execution.

| Projected handlers | Sites | Additional checks |
| --- | ---: | --- |
| [Branches](SailSites.lean) | 116 | Targets, link writes, flags and conditional decisions |
| [Add and subtract](SailAddSites.lean) | 181 | Immediate, register, carry, borrow and NZCV |
| [Other scalar](SailScalarSites.lean) | 185 | 11 tags, including conditional compare, moves, logical immediates and bitfield aliases |
| [Vector](SailVectorSites.lean) | 166 | 161 distinct words and 19 tags, including lane operations, widening, selection, reductions and moves |
| [Loads and stores](SailMemorySites.lean) | 323 | 14 tags, 148 pair transfers, 164 store sites and 159 load sites |

[Scalar](SailScalar.lean) proves the shift aliases from bitfield
rotations and masks. [Vector](SailVector.lean) and its [lane
lemmas](SailVectorLane.lean) check lane packing, modular results,
mask operations and reductions. The model accepts arbitrary natural
numbers as register inputs. Its treatment of oversized values is
part of this agreement, including saturated mask subtraction and
the high bits in a right shift. The word-width lemmas identify the
ordinary operations on bounded operands. SIMD and FP are enabled in
the normal execution being modeled.

[Memory](SailMemory.lean) computes register and immediate offsets,
pre- and post-index updates, register pairs, transfer sizes and
payloads. [Readback](SailMemoryRead.lean) constructs the value from
the high address down and proves equality with a low-to-high fold
on stable memory, including failures. The proof does not transfer
that reordering to volatile, device or concurrently modified memory.

`NiuePay.SailDirect.everyStep` combines store confinement with
[load confinement](SailMemoryAccess.lean). Every successful data load
ends at or below the exclusive limit `2^64`. Each of its bytes comes
from the 4,096-byte stack, the eight-byte pointer, the 192-byte header
or one of the eight input columns. This excludes all gaps between
columns, unrelated surrounding memory, code and the result window.
Instruction fetch is separate. `NiuePay.SailDirect.retail` proves the
return PC, unchanged frame and every published byte for both choices
of decoder.

The effects are hand-written specializations of the normal operations.
Both projections share these mathematical bodies. The handler proof
does not verify their extraction from Sail or the corresponding code
generated in C.

## Further body checks

The [instruction-body replay](decode-bodies.md) uses this trajectory
as its base. It interprets guarded calls, the two flag-test definitions
and the two addition bodies. It also compares ordered helper traces,
checks next PCs and link writes on branch sites, and checks transfer
byte counts in both directions. The new [prefix theorem](ConditionPrefix.lean)
handles arbitrary starting states up to the first coverage boundary or
failed instruction. The original `--handlers` command above retains its
own dependency set and scope.

## What remains trusted

The proof evaluates a fixed normal-execution model. The association of
the generated constants with the external binary, boot request, trace,
Sail source and C snapshot still uses the readers, byte transport and
pinned input identities. The separate guarded replay checks the full
serialized observer stream using native execution. This theorem does
not rely on its verdict or assert that every packet faithfully records
all hidden effects. It establishes no general loader, allocation,
exception, external-call or runtime-refinement theorem. The checked
Core row program is a model of this workload. Other code, other inputs,
the original source translation and general code generation still need
independent proofs. See the [inventory](../../../docs/arm64-qualification-inventory.md)
and [assurance limits](../../../docs/native-proof-soundness.md).
