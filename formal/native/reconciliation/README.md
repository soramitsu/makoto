# NiuePay fee reconciliation on Darwin ARM64

This audit checks the linked `record_batch` function in a retained
[benchmark run](../../../crates/makoto-cgen/benchmarks/reconciliation/README.md).
It is separate from the S0 source certificate. The original fixture is the
844-obligation Makoto 0.2 library with `makoto-linear/4`. Its source tree is
`36471a8398efdba82735fe3975c389848454f4c59122de44cf6441c20a34d595`.
The archived run used the frozen `7f2d9dfc…24417d4a` compiler, Apple Clang
21.0.0 and Rust 1.97.1. A compiler that emits a different loop may require
a new decoder, register invariant or proof.

## Reproduce

Run from the repository root with Python 3.12. Set `TOOLS` to the trusted
matching directory containing `kamotsu` and `makotoc`, and `LEAN_BIN` to
the bin directory of Lean 4.30.0. Keep Apple's Clang and the matching
Rust compiler first on the ordinary tool path. The compiler subprocesses
use a separate path with Lean and elan hidden.

```sh
fixture=../niue-payments/niue-makoto/money/reconciliation
bench=crates/makoto-cgen/benchmarks/reconciliation
audit=formal/native/reconciliation
python3.12 -B "$bench/run.py" "$fixture" --tools "$TOOLS" --services \
    --thread-cpu --samples 120 --archive batch-run --mutations --require-faster
python3.12 -OB "$audit/verify.py" --archive batch-run --tools "$TOOLS" \
    --lean-bin "$LEAN_BIN" --output batch-check --mutations
```

The archive and output directories must be new. For an existing archive,
only the second command is needed. Check the SHA-256 of `manifest.json`
against the original run before relying on its provenance. The checker
never executes the archived benchmark. It invokes local compilers with
fixed arguments on regenerated C and byte-pinned Rust inputs.
Success produces `batch-check/report.json`, the generated Lean files
and a per-module log. A failed run may leave intermediate files.

## What the checks establish

1. [Source](source.py) binds the release to its actual source and Core.
   [The verifier](verify.py) replays all 844 witnesses independently,
   regenerates C and compares a clean locked rebuild including the lock,
   Ofuda, Core and evidence. The Core projection checks the executable
   statements and types of `add_wide`, `record_one` and `record_batch`,
   accounting for 19, 279 and 276 goals respectively. Ghost statements
   and loop annotations remain covered by the complete artifact digest.
2. A fresh Clang object must match byte for byte. Rebuilding the Rust
   harness must reproduce the Mach-O sections, their contents and the
   direct call from the Rust wrapper to the selected function. Linker
   metadata outside the sections can differ. The result reports both
   whole-file digests. The [Mach-O reader](../macho.py) extracts the
   instructions directly from the archived executable.
3. [The instruction lifter](arm.py) executes both sides of each supported
   conditional branch, stopping at return or the first indexed load.
   Instruction 61 is the loop head. Eight data pointers, the length,
   index, status, ten register limbs or counters, two spilled limbs
   and the saved registers must agree with the invariant on every
   incoming edge. At that point the old caller totals are unavailable
   to the lifter. Each exit from the loop has to write all 12 words.
   Unsupported instructions, unknown register reads, unproved row
   addresses, stray writes, extra cycles and unvisited words fail closed.
4. [The generated theorem](Linked.lean.in) compares both lifted decision
   trees with an [independent row rule](Spec.lean). [Instruction lemmas](Instructions.lean)
   prove the length, carry, full-word and flag tests. [Loop induction](Batch.lean)
   composes the entry and iteration equations. [The postcondition](Totals.lean)
   gives a finite run, a unique outcome, and all seven exact mathematical
   sums relative to arbitrary initial totals. On valid shapes, precisely
   the rows before the first error contribute. Code 0 means complete
   success. Code 7 means a length mismatch or a length over 65,535,
   with no accepted rows and unchanged totals. A refused row cannot
   commit even the earlier fields of a multi-field update. The theorem
   also preserves the initial difference between scheduled maintenance
   fees and the sum of collected and waived fees.
5. [Chunk composition](Chunks.lean) extends this result to any list of
   valid-size chunks whose total length fits in 64 bits. It stops at the
   first refusal, adjusts the accepted count to the full input and passes
   all seven totals from each successful call to the next. The theorem
   `millionReceipts` instantiates the result for 15 chunks of 65,535
   and one of 16,975 rows. It covers arbitrary rows with those sizes.
6. [The Rust adapter](wrapper.py) checks all 77 linked instructions
   leading from the vectors to the eight slice descriptors and back.
   The [range proof](Wrapper.lean.in) rules out reversed ranges, unequal
   column lengths, invalid endpoints and oversized chunks. It proves
   the selected rows and address calculations for both strides.
   A zero-length suffix can start one past the data without a read.
7. [The measured Rust closure](driver.py) has 281 instructions. Its
   compiler unrolled all 16 calls. The reader recovers each pair of
   bounds from the instructions, checks the empty initial record,
   and checks that all calls use the same columns and accumulator.
   It requires 32 assertion branches to the shared failure block
   and checks all 12 words of the returned Rust tuple. The
   [normal-return theorem](Timed.lean.in) proves the extracted intervals
   cover one million rows exactly. If all 16 count and status checks
   succeed, every receipt is valid, the totals equal the seven sums
   over the entire ledger, and scheduled maintenance fees equal collected
   plus waived fees. The failure path stops at the assertion handler.
8. [Timing replay](timing.py) regenerates the seven sums independently
   from the receipt generator, checks every trial and execution order,
   and recomputes the paired medians, wins, balanced cycles and speed
   gate. A hash and an internally consistent log cannot authenticate a
   clock reading. [Linux runs](../../../crates/makoto-cgen/benchmarks/reconciliation/linux.md)
   test the same C on other targets separately.

Run with `--mutations` to check [source](source_tests.py), [archive and
image](archive_tests.py), [timing](timing_tests.py) and [instruction](arm_tests.py)
controls. The latter include both structural rejections and decodable
changes. For the decodable changes, Lean checks an explicit input that
disagrees with the independent rule. These include late overflow in
both spill slots, a dropped carry, a wrong row index and a changed
assessment comparison. The adapter controls flip each of the 2,464 bits
in turn. One timing control shortens the first range and changes its
expected count to match. Every local count is still consistent, but the
global coverage test detects a missing row.

## From Core to instruction bytes

[Core interpretation](core_row.py) walks all 20 executable sites in
`add_wide`, 113 in `record_one` and 101 in `record_batch`. The four generated
expressions retain checked arithmetic and all eight indexed bounds checks.
An outer `none` denotes a fault. An inner `none` in the wide helper denotes
an ordinary overflow refusal. [CoreRow](CoreRow.lean.in) proves the helper,
the individual row, the shape guard and every in-bounds iteration correct.
It carries the original caller record independently of the accumulator
until writeback. A path argument transfers the abstract batch result to
the Core machine, including uniqueness and termination.

The [Lean decoder](Decode.lean) reads each 32-bit word and requires the
decoded operands to reassemble to that entire word. The [interpreter](Machine.lean)
tracks register values, condition flags, saved registers, descriptors,
spills and caller writes. The live-state checks for the two frame layouts
are different. Each segment has a fuel bound equal to the function extent
in words. A missing instruction, invalid memory access, exhausted bound
or failed live-state check leaves the computation stuck. The bound resets
at the loop head. [Loop induction](Batch.lean) accounts for every iteration.

[Execution](Execution.lean.in) reads the actual 728 little-endian bytes.
The Python lift proposes two symbolic trees. The Lean kernel reduces
the interpreter to each tree by definitional equality (`rfl`), including
the position of every success and fault result. The proof also checks
the little-endian grouping against the extracted octets. [Agreement](Agreement.lean)
connects that execution to the interpreted Core. A successful sequence of
all 16 extracted ranges has a corresponding Core run with the same final
record. This result is conditional on the successful comparisons in the
driver. It does not presume arbitrary rows are valid.

## Comparing the two releases

The [wrapping helper](../../../crates/makoto-cgen/benchmarks/reconciliation/carry.mkt)
provides a second implementation of the same contract. The [reproduction
instructions](../../../crates/makoto-cgen/benchmarks/reconciliation/mixes.md#reproduce-the-wrapping-experiment)
produce `carry-run` from `batch-run`. Both primary runs use the same frozen
compiler pair. Their tool and source pins are checked on disposable copies.

| Property | Original | Wrapping helper |
|---|---:|---:|
| Native goals proved, assumed, open | 844, 0, 0 | 839, 0, 0 |
| Locked files reproduced including the lock | 847 | 842 |
| Executable Core sites in the three functions | 234 | 230 |
| Indexed bounds checks | 8 | 8 |
| Linked batch bytes | 728 | 716 |
| Decoded words / branch destinations | 182 / 46 | 179 / 40 |
| Entry / iteration paths | 10 / 47 | 10 / 22 |
| Loop head, zero-based word index | 61 | 64 |
| Batch / total success-path stack bytes | 112 / 448 | 128 / 464 |

There are 825 unchanged goals outside the helper, compared by ID, goal
digest, class and dependencies. The helper keeps one goal, retires 18 and
introduces 13. [CarryCore](CarryCore.lean.in) checks that the old and new
Core machines have identical transitions. [CarryExecution](CarryExecution.lean.in)
ties the new machine to the 716-byte body, including ADDS, ADCS with XZR,
CSET and the conditional test of the resulting carry bit. The [joint
check](Bridge.lean) compares both binaries at entry, loop heads and returns.
It checks a common unique outcome for both Core programs and both binaries.
The stack, branch traces and execution times can differ.

Run the following after the original verification. Each output must be new.
The decoder comparison uses LLVM's disassembler and accepts `--objdump PATH`.

```sh
audit=formal/native/reconciliation
python3.12 -OB "$audit/carry_verify.py" --base batch-run --archive carry-run \
  --tools "$TOOLS" --lean-bin "$LEAN_BIN" --output carry-check --mutations
python3.12 -OB "$audit/carry_run_tests.py" --base batch-run --archive carry-run \
  --output carry-controls.json
python3.12 -OB "$audit/compare_batches.py" --base batch-run --archive carry-run \
  --tools "$TOOLS" --lean-bin "$LEAN_BIN" --output paired-check
for run in batch-run carry-run; do
  python3.12 -OB "$audit/compare_decode.py" --image "$run/measure" \
    --output "$run-llvm" --lean-bin "$LEAN_BIN"
done
```

The joint check regenerates all Lean inputs, checks the two Rust adapter
guards and 16 measured intervals agree, and runs Lean and leanchecker on
fresh modules. Run each release verifier separately to check its source
certificate and its clean rebuild. The decoder comparison checks all
operands against LLVM and three deliberate changes in each image. The
[carry controls](carry_arm_tests.py) distinguish execution faults from
successful executions with wrong outcomes. In particular, a lost carry
must produce a concrete disagreement on a boundary input.

## Payment validation and column bytes

The [payment release](../../../crates/makoto-cgen/benchmarks/reconciliation/payment.md)
keeps the two-word helper and specializes common payments with no waiver.
A malformed amount takes priority over any kind or flag error. The source
postconditions require an invalid shape for code 7 and a valid receipt
with an actual overflow for codes 4 and 5.

[pay_verify.py](pay_verify.py) regenerates the new source from the original
and checks all source digests and the ordered receipt. The comparison
counts changes to goal digests, classes or dependencies under the same
ID. Of 844 original obligations and 1,162 new ones, 399 are identical,
315 changed under an existing ID, 130 IDs disappeared and 448 are
new. The helper and both callers account for every added or removed ID.
Changed postconditions affect callers and examples. Every new obligation
must replay even if its ID existed in the original proof.

The [row translation](pay_core.py) checks the local types, executable
statements, helper, arguments and instruction sites. The [execution
proof](PayExecution.lean.in) reduces the 187 linked ARM64 words in Lean.
The new cases cover unsigned carry branches, a conditional byte comparison,
a four-bit mask, status selection and testing a materialized carry.
A conditional status must be a byte. The loop has 20 paths and the frame
holds both limbs of the payment balance. The [joint proof](PayBridge.lean)
establishes a unique result for all three Core programs and all three
binaries, including the full record after a refusal.

[ColumnMemory](ColumnMemory.lean) relates `LDRB` and indexed `LDR` to
the addresses within the selected range. Word reads require eight
bytes in little-endian order. An accepted individual store has a nonwrapping
eight-byte range, reads back its payload and preserves the input columns
under the separation hypothesis. [ByteBatch](ByteBatch.lean) replaces list
lookup with direct byte reads at loop heads and proves the same transitions.
The one-call result `payFromBytes` allows per-index memory snapshots after
local writes. `payMillion` uses stable input memory across the 16 checked
ranges. It assumes each call returned success with the requested count.
Construction of the backing buffers and hardware memory behavior remain
outside both theorems.

Start with the original and carry archives used above, plus the new
`pay-run`. The script checks all three manifests, generates a joint proof,
independently verifies the new source certificate and compares a clean
locked rebuild. Use the earlier release verifiers to replay the other two
certificates. Use new directories for outputs.

```sh
audit=formal/native/reconciliation
python3.12 -OB "$audit/pay_verify.py" --base batch-run --carry carry-run \
  --archive pay-run --tools "$TOOLS" --lean-bin "$LEAN_BIN" --output pay-check
python3.12 -OB "$audit/compare_decode.py" --image pay-run/measure \
  --output pay-llvm --lean-bin "$LEAN_BIN"
python3.12 -OB "$audit/carry_run_tests.py" --base batch-run --archive pay-run \
  --pay --output pay-controls.json
python3.12 -OB "$audit/column_tests.py" --imports pay-check \
  --lean-bin "$LEAN_BIN" --output column-controls
```

The default payment proof includes nine altered Core branches and 17 changed
instructions. Thirteen instruction edits must give a specific wrong result
or a concrete disagreement on the selected input. Four must leave execution
stuck. The separate projection controls exercise 23 source and Ofuda edits.
The original column controls compiled two unmodified modules and rejected
13 altered models. The current audit adds [record memory](RecordMemory.lean)
and eight more changes. These checks use locally built imports.

## Batch capacity

The [capacity fixture](../../../crates/makoto-cgen/benchmarks/reconciliation/capacity.md)
selects a loop once at entry. A successful test reserves enough space
for the entire batch. The proof allows every low word to carry on every
row. If a counter or high word lacks that space, execution uses the
original checked path. Both paths return the first failure, its index
and the totals for exactly the accepted rows.

1. The [source replay](room_run.py) verifies the 1,635-obligation Ofuda
   with the frozen tool pair and regenerates the C, object and linked
   function. The four archive inputs are checked against the obligation
   inventories and the hashes of the evidence bytes. The [input
   controls](input_tests.py) also change the outer manifest when changing
   a file. [Rebuilding the Lean modules](room_verify.py) never runs
   the measured executable or loads archived proof objects.
2. [Headroom](Headroom.lean) proves the remaining capacity decreases
   safely. [Core projection](room_core.py) translates all 452 executable
   sites and 16 bounds checks across the six reachable functions. It
   requires the fallback expressions to match the earlier payment
   release. [Core reduction](RoomCore.lean.in) checks both loops and
   the dispatch. Each of seven changes must fail the production
   projection check and exhibit a different result in Lean.
3. The [decoder](room_arm.py) compares the 290 linked words with LLVM,
   including all 69 branch targets. [Entry](RoomEntry.lean.in) covers
   invalid shapes, empty input and live register and spill values at
   instructions 68 and 130. [Iteration](RoomIteration.lean.in) covers
   214 instruction positions on 13 fast paths and 20 checked paths.
   The controls include 16 altered decoder inputs, seven [entry
   changes](RoomEntryControls.lean) and ten iteration changes. Four
   iterations fault and six yield a different result.
4. [Execution](RoomExecution.lean) proves that only reached fast heads
   may rely on the remaining capacity. It connects the two loop equations
   to the unique batch outcome. [Cross-release agreement](RoomBridge.lean)
   compares the outcomes with three earlier Core programs and three
   earlier linked implementations. The 77-instruction adapter and
   281-instruction timing closure reproduce the same ranges.
5. [Record memory](RecordMemory.lean) describes twelve little-endian
   words in a 96-byte record. [Batch memory](RoomMemory.lean) permits
   private writes during a call and proves preservation of input bytes
   when the record is written back. Each of the 16 accepted calls reads
   the preceding output. For one million rows the theorem gives validity,
   exact mathematical sums and maintenance conservation from zero.
   [Writeback](RoomWriteback.lean) inventories all six caller store pairs,
   the spill reload, register restoration and return. The controls
   include three altered instructions in the suffix.
6. [The return trace](RoomTrace.lean) retains the live CPU at the first
   caller store (instruction 272) or the direct restore (279). Replacing
   the suffix with an arbitrary continuation exposes that CPU. Restoring
   the normal suffix gives exactly the ordinary entry and row interpreter
   results. [The last transition](RoomReturns.lean) identifies the
   reached head and actual row. [Physical stores](RoomStores.lean) then
   give the exact record and unchanged bytes outside it on success and
   on partial refusal. An empty batch writes the input totals. Invalid
   shapes skip the caller stores and return code 7.
7. [Batch completion](RoomComplete.lean) rules out a refusal when all
   rows are valid and enough capacity remains. [Ledger completion](RoomLedger.lean)
   checks the 16 measured ranges and constructs a successful execution
   for **any million valid rows** in the initialized column model, starting
   with a zero record. It derives sufficient space from the maximum
   possible number of carries. The result includes the actual writeback
   for every call, exact unbounded sums and conservation. This construction
   chooses stable reads. The preceding return theorem also applies to
   successful executions with the allowed local writes.

These proofs operate on the tagged instruction model. The caller record
has a byte interpretation and the column reads have checked addresses.
Spill slots, descriptors and register values still rely on the layout
and execution assumptions below.

On 14 December 2026 Lean 4.30.0 and leanchecker accepted 39 freshly
built modules. Each proof starts only after both checks have passed for
every import. The [offline archive reader](room_archive.py) compares
the recorded proof inventory, regenerated Lean inputs and dependencies,
rebuilds, boundary checks, Linux transcripts and paired measurements.
It requires the retained archive. Use the commands below for a new build.

Use the [preparation and measurement commands](../../../crates/makoto-cgen/benchmarks/reconciliation/capacity.md#reproduce)
to create `room-run`. Keep the other three releases, `TOOLS` and
`LEAN_BIN` from the preceding sections. All output paths must be new.

```sh
audit=formal/native/reconciliation
python3.12 -OB "$audit/room_run.py" --archive room-run --tools "$TOOLS" \
  --base batch-run --payment pay-run --output replay.json
python3.12 -OB "$audit/room_tests.py" --archive room-run --tools "$TOOLS" \
  --base batch-run --payment pay-run --output projection-controls.json
python3.12 -OB "$audit/input_tests.py" --archive room-run --tools "$TOOLS" \
  --base batch-run --carry carry-run --payment pay-run
python3.12 -OB "$audit/build_tests.py"
python3.12 -OB "$audit/room_verify.py" --archive room-run --tools "$TOOLS" \
  --base batch-run --carry carry-run --payment pay-run \
  --lean-bin "$LEAN_BIN" --output room-proof
python3.12 -OB "$audit/column_tests.py" --imports room-proof \
  --lean-bin "$LEAN_BIN" --output memory-controls
```

## Assumptions and open work

The checked model starts at the batch function with the Darwin ARM64
little-endian ABI. It assumes initialized, naturally aligned, stable,
nonwrapping ranges, a writable exclusive 96-byte totals record disjoint
from all inputs, eight readable 16-byte descriptors, and a private
frame below the aligned incoming stack pointer, 112 bytes in the original, payment and capacity versions
and 128 in the wrapping-only version. The first seven
descriptor addresses arrive in x1 through x7 and the eighth at the
incoming stack pointer. On valid shapes the list models exactly those
eight columns in order. The result is x0 and the low byte of x1.
Padding, timing and transient processor state are unobserved.

The timed path additionally assumes the observed Rust layouts of the
closure capture, column vectors and return tuple, and the correct input
and output pointers on entry. In this build each vector occupies 24 bytes,
with its data pointer at offset 8 and its length at offset 16. The closure,
adapter and batch routine together require 448 or 464 bytes of private
stack on the respective success paths. The Rust assertion handler must not return. Neither the
tuple nor the vector layout is a portable Rust ABI.

The audit still trusts the Mach-O extraction and byte export, the Core
translator and the interpretation of its supported operations, the
instruction semantics and tagged memory model, the ABI mapping, the Rust
adapter and closure lifts, and the Lean kernel. The proof checks the
generated Core expressions against the row rule and independently reduces
the interpreted instructions. It does not formalize the correspondence of
the instruction model to hardware or of arbitrary Core to the source language.
The installed source verifier remains independent of Lean. This audit
does not certify the surrounding timing loop, the linker, the entire executable,
the Linux binaries, or code generation for other programs. For the wider
scope see the [source soundness audit](../../../docs/native-proof-soundness.md)
and [ARM64 inventory](../../../docs/arm64-qualification-inventory.md).
