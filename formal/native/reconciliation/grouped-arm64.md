# Grouped reconciliation on Darwin ARM64

This qualification covers the [opt-in grouping pass](../../../crates/makoto-cgen/benchmarks/reconciliation/blocked.md)
on one pinned Makoto 0.2 release. The initial C, grouped C, Mach object,
batch, scalar function and each of the four measured Mach-O files have
separate identities. The [earlier qualification](README.md#independent-arm64-qualification)
concerns a different, 989-word function. Its machine proofs cannot certify
the 422-word grouped function.

For the complete kernel replay of the fixed retail input, start with
[the instruction trajectory](retail-trajectory.md). The separate
[allocation audit](heap-prefix.md) follows temporary storage across
the first 96 instructions of a second instrumented run.

## Reproduction

Run `sh formal/native/reconciliation/vector_checks/test.sh` with a
Kamotsu built from this checkout. The [sparse inputs](vector_checks/fixtures/README.md)
exercise 479 individual instruction edits, both Rust relocation layouts
and all 146 caller accesses. The native driver also checks 36 recorded
observations. With the [maintainer environment](README.md#reproduce-the-independent-checks),
repeat the solver and architecture checks on the original inputs.

The [independent scalar reference](vector_trials/README.md) checks the
complete input and expected result streams for the grouped emulator and
both Sail modes. It also reproduces the retail columns and all 17 prefix
ledgers. Run its standalone replay and the live instruction controls with
the same toolchain.

```sh
d=formal/native/reconciliation
sh "$d/vector_trials/test.sh"
engine=$(mktemp -d)/engine
sh "$d/pcode_effects/engine.sh" SITE_PACKAGES/pypcode "$engine"
sh "$d/grouped_isa/test.sh" "$Z3"
sh "$d/grouped_steps/test.sh"
sh "$d/vector_isa.sh" --controls --engine "$engine"
sh "$d/linked_caller/test.sh" "$Z3"
sh "$d/vector_caller.sh" --controls --engine "$engine"
sh "$d/suffix_results/test.sh"
sh "$d/vector_scalar.sh" --result --controls
sh "$d/vector_scalar.sh" --selector --controls
```

The [entry, step and scalar checks](vector_paths/README.md) replay 89
observations and 51 instruction edits. Repeat the first 33 edits with
Z3 on the pinned subranges. The remaining 18 use Capstone as well and
require the two full scalar links for a live run.

```sh
sh "$d/vector_paths/test.sh"
sh "$d/vector_proof/test.sh"
sh "$d/vector_proof/run.sh" entry --controls
sh "$d/vector_proof/run.sh" step --controls
sh "$d/vector_scalar.sh" --controls
# With the grouped timing archives installed
sh "$d/vector_scalar.sh" --controls target/services-02/niuepay-vector
```

A checker that ends with status 0 and prints nothing has failed.
[ask_checker.sh](ask_checker.sh) refuses it in `vector_proof`,
`vector_isa.sh`, `vector_caller.sh`, `vector_sail.sh`, `vector_segmented.sh`
and `qualify_collected.sh`. Its test repeats a driver once for each command
of each program that the driver calls, with that command silent. Name
finished builds in the variables that the driver reads, such as
`VECTOR_PROOF`.

```sh
sh "$d/ask_checker_test.sh"
sh "$d/ask_checker_test.sh" "$d/vector_proof/run.sh" step --controls
```

The [Rust reader](vector_checks/src/rust.mkt) checks the loop, all
eight cold calls, the source positions and the three formatters.
With the collected and vector timing archives installed, repeat each
whole-image comparison and its 11 controls, including a signed-page edit.

```sh
for kind in chain slices; do
  sh "$d/vector_control.sh" --controls target/services-02 --kind "$kind"
done
```

Use the [maintainer environment](README.md#reproduce-the-independent-checks).
The two Sail files must be siblings from the same pinned revision. Use
`py` from the Python 3.12 environment and `LEAN_BIN` from Lean 4.30.0.
The local evidence tree includes generated inputs and certificates. It
is outside version control. Run from the repository root.

```sh
d=formal/native/reconciliation
export KAMOTSU="$PWD/target/makoto/bin/kamotsu"
e=target/services-02
a="$e/niuepay-machine/vector"
work=$(mktemp -d)
commit=329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8
for file in instrs64.sail v8_base.sail
do
  curl -fL "https://raw.githubusercontent.com/rems-project/sail-arm/$commit/arm-v9.4-a/src/$file" -o "$work/$file"
done
sail="$work/instrs64.sail"
export UNICORN_SDK="$sdk" SLEIGH_ENGINE="$engine"
PYTHON="$py" sh "$d/vector_verify.sh" --evidence "$e" --output "$work/verify" \
  --sail "$sail" --proofs "$a/proofs" --lean-bin "$LEAN_BIN"
PYTHON="$py" sh "$d/qualify_collected.sh" --grouped --evidence "$e" --output "$work/studies"
sh "$d/qualify_collected.sh" --objects --evidence "$e"
```

The first command regenerates Lean sources, checks them with Lean and
leanchecker, reconstructs the solver problems and replays the certificates
in `chain`, `slices` and `caller`. Only the emulator executes image bytes.
The second command recomputes the clocks in the two studies. The last
command requires the matching local Darwin Clang. It recompiles the C
object and requires its recorded digest. The archived Rust sources are
only checked against their digests. It compares all 16 sections, entry
addresses, dynamic fixups and the actual wrapper call of the two retained
builds. Their file digests differ because the linker records build-specific
metadata.
[The observation driver](grouped_observe.sh) supplies the inputs of the
first command. It runs one checker for each requested report, in its own
process.

The [Sail execution check](#sail-execution) is separate. Use a local
Clang, zlib and 64-bit GMP. The command below uses the Homebrew GMP
prefix. Use the same shell variables and evidence as above. Set
`MAKOTO_DRIVER` to the self-hosted package driver. Set `KAMOTSU` to a
Kamotsu from this checkout for the packages that the driver cannot read yet.
Set `sdk` to the Unicorn SDK that holds `include/unicorn` and
`lib/libunicorn.a`.
The [native source reader](sail_snapshot/src/main.mkt) checks the
compressed snapshot, decompressed C and each
runtime source and header against pinned SHA-256 digests before
compiling them in a fresh directory. The generated model is 159 MiB.
The executable under test only enters the model as data.

```sh
git clone --filter=blob:none --no-checkout --depth=1 --branch 0.17.1 \
  https://github.com/rems-project/sail.git "$work/runtime"
git -C "$work/runtime" checkout 8217b279ef55b3c32e792b9683a75f2ce0cfad29 -- 'lib/*.c' 'lib/*.h'
curl -fL "https://raw.githubusercontent.com/rems-project/sail-arm/$commit/arm-v9.4-a/snapshots/c/armv9.c.gz" \
  -o "$work/armv9.c.gz"
sh "$d/vector_sail.sh" --snapshot "$work/armv9.c.gz" \
  --runtime "$work/runtime/lib" --gmp "$(brew --prefix gmp)" \
  --evidence "$e" --extended-steps --retail --unicorn-sdk "$sdk" > "$work/sail-retail.json"
sh "$d/sail_results/test.sh"
sh "$d/retail_link/test.sh"
sh "$d/sail_trials/test.sh"
sh "$d/sail_host/test.sh"
sh "$d/vector_sail.sh" --controls --unicorn-sdk "$sdk"
```

The mixed and Unicorn-only executions use the Unicorn C headers and static archive
from the installed SDK. For a standalone comparison with previously
built Sail steps see [the native launcher](retail_link/README.md).
For the three Unicorn-only runs use `sh "$d/retail_link/run.sh" --unicorn "$sdk" "$e/niuepay-vector/chain/measure"`.
To replay the grouped cases with that SDK, run

```sh
for kind in chain slices; do
  sh "$d/vector_execution.sh" --image "$e/niuepay-vector/$kind/measure" \
     --kind "$kind" --sdk "$sdk"
  sh "$d/vector_fields.sh" --image "$e/niuepay-vector/$kind/measure" \
     --kind "$kind" --sail "$sail" --mutations
done
```

Omit `--extended-steps` for one deterministic trial per word. Adding
`--extended-batches` runs a separate, longer corpus of 253 calls per
link, including the length boundary. The figures below use 12 per link.
The [report checker](sail_results/README.md) also replays retained
reports without running a model. Supply the directory containing
`sail-single.json` and any optional extended or independent reports.

```sh
SAIL_ARCHIVE="$e/niuepay-machine/vector" sh "$d/sail_results/test.sh"
```

For the [segmented retail run](#segmented-retail-run), keep the same
snapshot, runtime and toolchain. Use a new output directory. The first
command builds the upstream emulator, runs the 33 pieces and saves the
raw outputs. Reduce `--jobs` to limit simultaneous model processes. The
[standalone schedule replay](retail_schedule/fixtures/README.md) uses
synthetic control words when `RETAIL_ARCHIVES` is unset. Supplying the
archive root below checks the primary image and its rebuild when present.
The segmented and uninterrupted runs read the Unicorn folder from
`UNICORN_SDK`. `PYTHON` runs the [release reader](adaptive_rows.sh).

```sh
export UNICORN_SDK="$sdk" PYTHON="$py"
sh "$d/vector_segmented.sh" --evidence "$e" --lean-bin "$LEAN_BIN" \
  --output "$work/retail" --snapshot "$work/armv9.c.gz" \
  --runtime "$work/runtime/lib" --gmp "$(brew --prefix gmp)" --jobs 16
segments="$work/retail/segments"
RETAIL_ARCHIVES="$e" sh "$d/retail_schedule/test.sh"
sh "$d/memory_footprint/test.sh"
sh "$d/vector_segmented.sh" --controls --archive "$segments" --evidence "$e"
```

To recheck a retained run without compiling or running Sail, point
`--archive` at the directory of numbered segments. This regenerates the
inputs, program counters, Unicorn observations and Lean proofs. It only
checks the consistency of recorded model responses. It cannot establish
that the model produced the files.

```sh
saved="$e/niuepay-machine/segmented"
sh "$d/vector_segmented.sh" --evidence "$e" --lean-bin "$LEAN_BIN" \
  --archive "$saved/segments" --output "$work/rechecked"
cmp "$saved/checked.json" "$work/rechecked/checked.json"
```

The [uninterrupted run](#uninterrupted-retail-execution) uses the same
runtime and inputs. The first command runs the complete model on a single
thread. It can take several hours on a shared machine. Its only input
packet is the boot image. The second command additionally checks the seed,
the exact PC sequence and the conditional noninterference theorem with
Lean. Use fewer workers for the seed proof to reduce memory use.

```sh
sh "$d/vector_segmented.sh" --continuous --evidence "$e" --lean-bin "$LEAN_BIN" \
  --snapshot "$work/armv9.c.gz" --sail-source "$sail" --runtime "$work/runtime/lib" \
  --gmp "$(brew --prefix gmp)" --output "$work/continuous"
sh "$d/retail_seed_audit.sh" --evidence "$e" --lean-bin "$LEAN_BIN" \
  --snapshot "$work/armv9.c.gz" --sail-source "$sail" --jobs 5 \
  --archive "$work/continuous/run" --output "$work/certified"
cmp "$work/continuous/checked.json" "$work/certified/checked.json"
cmp "$work/continuous/support.json" "$work/certified/support.json"
```

To regenerate the same checks from retained observations, replace the
fresh model run with the following commands. The two archive readers
verify consistency. Neither one authenticates how the files were produced.
The seed check with just `--evidence`, `--lean-bin` and `--output` runs
independently of the Sail files.

```sh
whole="$e/niuepay-machine/continuous"
(cd "$whole" && shasum -a 256 -c SHA256SUMS)
sh "$d/vector_segmented.sh" --continuous --evidence "$e" --lean-bin "$LEAN_BIN" \
  --archive "$whole/run" --snapshot "$work/armv9.c.gz" --sail-source "$sail" \
  --output "$work/archive"
cmp "$whole/checked.json" "$work/archive/checked.json"
sh "$d/retail_seed_audit.sh" --evidence "$e" --lean-bin "$LEAN_BIN" \
  --archive "$whole/run" --snapshot "$work/armv9.c.gz" --sail-source "$sail" \
  --jobs 5 --output "$work/certified"
cmp "$whole/certified/report.json" "$work/certified/report.json"
PYTHON="$py" sh "$d/qualify_collected.sh" --replicas --evidence "$e" --output "$work/studies-all"
cmp "$whole/timings/summary.json" "$work/studies-all/summary.json"
```

To produce fresh certificates instead of using the archive, use an empty
parent directory. The replay executable accepts only the regenerated CNF
and a bounded proof copied to a private directory.

```sh
mkdir "$work/proofs"
for kind in slices chain
do
  sh "$d/vector_isa.sh" --image "$e/niuepay-vector/$kind/measure" \
    --kind "$kind" --proof "$work/proofs/$kind" --sail "$sail" \
    --engine "$engine" --unicorn-sdk SITE_PACKAGES/unicorn \
    --cadical "$LEAN_BIN/cadical" > "$work/$kind.json"
done
sh "$d/vector_caller.sh" --isa --image "$e/niuepay-vector/chain/measure" \
  --engine "$engine" --proof "$work/proofs/caller" --sail "$sail" \
  --cadical "$LEAN_BIN/cadical" > "$work/caller.json"
```

## What is checked

The [native report reader](grouped_reports/README.md) checks the two
measured links, their rebuilds and the joins between independently
produced reports. Run its offline controls, the independent timing gate
and the optional retained-report checks from the repository root.

```sh
sh "$d/grouped_reports/test.sh"
sh "$d/qualify_collected.sh" --controls
GROUPED_ARCHIVE="$e/niuepay-machine/vector" sh "$d/grouped_reports/test.sh"
```

[The grouped checker](grouped_project/README.md) regenerates the 147 checked Core sites
for `add` and `record_one`. It checks the original release inventory,
including all 1,756 obligation IDs and evidence digests, the empty trust
ledger, the source tree and the original C digest. The native receipt
covers the original source. This inventory check by itself does not
replay the native proof rules. The [earlier release check](README.md#reproduce-the-independent-checks)
uses the frozen compiler pair for that step.

The original thirteen modules contributed 119 Lean dependency reports.
[BlockedSource](BlockedSource.lean) relates the twelve ledger words, count
and status to the reference loop over the projected `record_one` and to
`BatchPost`. It covers invalid shapes, first-error priority and publication
of the accepted prefix. [BlockedRow](BlockedRow.lean) connects unsigned
subtraction, both flag masks and payment assessment to the row rules.
[BlockedLoop](BlockedLoop.lean) proves that 32 steps of eight rows give
the grouped validation result and exact credits. [BlockedTotals](BlockedTotals.lean)
justifies combining the two carry lanes and committing a complete group
only if every credit fits. The Lean proof takes ordered typed rows and
their lengths as inputs.

The following checks link that model to the pinned instructions. The
public entry uses zero-based word indices. A failure in any guard must
leave the previous totals and cursor available for the scalar call.

| Linked region | Coverage | Invariants checked |
| --- | ---: | --- |
| [Entry and return](vector_proof/src/entry.mkt) | 0–71 and 412–421 | Eight shape decisions, 96-byte ledger, short path, register restoration and return count |
| [Vector step](vector_proof/src/step.mkt) | 72–279 | 26 loaded values, 400 input bytes per step, 11 vector accumulators, loop bounds, masks and exits |
| [Commit and suffix](vector_proof/src/commit.mkt) | 280–411 | Seven guards, rollback, two 64-bit counts, five 128-bit sums and all eight suffix arguments |
| [Scalar access](scalar_suffix/README.md) | 1,527 words | Twelve impossible edges exclude 472 words. All 1,055 remaining words have access, stack and progress checks |
| [Scalar arithmetic](suffix_results/README.md) | Same scalar function | 55 paths, 64 arithmetic refutations and two carry identities for the checked and fast loops |
| [Scalar selector](vector_checks/src/selector.mkt) | 577 of the scalar words | 256 adjacent changes across 257 bytes and the exact 1,024-row and 96-change thresholds |
| [Chain caller](linked_caller/README.md) | 479 additional words | Thunk, closure, adapter, 16 ranges, 32 mismatch edges, assertion setup, atomic increment and both outgoing calls |

The grouped frame needs 448 bytes. The scalar frame adds 640 bytes.
Peak depth is 1,456 bytes with the wrapper, closure and adapter. The
assertion path uses 816 bytes. The caller checks 33 separation conditions.
The operand, arithmetic and memory checks use different representations.
Their agreement depends on the transcribed interfaces, instruction
semantics and the exact byte identities checked by the harness.

## Instruction evidence

| Link and regions | Words | P-code operations | Local paths | RUP certificates |
| --- | ---: | ---: | ---: | ---: |
| Both batch and scalar, per driver | 1,949 | 12,791 | 2,186 | 62 |
| Additional caller and assertion code in the chain | 479 | 1,680 | 524 | 17 |
| Complete selected chain regions | 2,428 | 14,471 | 2,710 | 79 |

[Structured decoding](vector_operands/README.md) reconstructs 4,810 operands from
11,393 named fields across 68 Sail clauses per driver. The check includes
199 direct edges, 400 memory operands, addressing modes, aliases and flag
writes. It rejects twenty changes below the byte identity check.
[Instruction comparison](grouped_isa/README.md) and [caller comparison](vector_checks/src/caller_isa.mkt)
compare independent effects to AArch64 SLEIGH p-code. The grouped code
also has 31,184 Unicorn single steps per driver. In the CNF check a
64-bit unsigned quotient is an arbitrary bit vector shared only by
identical ordered input bit circuits. Division by zero remains an
explicit instruction decision. The separate Z3 check uses unsigned
division directly.

The pinned SLEIGH translation leaves the upper Q-register bits unchanged
on two BSL instructions and one UADDLV. The checker requires the raw
disagreements, verifies the untouched high bits, then applies a separate
zero-extension rule at exactly those words. [BlockedVSet](BlockedVSet.lean)
checks the five selected BSL, UADDLV and UMAXV words against a hand
translation of the enabled AdvSIMD cases and the two `V_set` choices.

The replay extracts the four little-endian bytes at each of those five
sites and at all 16 scalar EXT sites. It requires identical projections
from all four measured links. [BlockedHelpers](BlockedHelpers.lean)
reassembles the words in Lean, checks the five register cases and
decodes each EXT destination, source pair and byte offset. For arbitrary
incoming registers it proves that each EXT puts the last byte of its
first source before the first 15 bytes of its second source. It proves
agreement with the shift expression used by the instruction checker.
This includes reads from the destination register. A changed BSL
destination and a changed EXT offset each failed the Lean check.
SLEIGH still needs the supplied definitions for those 16 extracts, two
byte maxima and one widening sum. The extraction of the sites from
Mach-O and the transcription of these operations remain trusted.

## Sail execution

The [upstream C snapshot](https://github.com/rems-project/sail-arm/blob/329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8/arm-v9.4-a/snapshots/c/README.md)
was generated with Sail 0.17.1 from [Armv9.4-A revision f7e11ae](https://github.com/rems-project/sail-arm/tree/f7e11ae2622b099bfe5211aa7c37e38b9a653afb/arm-v9.4-a).
The A64 instruction file at the later decoder pin differs only in
the relocation of the `return_exception` declaration. Both revisions
have the same `V_set` function. Other files differ in address translation
events, reduction constraints, branch bookkeeping and reset handling.
The results describe the upstream snapshot. They do not establish
equivalence of the two complete revisions. The
[branch-state check](branch-helpers.md) exhibits a concrete difference
at reset and after the conditional transfer at `0x100184990`.

The [adapter](vector_sail.c) initializes the model and sets up non-secure
AArch64 EL0 with masked interrupts. The modeled MMU has a 39-bit virtual
address space and a 40-bit physical address range. The 4–5 GiB region
is read-only executable at EL0. The 5–16 GiB region is writable and
execute-never. The model's `step_model` performs the instruction fetch,
page walks, decode, execution, PC update and cycle end. A trap, change
of exception level or missing return stops the check. The adapter
supplies the initial page table, code, data and register state.

The [single-step check](instruction_trials/README.md) compares the independently
lifted effects against all 31 general registers, 32 Q registers, SP,
NZCV, PC, instruction bytes and the affected data page. The two builds
of each driver must have identical region bytes and entry addresses.
The check runs one representative of each pair. Its inputs include
states that the whole program would never reach.

The extended check ran 16 inputs per instruction with seed 8923061.
All 70,032 single steps matched. It observed both destinations at
all 327 conditional sites, counting the two driver links separately.
The initial one-input run was repeated with a separately linked
adapter and the same compiled model object. Its report was identical.

| Driver | Instruction words | Steps | Both branch outcomes |
| --- | ---: | ---: | ---: |
| Slices, batch and scalar | 1,949 | 31,184 | 141/141 |
| Chain, batch and scalar | 1,949 | 31,184 | 141/141 |
| Chain, caller and assertion path | 479 | 7,664 | 45/45 |

The [complete batch trials](vector_trials/README.md#sail-requests-and-returns) executed 35,733
instructions in each driver, covering success and all seven error
codes. A 256-row group committed, a 257th row ran through the scalar
tail, and two refusals returned accepted prefixes of 257 and 294.
The comparison includes each ledger byte, the return pair, preserved
registers, input columns, descriptors and stack guards.

Two [relocated executions](sail_host/src/refusal.mkt) begin at the chain thunk
with invalid first kind and zero amounts. The relocation places the
counter in the writable region. Starting at zero took 6,116 instructions
and stopped at the synthetic resolver address with counter one. Starting
at 2⁶⁴−1 took 6,120 instructions and stopped at the diagnostic routine
with counter zero. Both left the caller result untouched. The checks
cover the outgoing arguments, SP and return address. Neither callee ran.
These are single-threaded final-state comparisons. They cannot rule out
redundant stores or establish atomicity under interference.

### Successful retail caller

The [mixed execution](retail_link/README.md) runs the same relocated
thunk, closure and adapter in Sail and Unicorn on a million seeded rows.
Unicorn executes all 16 linked batch calls, including the fallback.
At every batch return the comparison checks the count, status, frame
and twelve ledger words against the expected prefix. It transfers the
stack and visible registers from Unicorn into Sail to resume the caller.
At every subsequent entry and the final caller return it checks the
actual stop address before comparing the two machines. Unicorn clears
translated blocks as the entry and return addresses exchange roles.

The caller executed 1,472 Sail steps. All 17 stops agreed on 66
registers and the complete 4 KiB stack, code, capture, header and
result buffer. The final check compared all 50,000,000 input bytes.
The result had 199,782 maintenance and 800,218 payment receipts and
matched all five amount totals. The transfer at each batch return
assumes that changes to other machine state cannot affect subsequent
caller execution. The following check includes the batch instructions.

### Segmented retail run

[The Makoto predictor](retail_schedule/src/trace.mkt) reconstructs the expected instruction
addresses from the measured chain image, the 16 call sites, the 116
control words on the successful path and the receipt kinds in each
scalar suffix. It verifies the input column identities, checks the
row predicates and bounds the seven cumulative quantities before
checking the 17 published ledger snapshots.
It predicts 3,891 complete groups of 256 and 3,904 scalar rows.
The 15 full calls each handle 65,535 receipts. The last handles 16,975.

[Unicorn](segment_trial/README.md) supplies proposed states at the thunk,
each batch entry and return, and the final caller return in one
uninterrupted execution. These proposals
are checked by running each transition in a fresh [Sail process](vector_segmented.sh).
An entry includes the measured image, capture, header, entire 4 KiB stack,
96-byte result, 31 general registers, 32 Q registers, SP, PC and NZCV.
Each batch also receives exactly its slices of the eight input buffers.
The verifier compares the resulting state and all supplied bytes directly.
It checks call descriptors, count, status and ledger before accepting a
boundary. The output must remain untouched until the last caller segment.

The 33 model executions matched all 34 checkpoints from the uninterrupted
Unicorn run. The final 96 bytes represented 199,782 maintenance and
800,218 payment receipts. In addition to the count and status, all
16 calls returned the expected ledger. The SHA-256 of the concatenated
little-endian 32-bit PC offsets from `0x100174000` was
`e45c62c5aa623a6dc734502082919ff19d0f523e3aa8950922a346ef53d03288`.

| Measured quantity | Count |
| --- | ---: |
| Caller instructions in 17 segments | 1,472 |
| Batch instructions including scalar suffixes in 16 segments | 20,068,507 |
| Total instructions | 20,069,979 |
| Instruction bytes fetched | 80,279,916 |
| Data bytes read, including repeated reads | 50,923,864 |
| Data bytes written, including repeated writes | 418,392 |
| Page-table bytes read | 217,952,040 |

The input read set was 49,987,728 bytes. The scalar suffixes skipped the
two eight-byte assessment fields on 767 maintenance rows. Each group
read all eight fields of each row, including maintenance assessments.
The Sail model object rebuilt byte for byte. A separately linked adapter
repeated the initial, second and final caller segments with identical
responses, PC traces and memory logs.

The [trace recorder](vector_trace.h) records each PC before `step_model`.
During each step the pinned runtime's byte primitives record read and
write counts and a two-bit mask per byte. A write to an input or page
table, a data access outside the supplied objects, or a trap aborts
execution. The [Makoto memory check](memory_footprint/README.md) compares
these records with [Unicorn observations](segment_trial/README.md) and
independently predicts the column byte sets. It derives
the total transfer volume and number of descriptor reads from the linked
load and store words, effective alignment and the snapshot's split rules.
The observed masks and per-object totals do not establish the order of
data accesses or the number of reads at each address. The
[segment controls](segment_trial/controls.sh) change 22 parts of the last
batch evidence individually, including a high Q bit, PC offsets,
read and write counts, a page-table count and access masks. All failed
verification. Moving one step to the next segment, changing either of
two projected registers or altering any of three tested prefix bytes
also failed.

[BlockedChain](BlockedChain.lean) extends the source proof to all 16
calls for arbitrary opening totals and one million typed rows. It
identifies the failing call and exact accepted prefix on a refusal.
[BlockedColumns](BlockedColumns.lean) proves that the byte reader gives
the same report given initialized columns and the required descriptors.
It checks D and Q lanes, scalar fallback and partial tails. It models
values, with eager reads of a reached group.

[SegmentReplay](SegmentReplay.lean) proves when separate executions
compose and gives a counterexample for a machine with hidden state.
[SegmentRetail](SegmentRetail.lean) specializes it to the 34 full
checkpoint projections and 33 exact durations generated by
[the Makoto projection tool](segment_frames/src/main.mkt). It packs the
scalar and vector registers and both memory buffers in little-endian
order, checks each endpoint and checks all 17 seeded prefix records
against the Lean source. The host checks the generated source digest
before submitting it to Lean. [RetailResult](RetailResult.lean)
proves that a million valid rows starting at zero cannot overflow and
connects the seven measured sums to the 96 physical result bytes.
[RetailColumns](RetailColumns.lean) ties the row list to the initial
memory, derives the eight descriptor pairs at each reached call and
relates the byte reader to the returned ledger.
[RetailPrefixes](RetailPrefixes.lean) checks the ledgers on entry to
and return from each batch, including the accepted count and status.
The verifier reconstructs its 17 prefix records from the measured inputs.
Together the 21 modules passed 206 dependency checks in Lean 4.30.0 and
`leanchecker`. This includes the earlier thirteen modules.

The machine theorem is conditional. It takes successful segment
executions and a local simulation premise. At each reached step, any
allowed state with the same visible projection must produce the same
visible successor and remain allowed. This includes differences in
hidden architectural state and the backing bytes omitted from each
piece. The checker tests concrete executions. It does not prove that
simulation premise for Sail. The seeded input, validity checks, sums,
snapshot adapter and correspondence between runtime events and Lean
states are also outside the kernel proof.

### Uninterrupted retail execution

The [one-process adapter](vector_continuous.h) initializes 13 memory
objects, including all eight columns, and records the opening register
bank and object bytes. It consumes the end of the input stream before
the first instruction. It calls the model step function in one loop.
At a batch boundary only the observation window changes. There is no
second request, register installation, memory reload or PC correction.
The 33 numbered directories divide the observation files at the call
and return sites. The [checker](sail_packets/README.md) compares their
cumulative offsets, PCs, registers, memory and ledgers against the
independent schedule and Unicorn execution described above. The
[continuous theorem](ContinuousRetail.lean) uses the entire preceding
state at each step. It does not require the local simulation premise for
segment restarts.

On 2026-12-19 one upstream model process executed 20,069,979 steps from
`0x100177628` to `0x340000000`. The raw PC offsets, memory counts and
masks, and state packets were byte-identical to the earlier 33 separate
runs. All 34 visible checkpoints agreed with Unicorn. The 44 monitored
fields had zero deviations in 20,069,980 samples, including boot. The
run contained 3,891 full groups and 3,904 scalar rows. The runtime
recorded 131,203,780 object-byte reads, 418,392 byte writes and
217,952,040 page-table byte reads. All input columns retained their
initial contents. The 96 output bytes agreed with the source result.

The retained `summary.json` describes the independent replay of 28
modules and 273 dependency reports. The combined check in
`certified/report.json` passed 387 dependency reports across 57 modules,
including those 28. Lean 4.30.0 and `leanchecker` ran on regenerated
sources. The two passes produced identical `checked.json` and
`support.json`. The [task list](../../../docs/native-proof-tasks.md#uninterrupted-arm64-retail-execution-on-2026-12-19)
records the manifest and report digests. The archive under `target`
is local to this checkout.

#### From the seed to the result

[RetailDraw](RetailDraw.lean) and [RetailSeed](RetailSeed.lean) define
the receipt stream at seed `0x0123456789abcdef`. The
[qualification driver](retail_seed_audit.sh) pins both driver sources
in both builds. The [Makoto generator](seed_chunks/src/main.mkt) checks
all 50,000,000 column bytes, then proposes cursor and sum values.
Lean recomputes the stream in 1,954
kernel reductions of up to 512 rows and joins them across all 16 calls.
It checks the final cursor `0xff8d2e91565dc952` and the 17 prefix
ledgers, including the opening zero. [SeededRetail](SeededRetail.lean)
derives row validity, sums and the successful source result without any
machine hypothesis. It still takes a premise that the entry memory
contains those bytes and descriptors. Agreement between Rust driver
semantics and the model of its draws is external.

The [PC compressor](retail_trace/src/main.mkt) compares its expansion
with every raw offset and extracts five 4 KiB executable pages.
The [seed audit](retail_seed_audit.sh) supplies the same image to the
[control-word reader](retail_schedule/src/branches.mkt) and the PC
compressor. The latter checks the image identity and the full trace
digest, and reports all 33 segment durations and hashes in order.
The portable test uses synthetic code pages and checks both a simplified
schedule and the [original scalar suffixes](retail_trace/fixtures/README.md).
To predict the full schedule from an archived measurement, run
`sh formal/native/reconciliation/retail_schedule/audit.sh --image "$image"`. [RetailTrace](RetailTrace.lean)
and [RetailFetch](RetailFetch.lean) check the compressed list, the exact
durations, the 971 instruction addresses in twelve ranges and the
little-endian words at those addresses. [SeededSupport](SeededSupport.lean)
uses the write restrictions to preserve the loaded bytes through every
fetch. The [boot projection](boot_monitor/src/main.mkt) checks all 89
counter words and decodes the thirteen spans into a Lean module. Its
standalone test compares the module and three changed versions against
reference digests. With the local Lean dependencies below, the test
also checks which theorems reject each edit.
[RetailMonitor](RetailMonitor.lean) checks disjointness of the
thirteen objects, reassembles twelve block descriptors, derives identity
mapping and disjoint write and execute permissions in the specified range,
and proves that the deviation counters cannot wrap. These claims concern
the observed fields and the descriptor interpretation. Applying them to
the model still requires a faithful monitor, the boot table and a correct
interpretation of its translation controls. This is not a proof of a
general MMU.

#### Which hidden values can vary

[HiddenState](HiddenState.lean) represents a step as a tree of demands
and assignments. A demand can select a fault or another branch. It
proves equal visible steps for changes outside the dependencies of a
faithfully decoded history. [The register reader](hidden_sources/README.md)
indexes 1,391 named register objects and 14,632 generated functions.
The [Makoto graph checker](hidden_graph/README.md) derives decoder
literal masks, follows both call graphs and emits the Lean projections.
It retains symbols with explicit address uses and references outside
ordinary functions. [HiddenClosure](HiddenClosure.lean) checks the
projected graph of 96,909 ordinary edges, 2,750 conditional edges and
19,392 register references. Without filtering dispatch, 38 register
objects fall outside the support.

[HiddenDispatch](HiddenDispatch.lean) checks the necessary literal
bits of the [projected decoder](hidden_sources/src/partition.mkt). The
[Makoto projection](dispatch_planes/README.md) checks the encoding
guards and constructs the bit columns used by Lean. For the 808
distinct instruction words at the 971 sites, 2,747 of the 2,812 A64
clauses cannot match. The A64 mode rules out the other three encoding
calls. This keeps all 65 candidate decoders, even where an earlier
clause may win. In this graph 530 register objects remain in scope
and 861 can vary. [RetailExecution](RetailExecution.lean) derives the
mode and the visited sites from the reference observations and
transfers the prefix ledgers, visible execution and all 96 result
bytes to an entry with the same visible state and changes confined to
those 861 objects. It needs no alternate execution as input.

These conclusions require faithful step semantics and attribution of
every relevant effect to a projected reference. In particular they rely
on the extraction from generated C, correct treatment of aliases, runtime
storage, no undefined behavior and the link between the observations and
the model. The bounds concern register objects, not all hidden memory.
The [live controls](hidden_graph/controls.c) illustrate the difference.
Flipping every bit of `TPIDR_EL0` preserved the first 96-step caller
result. Outside the profile, setting `EDSCR.STATUS` to 19 kept the PC at
`0x100177628` on the first step. The ordinary execution advanced to
`0x10017762c` with the same visible entry registers. An unrestricted
claim about arbitrary hidden state would therefore be false.

#### Register storage and the linked model

The [storage reader](vector_storage.sh) inspects the generated model
object and both linked adapters as data. The [Makoto checker](model_storage/README.md)
reconstructs C layouts, checks symbol ranges, decodes linked address
pairs and branches, and compares register and call edges with the C
graph. The running model used an
existing object. Its SHA-256 matched the new object compiled from the
pinned snapshot. The links differ. There are 39,617 distinct model
function bodies in the first link and 39,084 after duplicate folding
in the second. The checker locates each body by symbol, checks the words
outside relocations and follows 3,321,460 text relocations. There are
36,892 direct register address pairs. All 19,282 distinct generated
register references and 99,611 distinct generated call edges occur in
the source graph. All 1,391 static register objects (10,081 bytes)
are separate in each link. A vector header can point to storage elsewhere.
This check does not prove that dynamic allocations are disjoint or that
all indirect accesses are captured.

These commands apply to the exact retained model links. A new build
may have a different link identity. Only the freshly compiled model
is executed by the live tests.

```sh
obj="$whole/model/armv9.o.bin"
sh "$d/vector_storage.sh" --model "$work/armv9.c.gz" --object "$obj" \
  --link "$whole/model/original.bin" --link "$whole/model/rebuilt.bin" \
  --support "$whole/support.json" > "$work/storage.json"
cmp "$whole/checks/storage.json" "$work/storage.json"
sh "$d/model_storage/test.sh"
sh "$d/vector_storage.sh" --controls
for id in original rebuilt
do
  sh "$d/vector_storage.sh" --controls --object "$obj" \
    --link "$whole/model/$id.bin" --support "$whole/support.json"
done
sh "$d/hidden_sources/test.sh"
sh "$d/hidden_graph/test.sh"
sh "$d/vector_hidden.sh" --controls --snapshot "$work/armv9.c.gz" \
  --runtime "$work/runtime/lib" --gmp "$(brew --prefix gmp)" \
  --image "$e/niuepay-vector/chain/measure"
export MAKOTO_TEST_RETAIL_LEAN="$work/certified/lean" MAKOTO_TEST_LEAN_BIN="$LEAN_BIN"
export MAKOTO_SAIL_SEGMENTS="$whole/run"
sh "$d/boot_monitor/test.sh"
sh "$d/retail_trace/test.sh"
sh "$d/segment_frames/test.sh"
sh "$d/seed_chunks/test.sh"
sh "$d/seed_checks/test.sh"
sh "$d/seed_project/test.sh"
sh "$d/dispatch_planes/test.sh"
sh "$d/retail_seed_audit.sh" --controls
```

The [seed controls](seed_checks/README.md) check all eight columns,
the million-row certificate and the first partial waiver. The linked
trace controls exchange two scalar choices in a batch and require
rejection even though the resulting PC stream retains its size.

The [native packet reader](sail_packets/README.md) reconstructs the
command and opening headers, checks all 89 control words and requires
the 33 cumulative offsets to match the proposed schedule exactly.

```sh
sh "$d/sail_packets/test.sh"
sh "$d/vector_segmented.sh" --continuous --controls
```

For live transport checks, build a local adapter and point the recording
check at the unchecked files. It validates the recording before changing
six observations individually in memory. Keep the executable outside the
archive.

```sh
for name in sail_snapshot step_controls; do
  cp -R "$d/$name" "$work/"
  "$KAMOTSU" --package "$work/$name" build
done
SAIL_SNAPSHOT="$work/sail_snapshot/target/debug/sail_snapshot" \
STEP_CONTROLS="$work/step_controls/target/debug/step_controls" \
  sh "$d/sail_model.sh" "$work/armv9.c.gz" "$work/runtime/lib" "$(brew --prefix gmp)" \
  "$work/adapter" continuous
MAKOTO_TEST_SAIL_ADAPTER="$work/adapter/sail-steps" MAKOTO_SAIL_RUN="$whole/run" \
  sh "$d/vector_segmented.sh" --continuous --controls
```

### Guarded instruction replay

[step_replay.sh](step_replay.sh) adds an independent instruction
interpreter, a second observation channel and an allocation monitor to
the uninterrupted run. Use the same evidence, runtime, model snapshot,
decoder sources and local Lean installation as above. Each output must
be new. The capture needs several GiB of disk space. Live mode links
the guarded model, boots it once and checks its recordings. Archive
mode runs the independent checks on private copies and never executes
a program from the supplied directory.

```sh
sh "$d/step_replay.sh" --evidence "$e" --snapshot "$work/armv9.c.gz" \
  --sail-source "$sail" --runtime "$work/runtime/lib" --gmp "$(brew --prefix gmp)" \
  --lean-bin "$LEAN_BIN" --jobs 5 --output "$work/steps"
sh "$d/step_replay.sh" --evidence "$e" --snapshot "$work/armv9.c.gz" \
  --sail-source "$sail" --archive "$work/steps/run" --lean-bin "$LEAN_BIN" \
  --jobs 5 --output "$work/rechecked"
cmp "$work/steps/retail/checked.json" "$work/rechecked/retail/checked.json"
sh "$d/heap_monitor/test.sh"
sh "$d/heap_sources/test.sh"
sh "$d/sail_heap.sh" --controls
sh "$d/sail_heap.sh" --controls --build "$work/steps/model" --run "$work/steps/run"
sh "$d/step_archive/test.sh"
sh "$d/step_project/test.sh"
MAKOTO_TEST_STEP_HISTORY=1 sh "$d/step_controls/test.sh"
MAKOTO_TEST_STEP_RUNNER="$work/rechecked/retail/lean/check-steps" \
  MAKOTO_TEST_STEP_RUN="$work/steps/run" sh "$d/step_replay.sh" --controls
```

Only use a locally built, trusted model and runner in these tests.
Keep archive inputs outside the build directories.
The [project reader](step_project/README.md) prepares the proof inputs and checks the completed report.
The [Makoto controls](step_controls/README.md) check the pinned observer
sources, add the runtime hooks, reconstruct the 33-part schedule and
check the independent executable's totals and result. They select twenty changes
to the instruction stream. They require the runner to reject each
prefix at the expected step for the expected reason without publishing
a result.
The [heap monitor checks](heap_monitor/README.md) exercise the source
rewriter, two normal exits and 13 specific refusals. Makoto also checks
the linked register placement and generates 44 changes to a complete
capture for independent replay by the snapshot reader.

The 2026-12-20 capture used the pinned generated model object built
locally with the allocation guards. Regenerating the C sources and
headers reproduced every build input. The archived report records a
separate replay of the completed live capture. See the [qualification
log and reproduction commands](../../../docs/native-proof-tasks.md#guarded-arm64-retail-replay-on-2026-12-20).
The full-run check fixes all twelve heap counters for this observer
and build profile. A change to its instrumentation or allocation
behavior requires a new qualification.

#### What each instruction establishes

[RetailDecode](RetailDecode.lean) decodes the instruction fields at
the reached retail sites. Its domain is the loaded image and audited PC
schedule. It does not implement arbitrary A64 encodings. A [caller regression](RetailImmediates.lean) distinguishes the six
MOV aliases of ORR immediate, which preserve flags, from TST, which
updates them. The [array
backend](RetailBackend.lean) refetches the word, computes the next PC
and explicit writes, checks the access policy and replays the ordered
bytes. No later state or register values come from the recorder.
[RetailRefinement](RetailRefinement.lean) proves that a successful
backend step on a valid state implements the normal instruction
semantics, preserves register widths and respects the store policy.

[step_stream.h](step_stream.h) records one little-endian packet for
each instruction. The header contains the next PC, fetched word,
event count, data count, write bit and changed-slot count. A tag denotes
one descriptor byte, instruction byte or indexed data occurrence in
time order. Data occurrences carry an address and byte even when a
write leaves memory unchanged. A change carries its index and 64-bit
value. [RetailDelta](RetailDelta.lean) and [RetailPacket](RetailPacket.lean)
cover all 97 slots, including both halves of every Q register, and
prove that successful records partition the input. [RetailTransfer](RetailTransfer.lean)
checks the transfer order. [RetailCoalescing](RetailCoalescing.lean)
relates shared descriptor reads to the per-byte checks for the 13
boot spans. The monitor checks descriptor values before emitting tags.

[OperationalEffects](OperationalEffects.lean) derives faithful step
semantics for the bounded script machine, including traps. The
[guarded interpretation](OperationalGuard.lean) checks the selected
control and translation profile. [OperationalTrace](OperationalTrace.lean)
proves that changing hidden cells while keeping the values actually
read unchanged preserves the ordered modeled trace and visible outcome,
including early faults. This theorem concerns the modeled events.
The Arm model contains other controls, such as debug halt, that can
affect real execution.

[RetailWalk](RetailWalk.lean) inverts both loops of the replay function
used by the executable. [RetailSchedule](RetailSchedule.lean) recovers
the ordered PCs and all 33 closing observations from successful replay.
[RetailWire](RetailWire.lean) reconstructs the visible states from
the recorded slots and buffers. [RetailEnd.result](RetailEnd.lean)
derives each published byte from replay acceptance and a reference
record. The record describes only the opening, the seed and code
images, the PC schedule and the reference checkpoints. The theorem
constructs a bank satisfying the control and translation profile.
The trace theorem also permits any other bank satisfying that profile.

The kernel checks these implications. The native Lean executable
evaluates the large concrete run. The Lean compiler, external loaders,
extraction of the observations and the connection to the pinned Sail
implementation remain trusted.

#### Decoder arguments, branch paths and the observer

Add `--correspondence` to the archive command above, using a fresh output
directory. Keep `v8_base.sail` beside the pinned `instrs64.sail`. To check the
[Makoto reader](decoder_controls/README.md) and both source projections,
including changed inputs, run

```sh
sh "$d/decoder_controls/test.sh"
MAKOTO_TEST_SAIL_SOURCE="$sail" MAKOTO_TEST_SAIL_SNAPSHOT="$work/armv9.c.gz" \
  sh "$d/sail_correspondence.sh" --controls
```

The [readers](sail_arguments/README.md) follow the positional arguments of
ordinary A64 calls in the pinned Sail and generated C separately. They
check the full Sail clause bodies, C case progression, SEE tests, field
definitions and handler calls. Controls include a shadowed operand, an
extra assignment and octal C literals. [SailFields](SailFields.lean)
compares the resulting tables for
every opcode, initial SEE value and common additional guard. It proves
the C extraction shifts in range and equates each shifted mask to the
source slice. All six groups are checked, including absent calls and
overlapping clauses. The selected retail words never hit the 37
constrained-unpredictable predicates or the extra predicate in clause 661.

For B, BL, B.cond, CBZ, CBNZ and TBNZ the readers also match the
PC-relative decode bodies through the call to execute. [SailControl](SailControl.lean)
proves the projected offset computations equal. [SailSites](SailSites.lean)
includes the reached RET form and checks the visible control effects at
all 116 branch sites for arbitrary register and memory values. This
specialization assumes normal A64 execution with identity branch address
translation, GCS and return authentication disabled and no intervention
from debugging or profiling. The execution functions are modeled by hand.

[SailPath](SailPath.lean) checks the compressed PC list from entry to the
sentinel at `0x340000000`. It rejects addresses outside the exact aligned
site inventory. It permits fall-through for nonbranches, demands
the decoded successor of each direct jump and pushes the address after
each call. Each RET must pop exactly its caller's continuation. For
repeats the checker proves that one iteration reaches a state which
another iteration preserves. For choices it checks both alternatives
against the same stack and successors. The kernel verifies this property
of the expanded path and [counts](SailCensus.lean) the branches without
compiling or running the native step checker. The path permits either
successor of conditional branches. [SailReplay](SailReplay.lean) uses
successful packet replay to fix the actual register-dependent choices.
Substituting projected C branch plans into the guarded machine preserves
its entire ordered event trace, arrival and every published byte. Other
instructions still use the independent interpreter.

[SailEntry](SailEntry.lean) evaluates all 17 even pieces in the kernel
using `RetailDecode.execute`. Entry uses the pinned boot request. Each
of the other 16 pieces starts at the recorded exit of the preceding
vector-processing block. The readable data are the capture pointer,
column headers and current stack. Stores are confined to the stack
until the final 34 steps, when the output becomes writable. A bit-level
proof covers the updated interval. The checker compares all 97 slots
on every step, including both halves of each vector register.

The [Makoto reader](entry_pieces/README.md) walks the original packet
lengths and emits the inputs and expected results. Run
`sh "$d/entry_pieces/test.sh"` to exercise the framing and Lean renderer
with synthetic packets. For each piece, the kernel checks
the step offset, PC list, data-dependent branches, packet bytes,
ending PC, register bank, stack, output buffer and byte counts.
This accounts for 107,714 packet bytes, including 8,260 in the opening
96 instructions. The final piece writes all 96 output bytes and returns
to the sentinel. The second execution theorem for each piece removes
all intermediate PCs and records from its inputs. These theorems
assume the projected opening for each piece and the read-only code
image. They leave the guarded bank, loader, input extraction, and
the intervening 16 vector blocks to the separate checks below.

[SailObserver](SailObserver.lean) inverts the active byte callback format
in [step_stream.h](step_stream.h). For a successful recording, the
descriptor checks, fetch bytes, ordered tags, shared transfer direction
and data payloads determine every reported address, value and direction.
Even identical consecutive writes remain distinct. Given the preceding
bank, a successful sparse comparison and valid replay determine all 97
sampled slots. The theorem needs the correspondence between the actual C
writes and these field equations. It cannot detect an uninstrumented
operation or an incorrect initial sample. The C readers, runtime
conversions, effects of the full Sail handlers, loader and failures
remain outside these proofs. Comparison of the complete packet stream
still uses native execution.

The [standalone replay](../../../docs/native-proof-tasks.md#standalone-kernel-replay-on-2026-12-20)
uses [the Makoto source reader](kernel_bundle/src/main.mkt) and [Lean runner](retail_kernel.sh) to check the pinned Lean sources for
this run and the two allocation captures in fresh directories. The bundle
preserves the observation and checkpoint assumptions. Regenerating the
inputs from the machine trace still requires the capture commands.

#### Full instruction trajectory in the kernel

[TrajectoryLoaded](TrajectoryLoaded.lean) establishes the result from one
boot state and one writable byte map. All 17 caller intervals and 16
vector calls compose without assumed checkpoints. Each data-dependent
step shares its effect between the two projected decoders and arbitrary
surrounding memory. The [replay instructions and assumptions](retail-trajectory.md)
cover the 754-module source archive and 12 additional modules.
[SailDirect](SailDirect.lean) uses projected effects at all 971 sites,
including the memory and vector operations. Each loaded data byte
belongs to a modeled input region or the stack. Readers and input
pins still connect these projections to the external files. The
specialized handler bodies are manual translations.

#### Indirect register storage

[sail_heap.c](sail_heap.c) tracks allocation extents and distinct
identities across resizing. It watches reachable headers, vector
pointers, capacities and limb locations at instruction boundaries.
The [Makoto instrumenter](heap_sources/README.md) guards 516 vector accesses in the
generated model and 168 explicit long-bit header dereferences in the
runtime. The observer also checks Z register access before import and
sampling. Zero-capacity GMP limb storage grants no byte access.

[HeapSafety](HeapSafety.lean), [HeapABI](HeapABI.lean) and
[HeapProvenance](HeapProvenance.lean) check byte ranges, LP64
arithmetic, owner and parent relationships, disjointness and allocation
lifetimes. [OperationalHeap](OperationalHeap.lean) connects successful
modeled heap events to the current allocation table. An old allocation
identifier cannot authorize an operation after an address is reused.
The tables cover register storage. Temporary allocations in the C process
are outside that proof.

The [Makoto witness packer](heap_witnesses/README.md) orders the
allocation records and emits the Lean witnesses and control inputs.
The [isolated first instruction](sail_heap_epoch.sh) additionally
records allocator and runtime operations across a resize. This uses
a separate process whose first instruction packet is compared to the
continuous capture. ASLR addresses vary. The event proof requires
the observed same-address resize. The following commands regenerate
the request from the pinned fixture.

```sh
for name in vector_trials sail_packets; do
  cp -R "$d/$name" "$work/"
  "$KAMOTSU" --package "$work/$name" build
done
"$work/vector_trials/target/debug/vector_trials" retail > "$work/wire"
"$work/sail_packets/target/debug/sail_packets" retail-boot \
  "$e/niuepay-vector/chain/measure" "$work/wire" > "$work/request"
sh "$d/sail_heap_epoch.sh" --build "$work/steps/model" --request "$work/request" \
  --output "$work/epoch" --mutations
sh "$d/heap_certificate.sh" --heap "$work/epoch/heap.bin" --samples 2 \
  --epoch --lean-bin "$LEAN_BIN" --output "$work/epoch-proof"
sh "$d/heap_witnesses/test.sh"
MAKOTO_TEST_HEAP_LEAN="$work/epoch-proof/lean" MAKOTO_TEST_LEAN_BIN="$LEAN_BIN" \
  MAKOTO_TEST_EPOCH_RUN="$work/epoch" sh "$d/heap_certificate.sh" --controls
```

The API and allocator observations do not expose GMP internals.
Allocation IDs belong to the monitor and the model. Raw C pointers
do not carry them. A boundary snapshot cannot exclude transient
changes inside a step. Native memory provenance, correspondence of
all instrumented operations to the modeled events and absence of
races remain assumptions.

#### Allocation lifetimes within one instruction

The following commands use the request generated above and a trusted
local build. They capture two independent executions of the first SUB
instruction. To recheck an existing capture, omit both `--build` and
`--request` and choose a new proof directory. Archive mode only reads data.

```sh
sh "$d/heap_guards/test.sh"
sh "$d/sail_heap_transient.sh" --build "$work/steps/model" \
  --request "$work/request" --run "$work/transient" --output "$work/transient-proof" \
  --lean-bin "$LEAN_BIN"
MAKOTO_TEST_TRANSIENT_RUN="$work/transient" \
  MAKOTO_TEST_TRANSIENT_LEAN="$work/transient-proof/lean" \
  MAKOTO_TEST_LEAN_BIN="$LEAN_BIN" sh "$d/sail_heap_transient.sh" --controls
sh "$d/sail_heap_gmp.sh" --build "$work/steps/model" \
  --request "$work/request" --run "$work/gmp-resize" --output "$work/gmp-proof" \
  --lean-bin "$LEAN_BIN" --mutations
```

The [transient observer](sail_heap_transient.h) records allocations,
retirements, both halves of a resize and the vector and long-bit guards
between samples. The [Makoto checker](heap_guards/README.md) checks both
allocation tables and their address-independent digests. It chooses 21
changes and checks each diagnostic from the [reader](sail_heap_transient.sh),
which reconstructs the whole allocation table at the second boundary.
[HeapTransient](HeapTransient.lean)
checks the register rows and lifetimes touched by the probes. It checks
both directions of the event index, disjoint storage, access bounds and
freshness through reuse. A header with zero capacity grants no limb
access. [HeapTransientRun](HeapTransientRun.lean) checks the gap in
permission between releasing and reclaiming the cycle counter's storage.
The address alone does not identify a live allocation.

The [GMP probe](sail_heap_gmp.h) captures the ARM64 helper bytes around
the allocator callback. [HeapGmp](HeapGmp.lean) interprets the reached
body of `__gmpz_realloc`, including the old limb pointer, callback
arguments and stores of the new pointer and capacity. Its premises
include the callback slot, normal allocator return, preserved registers
and header, and the initial frame. It excludes the caller, stack traffic,
the rest of GMP and other instruction steps. Neither probe establishes
that all C accesses pass through its hooks or that raw pointers carry the
monitor's lifetime identities.

#### Allocation lifetimes across the entry

The [96-step audit](heap-prefix.md) follows the complete caller entry
through the first batch call. It covers 442,036 recorded events, 113
resizes, 28 stack borrows and the post-SUB register reservations. The
separate observer proof checks the inlined GMP limb reads for this
sampler. The remaining 20,069,883 instructions still need equivalent
transient coverage.

## Whole executions and limits

[Batch execution](vector_execution.sh) runs 246 complete calls per
driver against a [Makoto integer reference](vector_trials/src/ledger.mkt).
It checks counter and amount overflow before publishing each row.
Cases reach all seven failure
codes and success. They include a maximum-length batch, invalid lengths,
every overflow field, failures inside the first and later groups and
the actual scalar call and return. [Full-width chain execution](closure_emulator.sh)
checks 35 ledger snapshots, all five high-word carries, a million-row
return and refusals after 0, 65,535 and 999,999 accepted rows.
Run the [periodic input checks](retail_link/README.md#periodic-inputs)
against one measured chain with the Unicorn 2.1.4 SDK.

```sh
sh "$d/closure_emulator.sh" --image "$e/niuepay-vector/chain/measure" \
   --kind chain --unicorn-sdk "$sdk" --mutations
```

[Retail execution](retail_link/README.md) uses the [native fixture generator](vector_trials/src/retail.mkt)
to rebuild the million rows from the Rust seed and checks every slice descriptor and incoming ledger
at a nonzero image slide. Two further runs enter the real assertion
handler. They check counter transitions 0 → 1 and 2⁶⁴−1 → 0 and stop
at the resolver or diagnostic callee. The resolver is a supplied address.

The model assumes an LSE and AdvSIMD capable processor, readable,
stable input buffers, aligned valid stack and descriptor storage,
exclusive writable objects, normal little-endian memory, a valid
loader mapping and no concurrent interference. Trust includes the
translators, byte readers, configured tools, local helper semantics and
the correspondence of each symbolic cut to the next. The Sail trials
cover the uninterrupted seeded chain, selected complete calls and both
failure paths. The loaded-image proof uses projected normal instruction
semantics. The full Sail and generated C handlers, the live loader and
resolver, outbound callees, concurrent memory, resource faults and
timing leakage remain open. The grouped pass speculatively
reads later rows **within** a valid group, even after a row that the
scalar code would refuse. The input contract must permit those reads.
This is an unreviewed S0 qualification.
