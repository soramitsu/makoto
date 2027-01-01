# NiuePay fee reconciliation on Darwin ARM64

This audit checks the linked `record_batch` function in a retained
[benchmark run](../../../crates/makoto-cgen/benchmarks/reconciliation/README.md).
It is separate from the S0 source certificate. The original fixture is the
844-obligation Makoto 0.2 library with `makoto-linear/4`. Its source tree is
`36471a8398efdba82735fe3975c389848454f4c59122de44cf6441c20a34d595`.
The archived run used the frozen `7f2d9dfc…24417d4a` compiler, Apple Clang
21.0.0 and Rust 1.97.1. A compiler that emits a different loop may require
a new decoder, register invariant or proof.

## Grouped ARM64 qualification

The [grouped pass](grouped-arm64.md) checks a separate, opt-in backend
for the pinned 1,756-obligation reconciliation release. Its machine
inventory covers the 422-word grouped batch, the 1,527-word scalar
fallback and 479 additional caller and runtime words. The [timing
study](../../../crates/makoto-cgen/benchmarks/reconciliation/blocked.md)
passed 36/36 in each of four studies using the same 120-pair protocol. The
[Sail execution](grouped-arm64.md#sail-execution) covers the selected
instructions, 24 complete calls and both assertion counter exits.
The [uninterrupted execution](grouped-arm64.md#uninterrupted-retail-execution)
ran all 20,069,979 instructions on one successful million-row chain in
a single Sail process. All 34 checkpoints matched Unicorn and the earlier
[segmented replay](grouped-arm64.md#segmented-retail-run).
The [prefix proof](RetailPrefixes.lean) relates each call's
ledger and the 96 result bytes to the source under explicit assumptions
on the input and machine state. The [seed proof](SeededRetail.lean)
recomputes all one million receipts and the 17 prefix totals in Lean.
The [hidden-state proof](RetailExecution.lean) covers variation of 861
named register objects under explicit model and observation premises.
The section below concerns the earlier collected-first executable.

## Independent ARM64 qualification

This [replay](qualify_collected.sh) checks the retained Darwin chain
and the same batch body in the slice links. Lean follows the measured
closure through its return or entry into Rust's assertion handler.
The external instruction check follows the calling wrapper, the private
panic setup, the shared increment and both branches up to their next
calls. The [timing history](../../../crates/makoto-cgen/benchmarks/reconciliation/order.md)
includes a 36/36 result at both 120 and 600 pairs per block. The
same-binary repeat scored 18/36 at 120 pairs. [Replaying all four
short studies](study_reports/README.md) gives 123/144 blocks passing both checks.

### Reproduce the independent checks

Use the [frozen tools](#adaptive-and-valid-first) and the original
evidence tree. Set `TOOLS` to the trusted compiler pair's directory
and `LEAN_BIN` to the trusted Lean 4.30.0 bin directory with CaDiCaL.
The proof replayer needs a C++17 compiler. Use a new
output directory. The replay creates fresh Lean sources and objects,
reads the timed links as data and uses the emulator for instruction
trials. It does not run an archived benchmark executable.

Set `KAMOTSU` to a compiler built from this checkout. Keep `TOOLS` set
to the frozen pair used for the archived release. For a standalone check,
run `sh formal/native/reconciliation/isa_checks/test.sh`. It validates the
native requests and replays recorded observations without optional tools.
The [controls](isa_checks/README.md) below ask native readers, the Z3
command line, the Unicorn library and the SLEIGH engine again. Both use
the same [Makoto checks](isa_checks/src/main.mkt) for 78 step and circuit
observations, 38 memory checks, 14 layout and Sail checks, 57 SLEIGH
observations and 23 counter and report checks. The
[13 instruction edits](isa_checks/src/steps.mkt) are also used for
`--mutations` on real images. These standalone cases use extracted
words and a synthetic report. Only the full qualification consumes the
linked image, pinned Sail source and Lean evidence.

Run `sh formal/native/reconciliation/handler_checks/test.sh` to replay
the recorded handler observations against a sparse image. This checks
all 91 fetched words, the complete 1,468-row extraction on that fixture,
the dependency order of eight Lean modules and nine expected rejections.
The [handler reader](handler_checks/src/trace.mkt) supplies successor
addresses, stack depths, register values and transfer operands.
It checks the symbolic summaries and rejection transcripts. The primary
and relocated replays use the same schedule. An independent symbolic
walk still derives the original entry state at the atomic boundary.
The [handler command](isa_checks/handler.sh) runs the edits through the
native decoder and the symbolic memory interpreter. The full qualification
also checks the digest of the entire generated Lean module.

Run `sh formal/native/reconciliation/image_fields/test.sh` to check
the native reader on [synthetic Mach-O layouts](image_fields/fixtures/README.md).
It reconstructs a complete 132-page module, checks signed partial pages
and replays 28 file and five source edits. The synthetic links pass the
structure checks and must fail the retained whole-file identities.

```sh
d=formal/native/reconciliation
e=target/services-02
work=$(mktemp -d)
python3.12 -m venv "$work/solver"
py="$work/solver/bin/python"
"$py" -m pip install z3-solver==5.5.0.0 capstone==5.0.9 unicorn==2.1.4 pypcode==4.1.0
sh formal/native/toolchain.sh --prepare snapshot "$work/driver"
export MAKOTO_DRIVER="$work/driver"
site=$("$py" -c 'import os, unicorn; print(os.path.dirname(os.path.dirname(unicorn.__file__)))')
sh "$d/isa_checks/tools.sh" "$work/tools"
sh "$d/pcode_effects/engine.sh" "$site/pypcode" "$work/engine"
sh "$d/isa_checks/controls.sh" steps "$Z3" "$work/tools" "$site/unicorn"
for suite in safety architecture external relocated; do
  sh "$d/isa_checks/controls.sh" "$suite" "$Z3" "$work/tools" "$work/engine"
done
sh "$d/isa_checks/handler.sh" "$Z3" "$work/tools"
commit=329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8
sail="$work/instrs64.sail"
curl -fL "https://raw.githubusercontent.com/rems-project/sail-arm/$commit/arm-v9.4-a/src/instrs64.sail" -o "$sail"
PYTHON="$py" ISA_TOOLS="$work/tools" sh "$d/qualify_collected.sh" --evidence "$e" \
  --tools "$TOOLS" --lean-bin "$LEAN_BIN" --output "$work/run" --z3 "$Z3" \
  --unicorn-sdk "$site/unicorn" --sail "$sail" --engine "$work/engine"
```

`summary.json` identifies the receipt, chain file, batch and four
comparisons separately. A missing instruction, mismatched identity,
unexpected mutation result, undecided solver query or failed Lean check
stops replay. To isolate an instruction or a failed access check, use
the individual commands below on the primary chain. Set `PATH_CONTROLS`
to a built [evidence reader](path_controls), which the last three need.

```sh
image="$e/niuepay-collected/chain/measure"
sh "$d/isa_checks/steps.sh" "$Z3" "$work/tools" "$site/unicorn" "$image" --mutations
sh "$d/isa_checks/access.sh" "$Z3" "$work/tools" "$image" --mutations >"$work/safety.json"
sh "$d/isa_checks/layout.sh" "$Z3" "$work/tools" "$image" "$work/safety.json"
sh "$d/isa_checks/paths.sh" "$Z3" "$work/tools" "$image" "$work/run/isa-paths"
sh "$d/isa_checks/regions.sh" "$Z3" "$work/tools" "$work/engine" "$sail" "$image" \
  "$work/run/arch-proofs" --mutations
sh "$d/isa_checks/relocated.sh" "$Z3" "$work/tools" "$work/engine" "$sail" "$image" \
  "$work/run/counter-proof" "$work/slide" "$LEAN_BIN" --mutations
```

To generate new path certificates separately, pass
`--cadical "$LEAN_BIN/cadical"` and a new directory in place of the
existing proof directory. Replay regenerates every clause set from
the linked instructions before checking its certificate.

### Relocation and the first shared access

The [relocation check](relocation/README.md) uses the same chain file.
It reads the ad hoc signature, section map, fixups and TLV binding.
It generates a Lean table of 1,468 distinct instruction sites and
checks each word against little-endian bytes from the full Mach-O
literal. [Makoto](relocation/src/sites.mkt) checks the six region counts
and every decoded site. [Lean](Relocated.lean)
decodes the relative targets and checks 94 conditional branches, 24
direct jumps, 26 direct calls, 12 ADRP references, five returns, one
indirect call and 1,306 fallthrough instructions. The equations cover
either direction of each branch and the link register. Register targets
remain supplied inputs. PC, continuation and static target fit in 64
bits at any 4 KiB aligned base at or above 4 GiB that fits the image.
The host layout uses the stronger 16 KiB alignment and requires all
host objects outside the image, giving 33 separation checks.

The [joined assertion proof](HandlerClosed.lean) starts with the three
linked instructions at offsets `0x34d8` through `0x34e0`. Given the
closure frame pointer, they construct the two assertion arguments
and enter the 91-word [handler trace](HandlerTrace.lean). This trace
derives the counter input registers. The [memory theorem](HandlerMemory.lean)
checks the 608-byte frame, slot initialization, resolver binding site
and separated address ranges. The [independent trace check](handler_checks/src/main.mkt)
matches decoded observations and the [symbolic replay](runtime_analysis/README.md)
checks the planned transfers across seven blocks, eight loads, 53 stores and 418 initialized
bytes. The eight relocation modules now produce 33 dependency reports.
The three failure-site words are already in the closure and the
handler is already in the prefix. The instruction count stays 1,468.

The private prefix ends with a pointer to the eight-byte counter in
`__bss` and an addend of one. [CounterTrace](CounterTrace.lean)
independently decodes 20 linked words into the restricted operations of
the two continuations. Its standalone theorem takes the prefix register
conditions as input. The joined proof supplies them from the trace.
The model represents LDADD as one relaxed read-modify-write. For any
old counter, the update wraps modulo 2⁶⁴ and TBNZ tests bit 63 of the
old value. The high arm writes exactly four stack words and calls the
local routine at offset `0x445c0`. The low arm reads the resolver from
the first thread-local descriptor at `0x60c00` and transfers to it.
The theorem checks both return addresses, SP, x18, the event trace and
selected argument registers. It assumes normal memory, available LSE
instructions, valid private stack storage and a correctly bound resolver.
It models address calculations as integers under the layout bounds.

The separate SLEIGH check adds 77 p-code operations, 21 local paths and
one RUP certificate. It compares the value projection of the atomic
event, with no claim about interleavings. Combined coverage is 9,100
p-code operations, 1,596 local paths and 48 grouped certificates. The
new check rejects seven edits, including a changed addend, bit index
and indirect call. The two callees, real loader, concurrent memory
model, platform faults, timing leakage and full Arm semantics remain
outside this result. These checks do not change the S0 release stage.

### External instruction semantics

With `--sail`, [the architectural comparison](pcode_effects/README.md) lifts
1,448 linked words to 9,023 [Ghidra p-code operations](https://ghidra.re/ghidra_docs/languages/html/pcodedescription.html).
It checks all 1,575 local paths across the instructions. Each word starts
from arbitrary register values, flags and load results. The comparison
checks path coverage and exclusivity, the next PC, complete NZCV, SP,
integer and AdvSIMD writes, ordered access directions, addresses, widths
and bytes. A different register left unchanged by one model must still
have its original value in the other. Scratch temporaries have to be
defined before use. Unsupported p-code stops the run.

The [Sail reader](sail_masks/README.md) pins [instrs64.sail](https://github.com/rems-project/sail-arm/blob/329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8/arm-v9.4-a/src/instrs64.sail).
It matches the 1,036 clause patterns in source order, reconstructs
each word from fixed bits and fields and checks the mnemonic family.
The two overlapping masks are recorded for MOVI and LD1R. SLEIGH
leaves 16 vector EXT operations as a helper. Its concatenation and
slice are checked against an independent byte selection derived from
the Sail fields. This step is a translation of that operation by hand.
The audit does not run the Sail interpreter or prove its decoder.

Z3 checks each word. The checker groups up to 32 counterexample formulas
from the same function with OR, bit-blasts the resulting 47 groups and
checks a RUP certificate for each. Running `regions.sh` above again
regenerates the formulas without CaDiCaL. Passing an unused directory
and `--cadical "$LEAN_BIN/cadical"` produces new proofs. Omitting
`--sail` from the combined command skips this extension and the layout
report. The source receipt and existing Lean theorems remain unchanged.

The [wrapper and handler](runtime_analysis/README.md) account for ten and 91
additional words. On success the wrapper restores its stack and returns
to the saved PC. On assertion failure the interpreter begins with both
argument pointers and no readable caller stack. It checks the formatting
branches, initialized private loads and pointer forwarding. The private
prefix hands its register and byte state to the shared-access check
at LDADD, file offset `0x214c8`. The [object checks](object_layout/README.md) compose the
208 batch and 146 caller access records with all 16 windows. A second
decode checks the 170 load and 184 store operands at 264 distinct PCs
against these records, including both halves of paired transfers.
The layout check verifies the ranges and 23 required object separations
under the ABI.
The wrapper adds 32 bytes to the original 880-byte stack bound. The
failure prefix needs 816 bytes from wrapper entry.

These are single-instruction equivalences at the unslid addresses with
separate composition checks. They assume accessible normal memory,
including unaligned byte-vector loads, and a valid, disjoint writable
layout. The checks cover sequential AdvSIMD execution. SVE, architectural
faults, runtime mappings, panic synchronization and callbacks, concurrency
and side channels remain outside this result.

### Evidence and trust boundary

* [Independent image reader](image_fields/src/main.mkt). The
  [driver](image_integrity.sh) passes paths to Makoto for bounded snapshots.
  Run `sh formal/native/reconciliation/image_integrity.sh --image "$image" --repeat "$repeat" --proof "$proof" --mutations`
  and add `--replica FILE` for each additional link, up to six. Use regular
  files directly. The snapshot reader rejects symbolic links. The checker
  reconstructs the original 537,368 bytes from 132 page literals to compare the
  entire file, including trailing zeros. Check 131 signed pages on
  each of eight chain files and 108 on each of eight slice files. Check
  segment permissions and all 16 sections of each build against its
  reference. The chain reader also checks function starts, symbol and
  export tables, import ordinals, 636 rebases, six eager bindings and
  72 lazy bindings. Ad hoc signatures protect integrity
  relative to trusted pins. They do not establish publisher identity.
  All 33 file and literal controls failed at the expected checks.
* [Independent effects](instruction_effects/README.md). A [native
  decoder](instruction_operands) reads the operands of 281 caller, 77
  adapter and 989 batch words. The
  [step comparison](isa_checks/steps.sh) executes 21,552 Unicorn trials
  per image. These finite tests compare registers, vector state,
  flags, PCs and ordered memory events. They cover all 91 conditional
  branches both ways. Thirteen instruction edits produced mismatches.
  A separate [symbolic comparison](symbolic_steps/README.md)
  checks 1,242 distinct typed contexts over 2,054 batch word visits,
  including the two flags the batch uses, zero and carry.
* [Path comparison](isa_checks/paths.sh). Execute the decoded
  effects directly from entry and the three loop heads. Check the
  256 adjacent comparisons across all 257 kind bytes before abstracting
  the resulting selector count. Check all 60 syntactic paths against
  the original row, cut and publication obligations. This shares the
  specification with the production checker and uses an independent
  instruction interpreter. A direct Z3 attempt timed out on a
  regular-loop return. The independent pass instead bit-blasts each
  complete path condition and checks 60 new RUP certificates, including
  that return. The original pass still checks its 70 symbolic queries
  and 60 certificates. The two passes share the circuit translation
  and RUP checkers. The selector identities use Z3 separately.
  The replayer reads each bounded regular file once and supplies
  private snapshots to the checker. The report hashes those same bytes.
* [Memory induction](access_analysis/README.md). Start with a byte-addressed
  adapter frame and arbitrary lengths. Follow every branch. Prove
  that every incoming loop edge supplies the live registers, saved
  bytes and initialized slots, with strictly advancing bounded cursors
  on backedges. Check feasibility under the local access assumptions.
  All 15 loop edges and 41 of 45 returns have satisfying assignments.
  The four inconsistent paths are entry-to-return cases. Keep all
  60 in the proof. Local feasibility does not imply reachability from
  a particular receipt stream. Forget dead values at the heads. Every transfer must
  use a permitted object and width. An incorrect shape returns seven
  without publishing. A valid shape publishes all 96 bytes in order.
  The checker treats payload reads and SIMD arithmetic as arbitrary
  for access safety and excludes private address and save-slot values
  from scalar outputs. The separate arithmetic checks establish values.
* [Caller and adapter](access_analysis/README.md). Check eleven guard paths for
  arbitrary vector lengths. On the million-row layout, derive each
  sliced base, length and pointer from the actual stores. At each call,
  apply the batch frame and publication contract, retaining the exact
  byte memory and allowing arbitrary returned words, count and status.
  Check 32 failure edges, all intervening caller scratch writes, both
  pointer arguments to the handler, each subsequent ledger and every
  success tuple slot. Each guard, failure and continuation path must
  have consistent assumptions. The [span checks](isa_checks/src/spans.mkt) widen address
  bounds to 65 bits. The [access reader](isa_checks/README.md) supplies
  seventeen instruction changes to exercise the memory
  and control checks.
* [Failure theorem](LinkedAssertionService.lean). Lean connects the
  first refused batch to its global index, the two stored comparison
  pairs, the preserved ledger, both argument registers, the branch
  target and LR. The [controls](LinkedAssertionControls.lean) change
  each of the 96 bits of the final three instructions and ten other
  fields. The full replay includes 102 Lean modules with 316 dependency
  reports plus 22 separate caller reports. Ten additional controls
  require inconsistent evidence to fail at the expected comparison.

The independent checks rely on the pinned input files, Core projection,
declared ABI and object layout, valid aligned memory and stable sequential
execution. The decoder, the two instruction models, Z3, the proof bootstrap
and the checkers remain trusted where used. This is a compositional
qualification of a specific binary. It leaves a full refinement to an
complete Arm architectural semantics, arbitrary loader behavior, platform
faults, concurrency, speculative or timing leakage, and the rest of the
panic runtime outside the claim. The source release remains unreviewed
S0. No compiler defaults change.

## Collected-first fees and linked caller

The [measured schedule](../../../crates/makoto-cgen/benchmarks/reconciliation/collected.md)
has batch SHA-256 `d2b003f65dc8477d59f9f1b4d179100ed50fc7d04dda65b5062df362cf4d5180`.
It passed 36/36 paired elapsed blocks. The verification command below
uses the same two archives. A timing failure still prints the evidence
and exits 2. Each archive must supply all 18 unique timing blocks.
The repeat's mapped sections, wrapper call and batch must match the
first link. File hashes are checked separately because the paths,
UUIDs and signatures may differ.

The audit follows the released source through the linked caller. The
[final theorem](LinkedService.lean) covers a million rows on the timed
chain path. Its conclusion includes both the result in memory and the
first refusal position when a batch fails.

1. The frozen compiler verifies the unreviewed S0 receipt and regenerates
   the released Core, C and lock. The [Core reader](delta_rows/README.md)
   matches the exact ordered bounds checks, reads, call operands and
   publication paths. Reuse of the residual row theorem requires
   identical reified row terms. The fast-row proof and all 60 path
   refutations replay against regenerated formulas. The new credit
   operand changed three formulas, `761-4-761`, `761-5-return` and
   `761-6-return`. Those certificates were regenerated with CaDiCaL.
2. The [Mach-O proof](LinkedMachProof.lean) reads the thin chain image
   from losslessly serialized file pages. It checks selected symbols,
   function boundaries, mappings, all 18 direct calls, and confinement
   of the supported [fixups](LinkedMachFixups.lean) to writable data.
   It binds the 281 closure, 77 adapter and 989 batch words. The
   independent caller reader must recover the same addresses and hashes.
3. [Instruction fetch](LinkedFlow.lean) certifies the specialized
   continuations at their actual word indices. Each conditional requires
   both the taken and sequential successors. The 578 vector words come
   from the same image. [Linked execution](LinkedExecution.lean) proves
   uniqueness of the four certified functions and their agreement with
   the [single execution log](ResidualPublicationCall.lean). A shape
   refusal performs no ledger writes. A valid terminal path publishes
   all 96 bytes in order. A CBZ or CBNZ with a W operand inspects only
   its low 32 bits.
4. [The prologue](LinkedStart.lean) saves the caller's registers, clears
   the ledger and loads the captured vector header. [The guard](LinkedGuard.lean)
   reads the eight lengths. [The adapter](LinkedAdapterChain.lean) derives
   the descriptor bytes, X1 through X7 and the eighth pointer on the
   stack. The two linked branches and the [return proof](LinkedHandoff.lean)
   account for the slide, saved FP and LR, stack adjustment and the
   count and status registers on both successful and failed batches.
5. [The driver](LinkedDriver.lean) tracks 64-bit offsets across fifteen
   chunks of 65,535 and one of 16,975. [Memory continuity](LinkedMemory.lean)
   proves that the next setup on the actual returned memory gives
   precisely the bytes used by that driver. Every byte a prior setup
   could have changed gets overwritten. Untouched stack padding stays
   unchanged. [The sequence proof](LinkedSeries.lean) gets the final
   memory and each returned pair from a single run, for arbitrary
   scratch register values at each adapter return.
6. [The closure](LinkedClosure.lean) decodes the call ranges and tests
   those pairs. A first refusal stops at word 278 with the exact
   accepted prefix in the ledger. Success reaches word 261, which
   begins the [twelve-word transfer](LinkedResult.lean) to the Rust
   tuple. [The epilogue](LinkedReturn.lean) restores SP, X19 through
   X22, FP and LR and returns to the original PC in LR. Malformed shapes
   and chunk widths have a [separate contract](ResidualDriverViews.lean).

The initial run checked 98 Lean modules with 303 dependency reports and
another 22 caller reports. Current runs also cover the four assertion
modules above. All 16 [negative controls](linked_controls.sh)
failed at their expected checks, including stale ledger reuse, reading
status from X0 and returning the internal ledger layout to Rust.

The end-to-end result is conditional on the Core projection, the
file-to-page conversion, the specialized instruction semantics and the
ABI. Memory must be aligned, sufficiently large, stable and separated
as specified. Loop boundaries summarize dead registers and private
scratch. The model omits a full architectural access trace, the loader,
signatures, faults, concurrency and code outside the selected functions,
including the assertion handler itself. The source release remains at
unreviewed S0.

### Run the collected checks

The [Makoto comparison](payment_links/src/text.mkt) checks entire linked text
sections. The [binding checks](payment_links/src/bindings.mkt) connect each
measured image to the same call, release and batch proof. The timing check
compares complete ordered blocks against the independent reference and
counts a delay when either wall time exceeds twice its own CPU time.
The [study reader](payment_links/src/study.mkt) checks the frozen tool and
chain image [identities](payment_links/study.json), links the caller
packets to the proof reports, and checks the path count against LRAT.
The [launcher](payment_verify.sh) requests fresh clock, symbolic CPU,
solver and Lean observations. When a repeat is supplied the speed gate
uses all 36 blocks, including any misses.
Use a `kamotsu` built from this checkout via `KAMOTSU` or `PATH`. Run
`sh formal/native/reconciliation/payment_links/test.sh` for the standalone
regression on modeled images, identities and clocks. It needs no solver
or retained archive.

Use the [same local prerequisites](#run-the-residual-checks), the frozen
Makoto tools and a new directory. Run the negative controls only on
the freshly built Lean objects. They never modify the positive proof.

```sh
e=target/services-02
d=formal/native/reconciliation
run="$e/niuepay-collected"
work=$(mktemp -d)
PYTHON="$py" bash "$d/payment_verify.sh" --collected "$e/niuepay-leading" \
  --machine "$e/niuepay-machine" --study "$e/niuepay-range-checks" \
  --previous "$e/niuepay-valid-first-rust" --candidate "$run" \
  --repeat-archive "$run-rebuild" --delta-archive "$e/7f2d9dfc-delta-arm/validation" \
  --tools "$TOOLS" --lean-bin "$LEAN_BIN" --direct "$work/proof" \
  --solver-timeout 600 --require-faster > "$work/checks.json"
sh "$d/linked_controls.sh" --image "$run/chain/measure" \
  --proof "$work/proof" --lean-bin "$LEAN_BIN"
```

For fresh certificates, use the [production commands](#reproduction)
with `--collected` for the Core, the collected chain image and new
evidence directories. For both finite execution checks, set
`UNICORN_SDK` to the Unicorn 2.1.4 directory containing `include/unicorn`
and `lib/libunicorn.a`. Both launchers also find the SDK in an active
virtual environment with `unicorn==2.1.4` installed.

```sh
sh "$d/adaptive_emulator.sh" --evidence "$e" --mutations
sh "$d/closure_emulator.sh" --evidence "$e" --mutations
```

The [closure emulator](closure_emulator.sh) runs the three linked
regions without host intervention between batches. It checks the
descriptors, ledger writes, stack depth, saved registers and return
tuple on success, or the arguments at entry to the assertion handler
on failure. It stops before the assertion handler executes.

## Kind-first loads and byte-level calls

The [load schedule](../../../crates/makoto-cgen/benchmarks/reconciliation/leading.md)
changes two instructions. The matched Rust control and all other text
bytes stay fixed. `--leading` selects the separate release, caller grammar
and linked identity. The grammar generates the new order with its own
bound tokens and call operands. All four row expressions must still
equal the corresponding residual expressions before the row proof can
be shared. Results for one release cannot identify the other.

The [call audit](linked_verify.sh) starts by replaying the projected
proof below. The [Makoto generator](projection/README.md) supplies the
instruction lists, branch graph, store traces, page tree and negative
controls. It needs a Kamotsu built from this checkout. The additional
checks cover the following parts of the call.

* [SIMD execution](SelectorISA.lean) interprets words 171 through 748.
  Lean checks the load indices, widths, initialized registers and local
  spills, then proves that the returned X8 equals the reduction over
  the 256 adjacent pairs. The input window contains 257 bytes. The
  [controls](SelectorISAControls.lean) include a one-transition sample, two valid
  instruction edits that lose the transition and six rejected operations.
* The [scalar graph](projection/src/graph.mkt) covers the other 411 words.
  [Addressed execution](ResidualPhysicalAgreement.lean) tracks the
  descriptor and data bases, cursor, stack slots, output words and
  preserved registers in one representation. At each loop head the
  active cells must resume with the right values. Dead cells are
  unavailable until initialized. The vector block consumes the kind
  base in X13, returns the proved count in X8 and kills vector
  temporaries and the first 320 bytes of private stack scratch.
* The [argument decoder](ResidualArguments.lean) reads pointers from
  X1 through X7 and the incoming stack slot. Each descriptor supplies
  a data pointer and a length. The [placement proof](ResidualLocations.lean)
  derives the slot bounds from that same layout. X0 identifies the
  96-byte ledger. A [store trace](ResidualStoresTrace.lean) takes
  the values from the registers before each STR or STP. The
  [publication proof](ResidualStores.lean) rules out output writes
  on a backedge or shape refusal and checks all twelve ordered words
  on a valid terminal path. It includes little-endian readback.
* The [call theorem](ResidualCall.lean) equates the addressed result,
  the traced result and typed Core, including failures. It preserves
  the descriptors and readable slices. The [chain theorem](ResidualChain.lean)
  carries the ledger bytes into each subsequent call. For well-shaped
  chunks it gives the same accepted count, status and totals as a
  single scan. The caller supplies the non-ledger bytes at each call.
  The chain count in this theorem is a natural number.

The earlier proof uses specialized instruction semantics, register provenance
and separate synchronized observations of the computation and stores.
It models sequential caller-visible memory. The decoder requires
readable descriptors and an opening ledger even if an early return
skips some reads. Column contents are needed only for a valid shape.
All writes require appropriate separation. The proof allows a private
stack of 544 bytes, aligned and disjoint from live inputs and output.
It does not preserve scratch bytes, model a racing reader, guarantee
fault behavior, or establish an exact memory-access trace. The Core
and Mach-O readers, graph construction, semantics and external ABI
are trusted. The measured caller, release and relinks have additional
checks outside this Lean theorem.

### Reproduction

Use the [residual prerequisites](#run-the-residual-checks) and a fresh
output directory. The first command runs the call and chain proofs.
The second adds the measured caller, release replay, locked rebuild,
both archived images, path certificates and comparison with the residual
image.
It rebuilds the call proofs when `--direct` is supplied. The output
includes dependency reports and explicit assumptions in `linked.json`.
The original kind-first run checked 65 modules with
186 reports. The separate measured caller has 22 reports. When the study
was published, fresh links of both timed callers reproduced all 16 mapped
sections, with their own UUIDs and signatures. The command
[no longer repeats those links](#archived-rust-callers).

```sh
e=target/services-02
d=formal/native/reconciliation
machine="$e/niuepay-machine"
archive="$e/7f2d9dfc-delta-arm/validation"
run="$e/niuepay-leading"
work=$(mktemp -d)
PYTHON="$py" sh "$d/linked_verify.sh" --leading --machine "$machine" --archive "$archive" \
  --image "$run/chain/measure" --lean-bin "$LEAN_BIN" --output "$work/proof"
PYTHON="$py" bash "$d/payment_verify.sh" --leading "$e/niuepay-residual" --machine "$machine" \
  --previous "$e/niuepay-valid-first-rust" --study "$e/niuepay-range-checks" \
  --candidate "$run" --delta-archive "$archive" --tools "$TOOLS" \
  --lean-bin "$LEAN_BIN" --direct "$work/full" --solver-timeout 600
```

The longer per-query deadline accommodates a busy host. The default
is 60 seconds. An unknown or timed-out result fails verification.
The 60 regenerated DIMACS formulas match the residual formulas.
To check the earlier witnesses independently against this new image,
or to regenerate the fast row certificate, run

```sh
bash "$d/batch_paths.sh" --image "$run/chain/measure" --mutations \
  --replay "$machine/residual/lrat"
bash "$d/batch_paths.sh" --machine "$machine" --leading --mutations \
  --produce "$work/core-rows" --cadical "$LEAN_BIN/cadical"
```

The first command reconstructs all input formulas and replays each
RUP derivation. The verifier does not rely on a solver timeout, a
solver verdict alone or a claim that old certificates are reusable.
For clean production use `--produce "$work/lrat" --cadical "$LEAN_BIN/cadical"`
in place of `--replay "$machine/residual/lrat"`. The linked audit
expects the checked directories beneath `$machine/leading`. The
[benchmark reader](../../../crates/makoto-cgen/benchmarks/reconciliation/leading.md#reproduce-the-study)
provides a separate combined speed gate.

## Residual credit

The [residual kernel](../../../crates/makoto-cgen/benchmarks/reconciliation/residual.md)
credits a maintenance receipt with the amount left after payment. The
linked function differs from payment-first at words 837 through 843.
The two Rust control loops are byte-identical across that change.

The [linked proof](ResidualLinked.lean) supplies all four equations
to the [induction](AdaptiveInduction.lean) for this image. It compares
the resulting walk with execution of the typed residual Core. It also
checks the first refusal, bounded chunks and retry. The proof works
for every opening ledger, including nonzero high limbs. No timing
measurements enter any of these theorems.

| Portion of the image | Distinct words | Check |
| --- | ---: | --- |
| Scalar control, arithmetic and publication | 378 | Lean reduces the four local instruction projections and checks their equations. Shared exits count once. |
| SIMD sample, words 171 through 748 | 578 | The [extractor](adaptive_checks/src/lanes.mkt) follows the actual lanes. Lean checks each masked comparison and the 255 additions over the permutation of 256 adjacent pairs. |
| Pointer loads, frame and return | 33 | [Frame](ResidualFrame.lean) checks the eight pointers, 544-byte frame, twenty register saves and restores, and both returns. It also checks the initial copy of X1 shared with scalar entry. |

The [input proof](ResidualBytes.lean) relates the typed columns to
one-byte and little-endian eight-byte reads. It proves that the addresses
stay inside each backing interval and that disjoint writes preserve the
relation. Invalid shapes need no column data. The selector can look
ahead of a refusal. Its 257 sample bytes are in range on the large path.

The [batch check](adaptive_checks/src/selector_proof.mkt) uses the [Makoto projections](delta_rows/README.md)
to deconstruct the Core of the four releases. It checks both loops, all sixteen bounds checks,
the selector argument and the remaining count at the credit call.
The projected row expressions include checked arithmetic and early
returns. Lean establishes the five headroom conditions at every reached
fast call and verifies the row laws. The source check also replays the
independent fast-row refutations. The kind-first variant adds its own
caller grammar to these checks.

### Run the residual checks

Use the tools and pins described [below](#adaptive-and-valid-first).
The machine directory contains the source and locked snapshots,
emitted C and path evidence. The full source audit also uses the
original adaptive and valid-first snapshots and their `core-rows`
directory, plus the payment-first snapshot and its `core-rows`.
The output directory must be new. The driver regenerates all Lean
modules and runs Lean and `leanchecker` on each. It never imports
archived object files.

```sh
e=target/services-02
d=formal/native/reconciliation
machine="$e/niuepay-machine"
archive="$e/7f2d9dfc-delta-arm/validation"
run="$e/niuepay-residual"
work=$(mktemp -d)
PYTHON="$py" sh "$d/residual_verify.sh" --machine "$machine" --archive "$archive" \
  --image "$run/chain/measure" --lean-bin "$LEAN_BIN" --output "$work/proof"
PYTHON="$py" bash "$d/payment_verify.sh" --residual --machine "$machine" \
  --study "$e/niuepay-range-checks" --previous "$e/niuepay-valid-first-rust" \
  --candidate "$run" --payment-first "$e/niuepay-payment-first" \
  --delta-archive "$archive" --tools "$TOOLS" --lean-bin "$LEAN_BIN"
```

The second command verifies the release, rebuilds the locked package,
regenerates C, rebuilds the C object, checks both archived timing
executables and the measured caller, reruns the symbolic machine and
verifies the stored evidence.
Add `--require-faster` for a nonzero exit on any missed timing block.

To replay only the batch induction or the four selector proofs, use the
same machine and Lean paths. The [selector fixtures](adaptive_checks/README.md)
also run locally without an archive.

```sh
PYTHON="$py" sh "$d/residual_verify.sh" --batch-only --machine "$machine" --archive "$archive" \
  --lean-bin "$LEAN_BIN" --output "$work/batch"
PYTHON="$py" sh "$d/residual_verify.sh" --selector-only --machine "$machine" \
  --lean-bin "$LEAN_BIN" --mutations --output "$work/selector"
```

To regenerate the residual evidence in new directories, run

```sh
bash "$d/batch_paths.sh" --image "$run/chain/measure" --mutations \
  --produce "$work/lrat" --cadical "$LEAN_BIN/cadical"
bash "$d/batch_paths.sh" --machine "$machine" --residual --mutations \
  --produce "$work/core-rows" --cadical "$LEAN_BIN/cadical"
```

The [emulator](adaptive_emulator.sh) is an additional concrete check.
With Kamotsu, a C compiler and the [Unicorn SDK](vector_trials/README.md#scalar-batch-execution),
run `sh formal/native/reconciliation/adaptive_emulator.sh --evidence target/services-02 --mutations`.
It maps the linked instructions, allocates guarded storage and compares
all eight result codes, the cursor, totals, writes and saved registers
against a separate integer implementation. For the three 989-word
residual-credit schedules it also checks the order and extent of ledger
writes, including shape refusals. Four chains keep the actual machine
ledger in memory between calls. A mutation that rewrites zero with zero
on a malformed batch must be detected even though the final bytes match.

### Scope

For `residual_verify.sh` alone, Lean checks the specialized projections. Extracting the release Core
and Mach-O words, selecting packed lanes, the modeled instruction
semantics and the correspondence between physical state and the live
values at cuts remain trusted. The frame and byte proofs are separate
from the scalar interpreter. They assume valid descriptors, initialized
backing bytes, a nonwrapping aligned private stack, separation of writes
and the Darwin calling convention. The symbolic path checks separately
track the live addresses, stack and registers. This leaves the link
from a single concrete instruction and memory semantics to the projected
execution open. Neither the loader nor the host runtime is verified.
The installed compiler continues to issue unreviewed S0 Core evidence.

## Adaptive and valid-first

The [combined driver](adaptive_verify.sh) checks two opt-in implementations
of the same public batch contract. It reads the saved Mach-O files as data.
Only pass trusted local tools to `--tools` and `--lean-bin`. The full
command below also compiles the hash-checked C kernels with the local Apple
Clang. The benchmark notes give the
[workloads, timing data and build instructions](../../../crates/makoto-cgen/benchmarks/reconciliation/valid_first.md).

Set `LEAN_BIN` to a trusted Lean 4.30.0 bin directory containing `lean`,
`leanchecker` and (for production only) `cadical`. The retained Makoto
tool pair has build fingerprint prefix `6f6c74ec`. Verify the two hashes
in [study.json](payment_links/study.json) against trusted local copies. The producer
needs that exact toolchain and Apple Clang 21.0.0. The archived callers
were built with rustc 1.97.1, which nothing here runs. Other toolchains
can change the instructions and invalidate the pins.

The [release reader](adaptive_release/src/main.mkt) checks the locked
copy, the source tree, the Ofuda and Core identities, the empty trust
ledger, every addressed witness and the emitted C. It compares goal IDs
and statements and checks exactly which Core fields changed relative to
Delta. The [study reader](adaptive_release/src/study.mkt) binds both
linked images and the independent CPU and timing observations to the
[release pins](adaptive_release/pins.json). The [row launcher](adaptive_rows.sh)
projects each authenticated Core snapshot and requires an exact evidence
inventory. The [replay launcher](adaptive_replay.sh) reuses the clean
build and archived image checks from the baseline. Run
`sh formal/native/reconciliation/adaptive_release/test.sh` to check a
modeled release, row, path and timing observations, changed inputs and,
with jq, the Core correspondence.

For the [adaptive controls](adaptive_checks/src/controls.mkt), set
`KAMOTSU` to a compiler built from this checkout or put it on `PATH`,
and `MAKOTO_DRIVER` to the [self-hosted driver](../toolchain.sh). The
[path proof](batch_paths/README.md) runs the Z3 5.5.0 command line,
named by `Z3` or found on `PATH`. The symbolic CPU and the circuit
translator run independently. A separate Makoto reader
checks the resulting observations, all 64 signed gate assignments and 20
outputs for every pair of four-bit inputs. The [standalone regression](adaptive_checks/test.sh)
uses recorded Z3 5.5.0 observations plus deliberate changes. Run
`sh formal/native/reconciliation/adaptive_checks/test.sh` without a solver
or archive. Use the command below to exercise the live translator.

Run `sh formal/native/reconciliation/path_formulas/test.sh` to compare
the [Makoto translator](path_formulas/README.md) with DIMACS digests
from the independent circuit implementation. It covers the supported
operators, an unsplit path and two compiled Core rows. The
[standard circuit builder](../../../std/cnf_builder.spec.mkt) preserves
the order of clause IDs used in archived LRAT proofs.

Run `sh formal/native/reconciliation/path_controls/test.sh` with a C11 compiler,
a C++17 compiler and the current Kamotsu to exercise the
[proof file reader](path_evidence.sh) without an archive or solver.
[Makoto](path_controls/src/edits.mkt) generates a small contradiction,
its expected digests and five edits to the formula or proof. The
regression replaces the archive after a private snapshot has been made,
checks rejection of links, a FIFO, a sparse oversized proof and extra
entries, and exercises both Makoto and streaming C++ RUP replay.
The same edits run against a regenerated ARM path formula under
`batch_paths.sh --mutations`. Only the archive runs below check
the retained ARM paths.

```sh
d=formal/native/reconciliation
e=target/services-02
machine="$e/niuepay-machine"
study="$e/niuepay-range-checks"
candidate="$e/niuepay-valid-first"
work=$(mktemp -d)
python3.12 -m venv "$work/solver"
py="$work/solver/bin/python"
"$py" -m pip install z3-solver==5.5.0.0
bash "$d/batch_paths.sh" --circuit-controls
PYTHON="$py" bash "$d/adaptive_verify.sh" --machine "$machine" --study "$study" \
  --candidate "$candidate" --repeat-archive "$candidate-rebuild" \
  --tools "$TOOLS" --lean-bin "$LEAN_BIN" --mutations --require-faster \
  --delta-archive "$e/7f2d9dfc-delta-arm/validation" --replay-lrat \
  >"$work/qualification.json"
```

The machine directory holds `adaptive` and `valid-first`. Each contains
a `package` with a release, its clean `locked` copy, `kernel.c` and
`lrat`. The driver inventories ordinary files in the two snapshots.
For the installed compiler's directory layout, copy the resolved
`target/release` directory into each snapshot along with the manifest,
lock and sources. Leave unrelated build products out. The retained
archives and tool binaries are local build outputs. The script rejects
a different receipt, instruction body or measured link. New timing
runs have their own manifests and may require new image identities.

Without `--tools` the reader checks identities but omits source replay
and the C object. Without `--lean-bin` it omits caller proof replay. The
`--delta-archive` option regenerates the independent induction in a
temporary directory. To keep the Lean sources, logs and objects, run
`PYTHON="$py" sh "$d/delta_verify.sh" --induction --archive "$e/7f2d9dfc-delta-arm/validation"
--output "$work/induction" --lean-bin "$LEAN_BIN"`. The two timing
archives are checked together for repeated blocks when `--repeat-archive`
is supplied. The performance gate uses elapsed time.

The [Makoto report reader](proof_series/src/derivations.mkt) uses
the [module plans](proof_series/derivations.json) for Delta, the
deferred batch, its caller, the conditional induction and the adaptive
batch. It rechecks the generated source and dependency lines, binds the
object and raw log hashes, and reports 17 modules and 88 dependency
checks through the induction. The four machine path equations remain
hypotheses. Run `sh "$d/proof_series/test.sh"` to exercise all five
report formats with fixture data and changed inputs.

For the separate scalar refutations, reproduce or replay either batch.
This example uses a fresh directory and leaves retained proofs intact.
The first command checks every new proof. The second regenerates the
formulas from the image without a solver search. To check the saved
proofs only, use `--replay "$machine/$variant/lrat"`.

```sh
for variant in adaptive valid-first; do
  image="$study/faster-chain/measure"
  if test "$variant" = valid-first; then image="$candidate/first/chain/measure"; fi
  bash "$d/batch_paths.sh" --image "$image" --produce "$work/$variant" \
    --cadical "$LEAN_BIN/cadical" >"$work/$variant-produced.json"
  bash "$d/batch_paths.sh" --image "$image" --replay "$work/$variant" \
    >"$work/$variant-replayed.json"
  cmp "$work/$variant-produced.json" "$work/$variant-replayed.json"
done

# Two more refutations for the actual released Core fast rows.
bash "$d/batch_paths.sh" --machine "$machine" --produce "$work/rows" \
  --cadical "$LEAN_BIN/cadical" --mutations >"$work/core-produced.json"
bash "$d/batch_paths.sh" --machine "$machine" --replay "$work/rows" \
  --mutations >"$work/core-replayed.json"
cmp "$work/core-produced.json" "$work/core-replayed.json"
```

The combined driver reads these two additional proofs from
`$machine/core-rows`. The [Core interpreter](adaptive_rows/README.md) uses the
five one-addition bounds of [DeltaRow.checked](DeltaRow.lean.in). It
checks both decisions of the mixed-row switch and all operand values.
Each checked addition and subtraction must be safe on every path that
reaches it. A refusal must leave all 12 live words unchanged. One
mutation per function checks that a wrong operand or decision changes
the observed result or raises an arithmetic fault. The enclosing Core
loops and their establishment of headroom still need separate proofs.

### What the audit checks

1. The verifier replays every source witness, regenerates Core and C,
   and compares the lock and release files from a clean rebuild. The
   measured objects must agree with fresh ones. The archived images must
   have their recorded digests and one direct call to the batch function.
   They are [not linked again](#archived-rust-callers).
2. [Caller checks](timed_closure/README.md) bind the 281-word timing closure
   and 77-word adapter to each callee. Lean checks the 16 ranges, calls,
   result tests, assertion destination and frames. Rewriting a canonical
   MOVZ from X to W can preserve its value. The exact image check rejects
   even those 42 edits per closure.
3. [Symbolic execution](batch_machine/README.md) tracks stack slots, addresses,
   saved registers, comparisons, columns and 96 bytes of totals. It
   starts at entry or a [loop invariant](batch_machine/src/batch_model.mkt). Each path
   must return with the correct result and preserved state or restore
   that head's live state after advancing the index. The two samples
   read kind bytes 0 through 256. [Circuit comparison](symbolic_circuit/src/main.mkt)
   unpacks the SIMD lanes and checks the multiset of 256 one-bit
   differences before abstracting their sum as an arbitrary word.
4. The ordinary solver checks 149 scalar cases. The independent
   [LRAT path](path_formulas/README.md) uses unsplit formulas for the 125 local
   paths. It translates their bit-vector expressions to DIMACS without
   invoking Z3 simplification or solving, compares every regenerated
   formula, and checks reverse unit propagation through the empty clause.
   Both methods share the ARM64 lift and expected row equations.
5. [Induction](AdaptiveInduction.lean) proves composition, selection
   independence, chunking, regrouping and retry under four local
   hypotheses. Its reference is Delta Core `22057d9b…f154bb0e`. After
   erasing spans, the adaptive programs share the reference types,
   public contracts, examples, checked row and capacity guard. Both
   change the batch and fast row bodies and a private helper's
   postcondition, and add four private functions. The comparison
   excludes proof lemmas. See the `shared_core` report.

The Python instruction translation and graph export, the Makoto circuit
construction and the mapping to the four Lean hypotheses are trusted.
The checker assumes aligned
nonwrapping objects, initialized input slices and descriptors, disjoint
writable output and private stack, stable columns, and the Darwin ABI.
The selector can read ahead of a refusal. Execution stops at the
assertion handler entry. The audit does not cover the loader, allocator,
panic implementation, other compiler outputs or timing privacy.
The installed S0 verifier still reports canonical Core evidence.


### Decoder and operand regressions

For the Sail packet commands below and in the individual proof guides,
put `kamotsu` and `makotoc` built from this checkout on PATH. Use a jq
build that preserves integer literals. The following fixtures compare
generated tables with the independent pre-port results. They exercise
the published population sizes and changed inputs without requiring
a signed Arm packet. Only the packet commands check its source bindings.

```sh
r=formal/native/reconciliation
for package in vector_tables vector_projection effect_programs effect_index \
               operand_inventory operand_catalog scalar_forms operand_trials request_sites inner_events decoder_flow decoder_exits ordered_sites decoder_join enable_matrix mask_requests expand_requests count_chain count_trials predicate_trials conversion_trials packets; do
  sh "$r/$package/test.sh"
done
leanbin=$(cd formal/lean && dirname "$(elan which lean)")
PATH="$leanbin:$PATH" sh "$r/operand_audit/test.sh" "$leanbin"
PATH="$leanbin:$PATH" WRITE_CHECK_LEAN=1 sh "$r/write_traces/test.sh"
```

The [guarded-write regression](write_traces/README.md) also describes
how to run just the table comparisons without Lean.

## Reproduce

Run from the repository root with Python 3.12 for the benchmark. The
[verification launcher](verify.sh) uses a Kamotsu built from this checkout
to build the Makoto readers. Set `KAMOTSU` or put it on `PATH`. The
independent [benchmark](../../../crates/makoto-cgen/benchmarks/reconciliation/mixes.py)
supplies the driver digests and compiler commands via `--recipe`.
Set `TOOLS` to the trusted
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
bash "$audit/verify.sh" --archive batch-run --tools "$TOOLS" \
    --lean-bin "$LEAN_BIN" --output batch-check --mutations
```

The archive and output directories must be new. For an existing archive,
only the second command is needed. Check the SHA-256 of `manifest.json`
against the original run before relying on its provenance. The checker
never executes the archived benchmark. It invokes the local C compiler
with fixed arguments on regenerated C and reads the byte-pinned Rust
inputs as data.
The [release inventory reader](baseline_checks/src/inputs.mkt) checks the
canonical manifest, driver and tool hashes, the selected benchmark compiler
flags, and the complete set of addressed witnesses. It checks each witness
digest even when a run omits proof replay.
Success produces `batch-check/report.json`, the generated Lean files
and a per-module log. A failed run may leave intermediate files.

## Archived Rust callers

The programs that measured these releases were written in Rust. Their
sources and linked images stay in the archives as data. No script in
this directory starts a Rust compiler. The checks therefore no longer
show that those sources, together with the archived C object, link to the
archived image, or that the image was compiled with the clock that its
manifest names. Only the published reports record that comparison, for the
runs that made it.

[The build steps](release_host.sh) still check everything else:

- The archive manifest or the benchmark's pins fix the digests of all four
  Rust sources, the generated C, the C object and the image.
- The recorded compiler commands must equal the trusted recipe. Only the
  C command is run. Its object must equal the archived object byte for byte.
- The archived image is read and never run. It must contain the batch
  function once, with exactly one direct call from the wrapper.

A new report gives these facts under `image` with `"caller_rebuilt": false`.
`adaptive_replay.sh relink` and the reader's `rustc` and `rebuild` commands
fail with an error.

## What the checks establish

1. [The source audit](baseline_checks/src/receipt.mkt) binds the release to
   its actual source and Core.
   [The verifier](verify.sh) replays all 844 witnesses independently,
   regenerates C and compares a clean locked rebuild including the lock,
   Ofuda, Core and evidence. The Core projection checks the executable
   statements and types of `add_wide`, `record_one` and `record_batch`,
   accounting for 19, 279 and 276 goals respectively. Ghost statements
   and loop annotations remain covered by the complete artifact digest.
2. A fresh Clang object must match byte for byte. Rebuilding the Rust
   harness must reproduce the Mach-O sections, their contents and the
   direct call from the Rust wrapper to the selected function. Linker
   metadata outside the sections can differ. The result reports both
   whole-file digests. The [Mach-O reader](../image/src/main.mkt) extracts the
   instructions directly from the archived executable.
3. [The Makoto instruction lifter](batch_walk/src/main.mkt) executes both sides of each supported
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
6. [The Rust adapter reader](batch_adapter/src/binding.mkt) checks all 77 linked instructions
   leading from the vectors to the eight slice descriptors and back.
   The [range proof](Wrapper.lean.in) rules out reversed ranges, unequal
   column lengths, invalid endpoints and oversized chunks. It proves
   the selected rows and address calculations for both strides.
   A zero-length suffix can start one past the data without a read.
7. [The measured Rust closure](timed_closure/src/decode.mkt) has 281 instructions. Its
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
8. [Makoto timing replay](replay/src/replay.mkt) regenerates the seven sums independently
   from the receipt generator, checks every trial and execution order,
   and recomputes the paired medians, wins, balanced cycles and speed
   gate. A hash and an internally consistent log cannot authenticate a
   clock reading. [Linux runs](../../../crates/makoto-cgen/benchmarks/reconciliation/linux.md)
   test the same C on other targets separately.

The timing reader builds with a current `kamotsu` on PATH or specified by
`KAMOTSU`. The original compiler pair under `--tools` still verifies the
archived release. To check the timing files alone, run
`formal/native/reconciliation/timing.sh --archive DIR`. The reader uses
binary64 for paired speedups, including averaging the two central ratios.
Only the displayed decimals are rounded. The exit check uses the unrounded
wall-clock median and number of wins against the Rust columns.

Run [the standalone regression](replay/test.sh) without a retained archive.
It first checks that the production reader rejects a synthetic self-check
prefix. It then builds a temporary copy pinned to that fixture to exercise
both clocks, rounding ties, digest mismatches and altered input fields.
To run the timing controls alone on a verified input directory, use
`formal/native/reconciliation/timing.sh --archive DIR --mutations`.
The native controls refresh both file hashes before changing trial values
or output lines. They also check a wall-only tie and a one-nanosecond win
that rounds to a printed speedup of 1.000000x.

Run with `--mutations` to check [source](baseline_checks/src/projection.mkt), [archive](archive_mutations/src/inventory.mkt),
[image](archive_mutations/src/linked.mkt), [timing](replay/src/controls.mkt) and [instruction](baseline_checks/src/machine.mkt)
controls. The latter include both structural rejections and decodable
changes. For the decodable changes, Lean checks an explicit input that
disagrees with the independent rule. These include late overflow in
both spill slots, a dropped carry, a wrong row index and a changed
assessment comparison. The adapter controls flip each of the 2,464 bits
in turn. One timing control shortens the first range and changes its
expected count to match. Every local count is still consistent, but the
global coverage test detects a missing row.

For the source controls alone, first verify the frozen release and then
run `bash formal/native/reconciliation/verify.sh --source-controls
batch-run/package`. Makoto locates each of the 234 executable statements
and changes 21 individual operands or declarations. The independent
[projector](baseline_checks/src/grammar.mkt) checks each modified Core. Four release edits include
a changed postcondition with matching Core and artifact digests. Run
`sh formal/native/reconciliation/baseline_checks/test.sh` for modeled edit
and rendering fixtures without an archive. With jq installed the
[regression](baseline_checks/test.sh) also checks all 255 grammar changes
and a modeled 844-obligation [receipt](baseline_checks/fixture.json). It
pins the edit bytes and generated examples, compares all 28 staged binary
edits with the serialized plan, and checks the 13-module baseline and
14-module control reports. The full `--mutations` run also
invokes the independent [translator](delta_rows/src/translate.mkt) and
[lifter](batch_walk/src/main.mkt) and checks the generated examples with Lean.

To inspect the source audit separately, use the verified package from
the same run. The reference [syntax](baseline_checks/syntax.json) stores
the original independent patterns for the three functions, the ABI layout,
and the expected proof counts. The checker pins this file by digest.
It erases proof annotations and spans, rejects duplicate executable sites
and checks every remaining operand and write in order. The `source` command
checks receipt records and release identities. Independent witness replay
still requires the matching verifier.

```sh
cd formal/native/reconciliation
pkg=/absolute/path/to/batch-run/package
core="$pkg/target/release/niue_fee_reconciliation"
kamotsu --package baseline_checks build
checker=baseline_checks/target/debug/baseline_checks
"$checker" syntax "$core" baseline_checks/syntax.json
"$checker" syntax-controls "$core" baseline_checks/syntax.json
"$checker" source "$pkg" baseline_checks/syntax.json \
    sha256:36471a8398efdba82735fe3975c389848454f4c59122de44cf6441c20a34d595 \
    sha256:bdc78ba91d5510bbc145efbe2d310919f59f361be107365c20a22fe8093545cb
```

Run `sh formal/native/reconciliation/batch_walk/test.sh` with `jq`,
`xxd` and `shasum` to check all six register layouts. The [fixture
guide](batch_walk/README.md) describes the synthetic instruction streams
and the separate role of the signed image and Lean checks.

For just the 17 inventory and seven image controls on the baseline
release, run `bash formal/native/reconciliation/verify.sh
--archive-controls --archive batch-run --tools "$TOOLS"`. The reader
works on a disposable copy. It rechecks the inventory after each edit
and compares the linked sections against the original image. This
mode requires the matching tools for identity checks and skips the
source proof replay and Lean build.

## From Core to instruction bytes

[Core interpretation](delta_rows/src/translate.mkt) walks all 20 executable sites in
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
The Makoto lifter proposes two symbolic trees. The Lean kernel reduces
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
introduces 13. The [Makoto reader](delta_rows/README.md#carry-and-count-first-projections)
checks the helper's typed Core and translates both wrapping additions.
[CarryCore](CarryCore.lean.in) checks that the old and new Core machines
have identical transitions. [CarryExecution](CarryExecution.lean.in)
ties the new machine to the 716-byte body, including ADDS, ADCS with XZR,
CSET and the conditional test of the resulting carry bit. The [joint
check](Bridge.lean) compares both binaries at entry, loop heads and returns.
It checks a common unique outcome for both Core programs and both binaries.
The stack, branch traces and execution times can differ.

The [Makoto generator](baseline_checks/src/proofs.mkt) stages 11 carry
modules, 12 with mutation witnesses, 18 for the joint check or 25 for
the payment comparison. The [host](batch_sources.sh) calls the benchmark
generators independently and binds their projected sources to the release
receipts. The generator checks the hashes of every staged source after
Lean and leanchecker finish. For a release replay it also compares the
rebuilt function with the bytes lifted into the execution proof.

Run the following after the original verification. Each output must be new.
The [decoder comparison](compare_decode.sh) uses LLVM's disassembler and
accepts `--objdump PATH`. Set `KAMOTSU` to a compiler built from this checkout
if it is outside `PATH`. The [Makoto reader](llvm_batch/src/main.mkt) checks
the Mach-O symbol and code range, reads both LLVM byte formats and emits
claims for [the independent Lean decoder](Decode.lean). It reads the linked
image as bytes. Only the local compiler, disassembler and proof tools run.

```sh
audit=formal/native/reconciliation
bash "$audit/carry_verify.sh" --base batch-run --archive carry-run \
  --tools "$TOOLS" --lean-bin "$LEAN_BIN" --output carry-check --mutations
bash "$audit/carry_run.sh" --controls --base batch-run --archive carry-run \
  --output carry-controls.json
bash "$audit/carry_verify.sh" --compare --base batch-run --archive carry-run \
  --tools "$TOOLS" --lean-bin "$LEAN_BIN" --output paired-check
for run in batch-run carry-run; do
  sh "$audit/compare_decode.sh" --image "$run/measure" \
    --output "$run-llvm" --lean-bin "$LEAN_BIN"
done
```

The joint check regenerates all Lean inputs, checks the two Rust adapter
guards and 16 measured intervals agree, and runs Lean and leanchecker on
fresh modules. Run each release verifier separately to check its source
certificate and its clean rebuild. The decoder comparison checks all
operands against LLVM and three deliberate changes in each image. The
[carry controls](../batch_controls/src/main.mkt) distinguish execution faults from
successful executions with wrong outcomes. In particular, a lost carry
must produce a concrete disagreement on a boundary input.

The Makoto [batch generator](../batch_controls/src/main.mkt) renders the
carry and payment controls and the Lean execution modules. The symbolic
interpreter supplies the candidate trees. Lean checks them against the
linked words. Set `KAMOTSU` to an absolute path to a current compiler or
put it on PATH. Run `formal/native/batch_controls/test.sh` from the
repository root to check rendering and malformed inputs on synthetic
images. The retained image is still required for machine qualification.

## Payment validation and column bytes

The [payment release](../../../crates/makoto-cgen/benchmarks/reconciliation/payment.md)
keeps the two-word helper and specializes common payments with no waiver.
A malformed amount takes priority over any kind or flag error. The source
postconditions require an invalid shape for code 7 and a valid receipt
with an actual overflow for codes 4 and 5.

[`carry_verify.sh --payment`](carry_verify.sh) regenerates the new source
from the original and checks all source digests and the ordered receipt. The comparison
counts changes to goal digests, classes or dependencies under the same
ID. Of 844 original obligations and 1,162 new ones, 399 are identical,
315 changed under an existing ID, 130 IDs disappeared and 448 are
new. The helper and both callers account for every added or removed ID.
Changed postconditions affect callers and examples. Every new obligation
must replay even if its ID existed in the original proof.

The [row translation](delta_rows/src/records.mkt) checks the local types, executable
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
bash "$audit/carry_verify.sh" --payment --base batch-run --carry carry-run \
  --archive pay-run --tools "$TOOLS" --lean-bin "$LEAN_BIN" --output pay-check
sh "$audit/compare_decode.sh" --image pay-run/measure \
  --output pay-llvm --lean-bin "$LEAN_BIN"
bash "$audit/carry_run.sh" --controls --base batch-run --archive pay-run \
  --pay --output pay-controls.json
sh "$audit/column_tests.sh" --imports pay-check \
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

1. The [source replay](goal_transitions/README.md) verifies the 1,635-obligation Ofuda
   with the frozen tool pair and regenerates the C, object and linked
   function. The four archive inputs are checked against the obligation
   inventories and the hashes of the evidence bytes. The [input
   controls](archive_mutations/src/bindings.mkt) also change the outer manifest when changing
   a file. [Rebuilding the Lean modules](room_verify.sh) never runs
   the measured executable or loads archived proof objects.
2. [Headroom](Headroom.lean) proves the remaining capacity decreases
   safely. [Core projection](delta_rows/src/scalar.mkt) translates all 452 executable
   sites and 16 bounds checks across the six reachable functions. It
   requires the fallback expressions to match the earlier payment
   release. [Core reduction](RoomCore.lean.in) checks both loops and
   the dispatch. Each of seven changes must fail the production
   projection check and exhibit a different result in Lean.
3. The [decoder](llvm_batch/src/selector.mkt) compares the 290 linked words with LLVM,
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

The [Makoto reader](closure_checks/src/project.mkt) stages the capacity
and grouped modules, checks the loop coverage and binds the same driver
and adapter to each projection. It uses the same [payment generator](batch_sources.sh)
and independent benchmark fixtures. The [scheduler](lean_schedule)
checks compiler reports before releasing each import. The offline
[reader](closure_checks/src/retained.mkt) reconstructs each selector from
both LLVM listings and checks the archived logs without loading any proof
object.

On 14 December 2026 Lean 4.30.0 and leanchecker accepted 39 freshly
built modules. Each proof starts only after both checks have passed for
every import. The [offline archive reader](room_archive.sh) compares
the recorded proof inventory, regenerated Lean inputs and dependencies,
rebuilds, boundary checks, Linux transcripts and paired measurements.
It requires the retained archive. Use the commands below for a new build.

The [Makoto archive checks](closure_checks/src/trials.mkt) compare the
capacity and grouped runs with observations from the benchmark's own
independent readers. Set `PYTHON` to Python 3.12 for those readers. The
controls make bounded copies of the release files in a temporary directory
and reject links, special files and changes that leave the input intact.

Use the [preparation and measurement commands](../../../crates/makoto-cgen/benchmarks/reconciliation/capacity.md#reproduce)
to create `room-run`. Keep the other three releases, `TOOLS` and
`LEAN_BIN` from the preceding sections. All output paths must be new.

The [Makoto mutation generator](archive_mutations/src/main.mkt) supplies
the changed sources, Ofuda, linked instructions and manifest bytes for the
capacity, grouped and count-first checks. Their archive readers apply each
edit to a temporary copy and check the independent reader's refusal.
The [source log reader](archive_mutations/src/logs.mkt) checks the
retained runs for 38 capacity, 43 grouped, 43 count-first and 54 Delta
mutations. For the last two it also checks the baseline, changed Core
identities, obligation owners and error order against the diagnostic
inventory pinned for each release.
Set `KAMOTSU` to a current compiler or put it on PATH. Run
`sh formal/native/reconciliation/archive_mutations/test.sh` without
an archive to check the edits on modeled inputs, including all 299 LLVM
rows and the 79 changes to the linked adapter spans. The commands with
`--controls` below also require the original releases and input pins.

```sh
audit=formal/native/reconciliation
bash "$audit/carry_run.sh" --variant room --archive room-run --tools "$TOOLS" \
  --base batch-run --payment pay-run --output replay.json
bash "$audit/room_archive.sh" --controls --archive room-run --tools "$TOOLS" \
  --base batch-run --payment pay-run --output projection-controls.json
bash "$audit/room_archive.sh" --inputs --archive room-run --tools "$TOOLS" \
  --base batch-run --carry carry-run --payment pay-run
sh "$audit/lean_schedule/test.sh"
bash "$audit/room_verify.sh" --archive room-run --tools "$TOOLS" \
  --base batch-run --carry carry-run --payment pay-run \
  --lean-bin "$LEAN_BIN" --output room-proof
sh "$audit/column_tests.sh" --imports room-proof \
  --lean-bin "$LEAN_BIN" --output memory-controls
```

The four-archive input check requires seven refusals and two accepted
changes to the linker UUID that preserve the batch instructions. After
the chained comparison in the [benchmark procedure](../../../crates/makoto-cgen/benchmarks/reconciliation/capacity.md),
run `bash "$audit/room_archive.sh" --archive room-run --chain chain`
to test the five substitutions in its sources, object, exit gate and trial data.

## Grouped maintenance

The fifth release is an opt-in change to the two maintenance paths. The
[release check](goal_transitions/README.md) regenerates all four source files from
the frozen original, validates the source and evidence inventories, then
performs a native replay and locked build with an isolated cache. The
[comparison](grouped_archive.sh) can also be run offline on the retained
data. It does not execute any archived code.

### From Core to the accepted prefix

[GroupedCore](GroupedCore.lean.in) treats an arithmetic refusal and an
execution fault differently. A checked wide addition returns an option
inside an option. An outer failure halts evaluation at the call site.
An inner failure is a normal result and the Core switch decides when
to examine it. The [translator](delta_rows/src/translate.mkt) evaluates the three
calls before the first switch, including on paths where the first
result overflows. The proof establishes that the pure helper never
faults, then shows that the row returns exactly the previous record
and code on **every** input. For maintenance, `c ≤ s` and `s - c = w`
are equivalent to `c + w = s` in the naturals. In particular, a modular
difference alone would accept `s = 0, c = 2^64 - 1, w = 1`.

The projector checks all six executable bodies against typed patterns
and visits 450 sites, including 16 bounds checks. It compares the emitted
helper, entry and loop expressions to the capacity release before reusing
the previous helpers. Twelve changed Core expressions fail the structural
check. Each altered expression also produces a distinct observable result
in Lean. [GroupedExecution](GroupedExecution.lean) reduces the two
[iteration trees](GroupedIteration.lean.in) to the previous transitions
for any input reader. Its batch theorem covers malformed lengths, empty
slices, the first error, and the full accepted prefix.

### What is tied to linked instructions

The [entry checker](entry.sh) compares the Lean decoder with LLVM
on all 280 words and on 20 changed operands. The 64 branch sites include
seven unsigned capacity tests. A valid nonempty batch reaches word 68
or 120. The two loops have 13 and 20 paths, with longest paths of 48
and 64 instructions. Their 208 distinct sites overlap at the exit.
The five instruction faults and seven changes of result include removing
the borrow branch and inverting the three independent wide-overflow tests.

To check either entry independently, use a Kamotsu built from this checkout
and the bin directory of Lean 4.30. Each output directory must be new.

```sh
sh entry.sh room --archive "$bundle/room-run" --output "$work/room" --lean-bin "$lean"
sh entry.sh grouped --image "$bundle/grouped-run/measure" --output "$work/grouped" --lean-bin "$lean"
sh llvm_batch/test.sh
```

The launcher snapshots the Mach-O, checks the function's extent, digest
and runtime patches, then invokes LLVM on the original and changed images.
Use `--objdump PATH` to select the trusted LLVM executable. Makoto checks
the listings and generates the module. The launcher rebuilds every import
from local source and invokes Lean and leanchecker. The multi-module drivers
use `--emit` for generation only and run their own proof checks. The archive
reader uses `entry-rows` to reconstruct sources from retained listings,
with the image and module hashes checked by its caller. The portable tests
use synthetic instructions with known selector operands and branch counts.

| Model | Checked observations | Remaining premises |
| --- | --- | --- |
| [Guard](AdapterGuard.lean) | Adapter words 0–33 read lengths and select rejection or setup, including the 65,535 limit | Rust vector layout and incoming register meanings |
| [Descriptor memory](DescriptorMemory.lean) | Words 34–70 construct eight slice descriptors in the adapter's 160-byte frame, including the stack argument | Initialized aligned ranges, disjoint writes, pointer and index tags |
| [Call binding](batch_adapter/src/binding.mkt) and [return](AdapterExit.lean) | The Makoto reader resolves the relocated BL at word 71. The [later Lean proof](AdapterCall.lean.in) checks the shared call and its return link. Words 72–76 recover SP, FP, LR, accepted count and status | Normal transfer to the callee and return to the right PC with the modeled ABI result |
| [Private stack](GroupedFrame.lean) | The 23 SP-related sites include eight spills or reloads. The two adjusted pointers reach the loop head. The scheduled pair saved at 140 is available at 278 for rollback | Aligned nonwrapping 128-byte frame, initialized tagged values and separation from the caller |
| [Caller record](GroupedWriteback.lean) | Only words 202–207 store through non-SP addresses. The six pairs determine all 96 output bytes | Valid totals pointer, modeled transfer and register semantics |
| [Return trace](GroupedTrace.lean) and [stores](GroupedStores.lean) | The final reached edge supplies the actual register bank for writeback. A shape error bypasses the stores. Empty valid slices reach them | Linked subset semantics and local writes to the record or private frame |
| [Ledger](GroupedLedger.lean) | All 16 measured calls succeed for one million valid rows and a zero initial record. Each record read is the preceding output. The wide sums conserve the scheduled amount | Stable, separate columns with the declared bytes and length |

The [shared byte lemmas](FrameBytes.lean) also specialize to the older
[112-byte frame](FrameMemory.lean). Equality of the two abstract machines
alone does not transfer a write bound between different stack layouts.
`sameCalls` reduces each call to its selected rows using its own frame
size and preserves the public record between calls. The adapter, stack
and record proofs check individual interfaces. Their premises have yet
to be derived from one untagged whole-program execution.

### Recheck the bundle

Use trusted tools for the matching build. The maintainer check generates
the Lean sources and builds every import in a new output directory. The
native verifier needs neither Lean nor a proof cache. See the
[benchmark notes](../../../crates/makoto-cgen/benchmarks/reconciliation/grouped.md)
for package generation, timing controls and measurements.

```sh
audit=formal/native/reconciliation
b=target/services-02/7f2d9dfc-grouped
bash "$audit/grouped_archive.sh" --archive "$b"
bash "$audit/grouped_archive.sh" --controls --archive "$b"
bash "$audit/carry_run.sh" --variant grouped --archive "$b" --tools "$TOOLS" --output grouped-replay.json
bash "$audit/room_verify.sh" --grouped --archive "$b" --tools "$TOOLS" \
  --lean-bin "$LEAN_BIN" --output grouped-proof
```

## Count-first reconciliation

The sixth release adds eight modules to the 54 used for grouped
maintenance. Lean 4.30.0 and `leanchecker` check each module. There
are 216 named dependency checks, 50 in this extension. This audit
uses the measured Apple ARM64 image. Native `makoto-linear/4` release
and verification work independently with Lean and elan off the path.

### From the adapter to the row

The [call proof](AdapterCall.lean.in) now covers the remaining word
of the common 77-word adapter. At address `0x10000fcbc`, `0x9400cfca`
branches to `0x100043be4` and sets LR to `0x10000fcc0`. The proof
derives the signed displacement, handles a common slide, reconstructs
the handoff from the descriptors and totals, and connects the return
link to the adapter exit. All 32 changes of a single bit in the call
fail the binding. [Extraction](batch_adapter/src/main.mkt) checks the raw bytes
and addresses. [Dispatch](CountExecution.lean) checks the sixth
image's own entry cuts against the grouped entry. This use of the
shared adapter does not require equal callee instructions.

For the adapter alone, run the following from the same checkout. The
standalone audit checks both [image pins](batch_adapter/call.json)
and rebuilds the 19 Lean modules. The fixture check works without
the archive and exercises both directions of the branch.

```sh
bash "$audit/room_verify.sh" --adapter --archive "$b" \
  --lean-bin "$LEAN_BIN" --output adapter-proof
sh "$audit/batch_adapter/test.sh"
```

To read the linked batch, its frame, the adapter or the timed closure
from an image, use [batch_image.sh](batch_image/README.md). It needs no
Python and accepts readers that are already built.

The grouped driver launches the image reader, LLVM observer and Lean
tools. Makoto verifies the entry address and image digest, renders the
guard and call, checks all ten dependency lines in order and rechecks
the source hashes after compilation. The count-first and later audits
also accept the wrapped dependency list emitted by Lean 4.30.

The [Core projection](delta_rows/README.md#carry-and-count-first-projections)
checks 450 sites across six bodies, including 16 bounds checks and the
order of fast-path reads. The [audit driver](count_verify.sh) runs the
independent grammar and interpreter on all 31 Makoto edits. The
[count reader](closure_checks/src/project.mkt) builds the eight-module
extension from the local source files, lifted observations and checked
imports. The fresh path compiles the 54 grouped modules in the same run.
[CountCore](CountCore.lean.in) relates the
changed row to the grouped transition, including simultaneous errors.
The [ARM64 decoder](CountMachine.lean.in) and LLVM listing agree on
299 words with 69 branches. The new conditional comparison at word 97
uses unsigned HS after subtraction. It can report equality only if
`c ≤ s` and `s - c = w`. On a borrow the fallback flags clear Z.
Eight fault controls and six result changes include a wrapped borrow
and a reversed overflow branch.

The fast head at 66 has 13 paths. The checked head at 120 has 20.
The longest paths use 48 and 69 instructions respectively and the
two loops jointly reach 226 distinct words. The no-frame-access lemma
concerns words 66–112. The frame bound for the complete call is still
128 bytes. [Execution](CountExecution.lean) checks the entry and
both iteration trees and relates the resulting machine to Core.

### What reaches the next call

[CountStores](CountStores.lean) classifies the caller stores at
284–289 and decodes the suffix through RET at 298 at its new PCs.
[CountTrace](CountTrace.lean) observes the CPU before those stores,
or at 290 on a malformed shape. Every stopped trace determines a
unique write decision and CPU. The observer requires x0 to still hold
the tagged totals pointer. This detects a one-word shift past the
idempotent `mov x0,x8`, even when repeating the move leaves the same
return value. The [five projection controls](count_trace_tests.sh)
also change the first store, bypass, count read and unsigned condition.
The [Makoto checker](count_projection/src/main.mkt) checks that each
edit elicits a single error at the final `rfl` with the expected goal.
The archive reader checks the transcript without loading Lean objects.

[CountReturns](CountReturns.lean) finds the reached last edge of
an execution. [CountLedger](CountLedger.lean) uses that CPU to
reconstruct the 96 public bytes, preserves other caller memory in
the record update and supplies the next input. Malformed lengths
return status 7 without touching totals. With one million valid rows,
an initially zero record and the stated backing and separation,
`storedMillion` constructs all 16 successful calls and proves the
exact wide sums and conservation of scheduled fees. This does not
derive pointer tags, stack separation, Rust capture layout or the
full ABI premises from one untagged execution.

### Reproduce the count-first audit

Use trusted local tool directories and new output paths. The first
two readers only process data. The native replay regenerates the
locked release. The last two commands build a fresh Lean dependency
tree and then check changed projections against that local build.

```sh
audit=formal/native/reconciliation
v=target/services-02/7f2d9dfc-validation
export KAMOTSU="$PWD/target/makoto/bin/kamotsu"
PYTHON=python3.12 bash "$audit/count_archive.sh" --archive "$v"
PYTHON=python3.12 bash "$audit/count_archive.sh" --controls --archive "$v"
bash "$audit/carry_run.sh" --variant count --archive "$v" --tools "$TOOLS" --output count-replay.json
PYTHON=python3.12 bash "$audit/count_verify.sh" --archive "$v" --tools "$TOOLS" \
  --lean-bin "$LEAN_BIN" --output checked
sh "$audit/count_trace_tests.sh" --proof checked --lean-bin "$LEAN_BIN"
```

The [retained reader](closure_checks/src/study.mkt) compares the two
recorded relink digests, reconstructs the extension of the grouped proof
and checks for eleven distinct trial files. It uses the original benchmark
readers for the independent timing, Linux and ledger results. The
[control reader](closure_checks/src/controls.mkt) separates the binary
edits and checks all 325 rejection labels. The two temporary relinked
executables were discarded at measurement time.

The [timing and validation notes](../../../crates/makoto-cgen/benchmarks/reconciliation/count.md)
include the source generator, extra ledgers, direct comparison, and
measurements in both directions. Linux guest results check behavior.
The Linux binaries still need separate machine proofs.

## Rust caller and returned tuple

[ClosureVerdict](ClosureVerdict.lean) applies the count-first proof to the
281 words of the measured Rust caller. For an initialized million-row
ledger with the stated capture, vector layout, alignment and separation,
`exactlyValid` says a modeled normal return exists **if and only if every
row is valid**. For any such return, `accepted` reads the 96 bytes at
the incoming result pointer. They encode the fold of the original row
rule from zero and satisfy all seven sums. SP and the return address
are restored. Bytes outside the private frames and the result area are
unchanged.

The statement is about the count-first image. The [extractor](closure_checks/src/images.mkt)
checks manifests, symbol addresses and runtime patches for all six callers.
The [Makoto projection](timed_closure/src/projection.mkt) compares their
bindings and emits the Lean input. All six share the first
280 words, with a per-image branch to the assertion handler at word 280.
The adapter's own call at word 71 is resolved separately for each image.
[ClosureImage](ClosureImage.lean.in) reads the little-endian bytes,
checks the six call plans and proves the branch destinations under a
common address slide.

| Caller words | What Lean checks |
| --- | --- |
| 0–13 | [Frame setup](ClosureFrame.lean), saved registers, zeroed accumulator and captured column pointer |
| 14–260 | [Sixteen call blocks](ClosureCalls.lean), arguments, return addresses, expected counts and 32 conditional branches |
| 261–277 | [Tuple layout and return](ClosureFrame.lean), including the permutation of twelve 64-bit words |
| 278–280 | Assertion arguments and the branch to the linked failure routine |

[ClosureMemory](ClosureMemory.lean) splits 464 bytes of stack into
176, 160 and 128 bytes. [ClosureSequence](ClosureSequence.lean)
threads the accumulator through the decoded calls. For each call,
[ClosureReturn](ClosureReturn.lean) follows the reached batch state
through its stores and restore instructions. [ClosureBridge](ClosureBridge.lean)
links that state to the adapter continuation and the caller's observed
count and status. [ClosurePreserve](ClosurePreserve.lean) checks that
no adapter instruction targets x19–x28 and that the batch return
has the saved register tags. [ClosureResult](ClosureResult.lean)
constructs a successful trace for valid rows. The
[converse](ClosureAcceptance.lean) proves that the reached status fits
in a byte, so the caller's low-byte test cannot hide a refusal.

The [Makoto reader](timed_closure/src/controls.mkt) tests every single-bit
edit of the 281 words independently of Lean. It rejects 8,950 of 8,992.
The other 42
switch unshifted MOVZ literals between W and X registers and preserve
the decoded plan. Lean checks 27 individual edits, the simultaneous
42-width change and a one-row gap whose count still matches its bounds.
It also checks a wrong first count, a nonzero final status and short
and long result lists. `failedPrefix` proves that any matching prefix
followed by one wrong count or status suffices to select word 278 and
identifies the linked call at 280. No later results are required. The
controls distinguish a short successful prefix from a failing one.

The trace projects away temporary assertion slots and callee scratch
memory. It models the first two expected counts symbolically across
the call in x21. The ABI, saved-tag interpretation, stable inputs,
instruction subset and memory projection remain trusted. An incorrect
observed pair selects the shared failure block. The proof excludes
a normal return for invalid rows and leaves execution of the panic
handler open.

### Reproduce the caller audit

With a current `kamotsu` on PATH or set in `KAMOTSU`, run
`sh formal/native/reconciliation/timed_closure/test.sh` to check the
reader and both Lean projections on modeled words. This exercises the
16 calls, all 8,992 single-bit changes, a one-row gap and the six-image
comparison. The [stack reader](timed_closure/src/frames.mkt) checks the
six fixed frame sizes and rejects unknown split bodies and scalar fallbacks.
The split and delta layouts require the full body digest. Checking their
frame sizes leaves the delta loop execution proof open.
The standalone test assumes extracted bytes and supplied
addresses. The archive audit below binds them to the measured images.

Use a trusted checkout for the readers. The first command checks the
retained data and regenerates the proof sources. The second builds
all 73 modules from fresh sources with Lean 4.30.0 and runs
`leanchecker` on each. Supply matching compiler tools as in the
[count-first audit](#reproduce-the-count-first-audit) and a new
output directory. The 267 named dependency reports include 51 for
the 11 caller modules. A saved report alone cannot establish a proof.
The [native reader](closure_checks/src/modules.mkt) uses the
[declaration order and retained pins](closure_checks/plan.json) from this
checkout. Set `KAMOTSU` or put a current build on PATH. The independent
count-first and benchmark observers use Python 3.12. Run
`sh formal/native/reconciliation/closure_checks/test.sh` with jq for the
modeled import, staging and log checks without the retained study.

```sh
audit=formal/native/reconciliation
v=target/services-02/7f2d9dfc-closure
PYTHON=python3.12 bash "$audit/closure_verify.sh" --retained --archive "$v"
PYTHON=python3.12 bash "$audit/closure_verify.sh" --archive "$v/validation" --tools "$TOOLS" \
  --lean-bin "$LEAN_BIN" --output checked
PYTHON=python3.12 bash "$audit/closure_verify.sh" --retained --archive "$v" --rebuilt checked
```

The last command compares every Lean source, compiled object and log
byte for byte. The two older LLVM listings carry temporary directory
names in their headers. The comparison requires identical instructions
and checks each changed digest through the chain of reports.

## Deferred maintenance

The [deferred maintenance study](../../../crates/makoto-cgen/benchmarks/reconciliation/delta.md)
uses Core `22057d9b…` and the frozen `7f2d9dfc` compiler. The S0 receipt
has 1,796 proved obligations. [Native replay](goal_transitions/README.md) regenerates
the prepared package, compares each proposition with count-first by ID,
checks the release with the matching verifier and rebuilds with a fresh
cache. All 1,799 locked files and the generated C and object agree.
The recorded relink had the same 16 sections and batch bytes with a
different whole-image hash.

The independent exercise checks a typed model of this particular release.
[The typed reader](delta_rows/src/typed.mkt) checks the executable shape and types of all
seven routines, covering 484 sites. The following projections overlap.
Their site counts cannot be added.

* [DeltaLedger](DeltaLedger.lean) relates the two wide increments and
  live payment fields to the original totals. It proves capacity,
  conservation, and the status of the first refused row. The opening
  balances need no conservation identity.
* [DeltaPublish](DeltaPublish.lean.in) interprets the actual guard, local
  initialization, carry merge, counter arithmetic and both exits.
  [DeltaExecution](DeltaExecution.lean) derives the running invariant
  from the start of the batch. [DeltaRow](delta_rows/README.md) projects
  `add_room` and `record_room`. [DeltaBatch](DeltaBatch.lean) proves the
  projected row call is in its domain at every reached index, including
  the first refusal, and derives all seven sums for the fast path.
* [DeltaColumns](delta_rows/README.md) follows the length checks, the two
  sets of eight checked indices, their loads and the actual argument
  order. [DeltaInput](DeltaInput.lean) separates shape rejection, fast
  execution, slow dispatch and a projection fault.
  [DeltaChecked](delta_rows/README.md) translates the checked wide helper
  and row, preserving eager evaluation and distinguishing normal
  overflow refusal from a failed arithmetic check.
* [DeltaTotal.batch](DeltaTotal.lean) proves the composed model returns
  the reference outcome and satisfies `BatchPost`. When the shape is
  valid, the row list must have the declared length. Invalid shapes
  need no row data. [DeltaStream](DeltaStream.lean) proves that a caller
  stopping on the first refusal sees the same seven totals, accepted
  count and status under every partition into batches of at most 65,535
  rows. The caller uses a mathematical natural number for its combined
  count. Replaying the unaccepted suffix with the returned totals
  refuses at offset zero and leaves the totals unchanged.

Fourteen modules passed Lean 4.30.0 and `leanchecker`, with 69 explicit
dependency reports. The 60 Core checks include changes at each bound.
The row checks use 16 altered expressions with kernel-checked examples.
The column checks include 32 rejected index or load changes and 25
kernel-checked differences. These test groups overlap.

The translation, loop reconstruction and interpretation of calls
remain trusted. The [linked study](#deferred-arm64-execution) below
adds a separate check of the column bytes, instruction execution and
record writeback for the same release.

### Recheck the deferred maintenance study

Run the reader from trusted source. Set `v` to the extracted study,
`TOOLS` to the matching trusted compiler directory and `LEAN_BIN` to
the directory containing Lean and leanchecker. Use fresh output paths.
The [offline reader](delta_rows/src/archive.mkt) checks the 54 source
rejections, 14-module proof report and 9,600 observations in 16 distinct
timing files. It compares both timed holdouts with the independent
benchmark's seed oracle. The reader uses the local `kamotsu` (or
`KAMOTSU`) and Python 3.12 benchmark observers. It does not run retained
tools or load retained Lean objects. Fresh certificate replay and fresh
Lean checking are separate.

```sh
audit=formal/native/reconciliation
PYTHON=python3.12 bash "$audit/delta_archive.sh" --archive "$v" --independent
bash "$audit/carry_run.sh" --variant delta --archive "$v" --tools "$TOOLS" --output replay.json
PYTHON=python3.12 sh "$audit/delta_verify.sh" --archive "$v" --lean-bin "$LEAN_BIN" --output proof
```

## Deferred ARM64 execution

The [linked qualification](deferred_verify.sh) uses the measured
`7f2d9dfc-delta` release as input. It adds 17 Lean modules and 77
dependency reports to the 14 modules above. The combined run has
31 modules and 146 reports. Lean 4.30.0 and `leanchecker` check every
module. The trusted inputs include the Mach-O and Core readers, the
instruction semantics, the tagged memory model and the ABI mapping.

1. [DeferredCode](DeferredCode.lean.in) reconstructs 354 little-endian
   words from the 1,416 exported bytes of `record_batch`. Each decoded
   instruction re-encodes to its input word. The operands and 67 branch
   destinations agree with the [LLVM reading](llvm_batch/src/main.mkt).
   The body SHA-256 is
   `61b09af387cde41e7e63abfae5aa5bdc12e86409abc4313c2f09a13fead815c2`.
2. [DeferredCPU](DeferredCPU.lean) and [DeferredFrame](DeferredFrame.lean)
   interpret the operations. A path has 128 steps to return or reach a
   loop head at word 76 or 130. The cuts check the live state, data
   pointers, saved registers and untouched output. The fast cut retains
   the opening limbs and running negative count required for refusal.
   Dead fields become unknown. The proof reconstructs just the checked
   state at the next cut. [Entry](DeferredEntry.lean) includes the
   length guard, all capacity tests and both zero-length returns.
   [Fast](DeferredFast.lean), [slow](DeferredSlow.lean) and
   [publication](DeferredPublish.lean) check execution through the
   next cut or the complete epilogue, including the two different
   counter and carry sequences.
3. [DeferredLoop](DeferredLoop.lean) proves the iteration bound and
   connects reached rows to the typed computation.
   [DeferredLinked](DeferredLinked.lean) specializes those results to
   the decoded words, including partition independence and retry.
   [DeferredBytes](DeferredBytes.lean) interprets the eight descriptors,
   opening totals and selected rows as little-endian bytes. The caller
   supplies aligned, initialized, nonwrapping ranges with the stated
   separation. Snapshots between rows may vary only inside the totals
   record and private frame. Valid empty batches still need the pointers
   and opening record. The malformed-header theorem assumes the lengths
   are readable.
4. [DeferredStores](DeferredStores.lean) checks 11 paired stores and
   four single stores to the record. [DeferredStoreRun](DeferredStoreRun.lean)
   replays their effects in instruction order on a returning segment.
   [DeferredOutput.batch](DeferredOutput.lean) follows the actual
   cuts to that segment and proves the caller reads all 96 bytes as the
   reference totals, including on refusal. The record projection leaves
   other bytes unchanged. Stack traffic remains in the tagged CPU.
5. The [caller projection](DeferredPlan.lean.in) uses the range constants
   and length guards extracted from this image's 281-word Rust closure
   and 77-word adapter. Lean checks that the 16 ranges cover one million
   rows exactly and pass the adapter. A one-row gap fails even when each
   expected length is locally correct. The caller checks the returned
   count and low status byte. From zero totals, the projected calls
   return normally exactly when every row is valid. Every normal result
   satisfies all seven sum equations.

The projected theorem takes the extracted guards, calls and assertions
as inputs. The [deferred caller proof](#deferred-caller-and-first-refusal)
below derives the byte view, frame preservation and tuple from the same
image. The earlier count-first theorem uses a smaller 464-byte layout.

### Recheck the linked study

[The native LLVM reader](llvm_batch/src/main.mkt) selects family 5 for
the deferred batch. It checks addresses and bytes before rendering the
operands from LLVM text alone. The archive host pins the batch body and
that operand list. [The projection](deferred_checks/src/code.mkt) reads
the linked words separately and emits the two generated Lean modules
and the inventory. [Its controls](deferred_checks/src/controls.mkt)
supply changed inputs to the same readers used by the archive command.

Run `sh formal/native/reconciliation/llvm_batch/test.sh` and
`sh formal/native/reconciliation/deferred_checks/test.sh` with this
checkout's Kamotsu for standalone tests. These exercise the five operand
grammars and the generated source and controls with modeled inputs.
Use the archive commands below to bind the two independent readings
to the measured executable.

Set `v` to the outer `7f2d9dfc-delta-arm` directory. Execute the readers
from a trusted checkout. The first two commands treat all retained files
as data. The third regenerates the typed projections, disassembles the
measured image with local LLVM and builds all proofs in a new directory.
The fourth repeats native certificate verification and the locked build
with the matching trusted compiler. The original study commands above
use `$v/validation`.

```sh
audit=formal/native/reconciliation
PYTHON=python3.12 bash "$audit/deferred_archive.sh" --archive "$v" --independent
PYTHON=python3.12 bash "$audit/deferred_archive.sh" --archive "$v" --controls
PYTHON=python3.12 sh "$audit/deferred_verify.sh" --archive "$v/validation" \
  --lean-bin "$LEAN_BIN" --output fresh-proof
bash "$audit/carry_run.sh" --variant delta --archive "$v/validation" \
  --tools "$TOOLS" --output fresh-replay.json
```

The [offline reader](deferred_archive.sh) checks the pinned inventory,
regenerates the typed and machine reports and compares every retained
report byte. Its [Makoto checks](deferred_checks/src/offline.mkt) also
check every inherited caller module and compare the benchmark gates
with the independent integer-clock reader. The benchmark and earlier
Delta replay use the Python interpreter selected by `PYTHON`.

The [execution controls](DeferredControls.lean) check five baseline
outcomes and ten instruction edits. Seven edits change an outcome and
three cause a model fault. The decoder also checks 32 changed operands,
23 rejected encodings and seven boundary cases. The offline reader
tests change each of 354 words and 13 further inputs, including a
relabeled timing block. These groups overlap.

## Deferred caller and first refusal

The December 15 qualification uses the exact 1,124-byte Rust timing
closure, 308-byte Rust adapter and 1,416-byte Makoto batch in the
opt-in deferred image. The [generator](deferred_verify.sh) binds all
three to the measured Mach-O, checks the linked destinations and
regenerates the Lean inputs. A fresh run checks 61 modules and 247
dependency reports, including the previous 31 modules and 146 reports.
This is a separate caller proof for this one image.

### What the caller establishes

[Image.outcome and Image.iffValid](DeferredImage.lean.in) start from
registers and memory with a capture, vector headers and backing for
one million rows. They quantify over a common relocation and arbitrary
values for unknown store data. The result has two cases.

* **Return.** Every row is valid. The closure starts with zero totals,
  passes 16 ranges, writes the 96-byte Rust tuple in the observed field
  order at the incoming x8 pointer and returns through the saved address.
  Reading the tuple gives all seven sums. Outside the 480-byte stack
  and output region, bytes equal their entry values.
* **Assertion.** The first failed comparison routes to the linked
  assertion entry. [Image.firstInvalid](DeferredImage.lean.in) binds
  that transfer to [a serial scan](DeferredPrefix.lean) of the original
  rows. All preceding rows are valid. The next row is invalid and
  replaying it on the saved totals reproduces the nonzero code without
  changing them. The 96-byte record represents the seven prefix sums.
  Memory outside the stack is unchanged at transfer. The handler
  itself is outside the model.

[Trace.Evidence](DeferredTrace.lean) relates the two counts. The
physical count at caller SP + 96 is local to the failing chunk. Add
the lengths of the preceding chunks to get the zero-based index in the
original million rows. At +104 the recorded status is the low byte of
the actual code, proved to lie in 1 through 6. The expected pair at
+112 and +120 is the full chunk length and zero. Both pairs are read
back from the same memory as the saved ledger. Unwritten padding is
irrelevant.

### How calls compose

1. [View480](DeferredView.lean) derives the callee byte view from
   descriptor creation and the stack argument. It checks the 176-byte
   closure, 160-byte adapter and 144-byte private batch frame. The old
   464-byte bound misses the bottom 16 bytes. The column and header
   separation premises cover all 480 bytes.
2. [Handoff](DeferredHandoff.lean) uses the emitted record stores and
   the [terminal CPU state](DeferredReturn.lean) of the same path.
   It recovers the link register and live caller registers by the saved
   tag indices at RET. The adapter's [destination check](DeferredPreserve.lean)
   excludes writes to x19 through x28. Its saved FP and LR come from
   the post-call memory. The private batch frame and dead registers
   remain abstract.
3. [Send](DeferredSend.lean) checks each BL target, return address, SP,
   FP, x19 and x20. The first two comparisons use the restored x21,
   the other 14 use the literal materialized after the call.
   [Slots](DeferredSlots.lean) implements the four assertion stores.
   [Sequence](DeferredSequence.lean) carries the updated memory across
   calls and stops at the first mismatch. [Verdict](DeferredVerdict.lean)
   checks the common suffix and the assertion branch.
4. [Failure](DeferredFailure.lean) matches that exact stopped memory to
   the unchunked refusal. It uses the headroom available from zero
   totals for one million rows. This conclusion about invalid input
   does not generalize to arbitrary opening balances.

The procedural reader rejects 8,950 of 8,992 single-bit changes in the
closure. The remaining 42 change the width of an unshifted MOVZ while
preserving the literal. Lean checks 27 selected edits, all 42 width
changes together and a one-row gap that still has locally consistent
counts. These checks concern the modeled interpretation of the bytes.
The archive reader separately requires the measured binary's identity.

### Recheck the deferred caller

[The native caller checker](caller_checks/src/main.mkt) projects the
three common modules and the 281-word image from the independent
closure and adapter readers. It generates all six prefix inventories
from the harness file names. [The clock reader](caller_consistency/src/main.mkt)
checks the strict gates independently of the benchmark statistics.
Its `--trials` mode preserves seed and mix order even for interleaved
rows. It compares 120-pair blocks using the four integer clocks alone.
The campaign reader retains the set of earlier blocks across files.
The [timing reader](deferred_timing.sh) also reconstructs the original
benchmark gate by rounding each observed quotient before averaging
the two central values. The [study checks](caller_consistency/src/studies.mkt)
compare that median, the count of delayed pairs and the elapsed gate
with the benchmark's replay. They match repeated holdouts by seed and
include empty directories when checking a declared campaign prefix.

Run `sh formal/native/reconciliation/caller_checks/test.sh` and
`sh formal/native/reconciliation/caller_consistency/test.sh` with this
checkout's Kamotsu to reproduce the projection and timing controls.
The standalone tests use modeled inputs. They do not establish the
identity of a measured closure. The archive controls below exercise
17 proof and time-series changes and nine campaign inventory checks.
To test only one timing prefix, use
`PYTHON=python3.12 bash "$audit/deferred_timing.sh" --previous "$v/arm" --campaign "$v/chains" --scope chains --controls`
for the full third study or supply the corresponding earlier prefix.

Set `v` to the extracted `7f2d9dfc-delta-caller` directory. Use a
trusted checkout and a new output path. The offline reader regenerates
proof inputs and timing summaries without executing retained artifacts.
Add `--independent` to regenerate all 21 million holdout rows. The
fresh build uses local Lean 4.30.0, `leanchecker` and LLVM. It never
imports archived Lean objects. The original native source replay is
separate and requires matching frozen tools.

```sh
audit=formal/native/reconciliation
PYTHON=python3.12 bash "$audit/deferred_archive.sh" --caller --archive "$v"
PYTHON=python3.12 bash "$audit/deferred_archive.sh" --caller --archive "$v" --controls
PYTHON=python3.12 sh "$audit/deferred_verify.sh" --caller --archive "$v/arm" \
  --lean-bin "$LEAN_BIN" --output fresh-caller
PYTHON=python3.12 bash "$audit/deferred_archive.sh" --caller --archive "$v" --rebuilt fresh-caller
bash "$audit/carry_run.sh" --variant delta --archive "$v/arm/validation" \
  --tools "$TOOLS" --output fresh-replay.json
```

The earlier two-campaign archive is preserved under `arm/`. The new
[fixed workload subset](../../../crates/makoto-cgen/benchmarks/reconciliation/delta.md#third-measurement)
ends after both chain controls. It contains no additional seed trials.

## Deferred stack bytes

The [stack qualification](stack_verify.sh) extends the [caller proof](#deferred-caller-and-first-refusal)
on the same measured image. Its [entry point](SpillImage.lean) has the
same success and first-refusal conclusions. It now runs the private
144-byte batch frame, 160-byte adapter, 176-byte closure and the
ledger in a shared memory. The ledger occupies the first 96 bytes of
the closure frame. The previous proof projected the innermost frame
to tags. These additional results check the projection against bytes.

### What is checked

* [Memory](SpillMemory.lean) gives each live stack value a word
  interpretation. Saved-register tags use the incoming bank. Descriptor
  and data tags use the addresses from the call and its slice.
  [Capture](SpillInstruction.lean) reconstructs adjusted pointers from
  the descriptor bytes. The stack address calculation cannot wrap under
  the private-frame premise. The word at offset 144 is the incoming
  eighth descriptor pointer, in the adapter frame.
* [Step](SpillStep.lean) checks the ordered list of 35 SP-related
  instructions in the 354-word body. There are two adjustments, ten
  paired stores, seventeen single loads and six paired loads. Each
  reached stack load reads all eight bytes per word and compares them
  to the projected value. Stores update the memory used by the record
  instructions. Unknown dead words can contain arbitrary supplied bits.
  [Loop cuts](SpillHead.lean) require the next iteration's live stack
  slots to agree with this memory. Dead slots need no equality.
* The [segment proof](SpillRun.lean.in) uses the original branch
  dispatcher. The [suffix invariant](SpillSuffix.lean) excludes jumps
  into the middle of the six paired restores at words 346–351. Each
  load establishes the relation for its own two registers. At RET,
  word 353, each x19 through x30 equals its corresponding stack value.
  That relation is independent of the final register check. The
  original successful finish condition identifies the saved tags with
  their entry registers. Together they identify the 12 words at
  offsets 48 through 136 with the incoming bank.
* [Batch](SpillBatch.lean) fetches each reached row from memory after
  the preceding segment. Separation proves it agrees with the original
  byte reader, including on the checked path and at the first refusal.
  [Handoff](SpillHandoff.lean) compares the terminal live registers
  with the final saved bytes. The [adapter](SpillAdapter.lean) then
  reloads its own FP and LR from the resulting memory.
* [Live](SpillLive.lean) supplies the incoming x22 through x28 and the
  carried x21. The first two blocks load 65,535 into w21. The other
  fourteen leave it untouched and compare with w8. The final, shorter
  block therefore still saves 65,535 in x21. The decoded schedule
  checks this for every prior value of x21. The generated caller checks
  x21 through x28 on each adapter return in addition to its earlier
  checks, then passes the updated memory to the next call.

The [controls](SpillControls.lean) prove that changing any byte in a
previously agreeing word, with its expected value fixed, fails the
interpreter's next check of that word. Either half of a paired load
is covered. Changing the FP/LR store's offset by eight crosses the
frame boundary. Substituting x19 for LR changes the saved tag. The
independent SP decoder also distinguishes all 1,120 single-bit edits
to those 35 words from their LLVM operands. A changed operand may
still encode a legal instruction.

The extra comparisons belong to the audit. The executable has no new
corruption detector or timing overhead. The proof uses the tagged CPU
for control flow and arithmetic, a projected register file and the
Darwin ABI assumptions below. It does not establish general AArch64
semantics, byte equality for dead state, or protection against concurrent
changes to input memory. It starts with initialized capture and vector
backing and stops at the return or assertion entry.

### Recheck the stack qualification

[The native stack checker](stack_checks/src/main.mkt) generates the six
derived Lean modules. It compares SP operands at all 354 instruction
positions with the separately parsed LLVM listing. Run
`sh formal/native/reconciliation/stack_checks/test.sh` with this checkout's
Kamotsu to reproduce the source digests, operand checks, proof edits and
paired-clock transfers. This standalone fixture uses the 35 stack words
from [the site list](SpillStep.lean) with NOPs at other positions and
modeled timing inputs. The archive commands below also bind the measured
body and the LLVM operands to their published digests.

The [archive reader](stack_checks/src/archive.mkt) compares the parsed
`SHA256SUMS` with its own file inventory before checking the evidence
fingerprint. The [clock reader](caller_consistency/src/main.mkt) checks
the raw CSV schedules, derives the holdout seeds and evaluates the
integer gates across 39 streams. The independent benchmark supplies the
position-adjusted intervals and checks the full campaign's images and
transcripts through [the timing host](../../../crates/makoto-cgen/benchmarks/reconciliation/delta_runs.py).
Run `sh formal/native/reconciliation/caller_consistency/test.sh` for the
three-study reference and four-study overlap and inventory checks.

Set `v` to the extracted `7f2d9dfc-delta-stack` directory. Use a trusted
checkout. The offline reader checks all four [timing studies](../../../crates/makoto-cgen/benchmarks/reconciliation/delta.md#fourth-measurement)
and the archived proofs as data. The fresh build uses Lean 4.30.0,
`leanchecker` and LLVM. It regenerates the typed, ARM64, caller and
stack modules without loading archived objects. Supply a new output
path. The comparison covers all 239 proof files including the earlier
187, with 78 modules and 290 dependency reports in total.

```sh
audit=formal/native/reconciliation
PYTHON=python3.12 bash "$audit/stack_archive.sh" --archive "$v" --independent
PYTHON=python3.12 bash "$audit/stack_archive.sh" --archive "$v" --controls
PYTHON=python3.12 bash "$audit/stack_verify.sh" --archive "$v/caller" \
  --lean-bin "$LEAN_BIN" --output fresh-stack --jobs 4
PYTHON=python3.12 bash "$audit/stack_archive.sh" --archive "$v" --rebuilt fresh-stack
bash "$audit/carry_run.sh" --variant delta --archive "$v/caller/arm/validation" \
  --tools "$TOOLS" --output fresh-replay.json
```

The archive controls use disposable copies for 24 operand and proof
checks and 14 timing checks. To run only the timing controls use
`PYTHON=python3.12 bash "$audit/stack_timing.sh" --previous "$v/caller" --campaign "$v/full" --controls`.
Only the last command in the block requires the frozen Makoto tool pair.
It checks the native source release and locked rebuild separately. Omit
`--independent` to use the existing 21 million rows' expected sums.

## Receipt array to closure

The [driver qualification](projection_verify.sh) moves the entry point of
the deferred [stack proof](#deferred-stack-bytes) back to a receipt
array. It uses the same measured Apple ARM64 executable and the same
million-row workload. The executable [driver model](CaptureDriver.lean)
accepts memory, a receipt pointer, stack pointer, final allocation
addresses, register file, image slide and arbitrary dead spill values.
It has no argument for a row list, column bytes, header, captured
pointer, expected answer or success flag.

### From a seed to seven sums

[Retail](CaptureRetail.lean) models the pinned Rust xorshift generator
and the extra draw for a waiver. For any 64-bit seed and any list length,
each generated receipt is valid and has account 7 and revision 1. The
first 50 entries for the measured seed agree with an independent trace.
Entry 48 collects 66 of 100. Entry 49 checks the next draw after the
waiver. Indices start at zero.

[Encoding](CaptureEncoding.lean) supplies actual memory for the
[driver](CaptureDriver.lean). It writes the first 154 bytes of each
160-byte receipt. It preserves the six padding bytes, permits arbitrary
unused payloads and proves the required loads succeed. The
[example layout](CaptureLayout.lean) shows that the spacing, capacity
and alignment hypotheses can hold simultaneously.

The [combined theorem](CaptureInitialized.lean) starts from a seed,
a suitable address layout, arbitrary prior memory and unused payloads.
For one million receipts, it derives a normal return with the seven
natural-number sums in the decoded tuple. It also proves that the
return target and SP are correct and that the input allocation,
including padding, survives. The measured seed has a concrete layout
witness independent of allocator behavior.

[Defects](CaptureDefects.lean) models the thirteen edits in the Rust
self-check with release-mode integer arithmetic. On arbitrary valid
payments, edit 9 can leave account 8 unchanged and edit 10 can leave
revision 2 unchanged. Both edits always change the generated payments.
[Single replacement](CaptureFault.lean) proves that for any seed, any
of the thirteen edits and any position in the million receipts, the
selected call reaches the assertion with that exact global index and
the predicted code. The ledger sums cover precisely the original prefix.
A retry makes no progress. This theorem covers one edit per run.

### What follows from a receipt array

* [Receipt](CaptureReceipt.lean) reads fields at the measured offsets
  within each 160-byte receipt. The projection covers both kinds, six
  64-bit values and the flag byte. The account, billing month and
  policy revision comparisons short-circuit. An absent assessment
  yields zero qualifying payments and zero assessed fee regardless of
  the two loaded payload words. Their physical bytes must be readable.
  No claim about reading uninitialized values from Rust source follows.
* [Validity](CaptureValidity.lean) states the rule on the original
  receipt and proves agreement with the projected row. A conservation
  error has priority and reports status 1. Invalid maintenance or
  payment coordinates report 2 or 3 respectively. Retrying an invalid
  receipt preserves the opening totals for any starting balance.
  The full workload starts from zero, with sufficient headroom for
  one million rows.
* [Loop](CaptureLoop.lean) checks the 160-byte countdown and every
  receipt fetch. [Vector](CaptureVector.lean) updates all eight
  columns, copying only the initialized byte prefix when capacity
  is exhausted. [Capacity](CaptureCapacity.lean) proves that each
  final capacity is exactly 1,048,576. The two byte buffers and six
  word buffers reserve 52,428,800 bytes, of which 50,000,000 hold
  the input. [Heap](CaptureHeap.lean) derives the byte backing from
  these writes at arbitrary aligned, disjoint final addresses.
* [Header](CaptureHeader.lean) performs the six 32-byte copies in the
  measured order. The 192-byte result contains capacity, data pointer
  and length for each vector. [Frame](CaptureFrame.lean) derives the
  addresses at SP + 176 for the header, +472 for the selected capture
  and +1008 for the result. [Trait](CaptureTrait.lean) reads the pair
  at +496 and the method at vtable offset 40. [Input](CaptureInput.lean)
  constructs every input premise used by the previous closure theorem.

The [machine reader](measured_code/src/capture.mkt) matches the 175 words through
the column builder's normal RET, 48 growth words, 28 setup words and
eight dispatch words. It checks the receipt allocation and field store
geometry, all three vtables, their nine method rebases and the six trial
orders. The [Lean projection](CaptureCode.lean.in) reads the store
widths, vector slots, header copy offsets, count, growth constants
and selected method from the measured data. It checks the method
against the exact closure in the previous proof. The instruction checks
reject all 8,288 single-bit edits to these 259 words independently of
the file digests. [Additional controls](CaptureControls.lean)
cover unavailable input or method bytes and inconsistent countdowns.

Under these premises the executed closure returns normally exactly when
every original receipt is valid. On success it produces all seven sums.
On refusal the accepted prefix and the first invalid original receipt
determine the status, local and global counts, unchanged retry totals
and assertion arguments. [Preservation](CaptureSafety.lean) checks both
exits. Bytes outside the modeled stack and eight allocations are
unchanged. In particular a separate 160 MB input array survives the run.
These are statements about the modeled memory effects.

### Assumptions and limits

The receipt-array theorem assumes readable fields and option tags.
The seeded theorem derives them from a model of the generator and
writer. In the capture qualification, translating Rust draws,
constructors, edits and field values is a manual step. Its machine
reader checks store addresses and widths. The [generator extension](#linked-receipt-generator)
checks the linked arithmetic for the original workload. The capture
proof assumes the pinned layout, natural
alignment, nonwrapping ranges, exclusive writable storage, successful
allocation and a relocation that preserves live bytes. Allocation
addresses may change. The model tracks relative bytes until their final
placement. It projects out allocator internals, old buffers, the
temporary builder frame and writes of intervening routines. The prefix
oracle, clock and other trial arms must preserve the live state used by
the first arm. The read-only image uses the measured rebases and an
assumed load slide. Instruction lifting and the relation to hardware
remain trusted. The proof stops at normal return or assertion entry.
It does not certify the allocator, random generator, loader, other
executables or service as a whole.

### Independent execution and replay

The [local probe](capture_probe.sh) compiles the exact generated C
source, checks the object identity and links the
[Makoto driver](../../../crates/makoto-cgen/benchmarks/reconciliation/README.md#reproduce-locally).
The archived report came from a Rust observer that is retired. The
report still names its digest and toolchain. A fresh run must reproduce
50,033,644 of the 50,036,761 stream bytes. The rest are three lines on the
physical layout of Rust receipts and 63 lists of Rust vector capacities.
The driver parses them and makes no claim about them. A fresh run writes
a [short record](measured_sources.sh) with the digests of the archived
report, the driver sources, the kernel object and the stream. The
[Makoto reference](capture_rows/src/model.mkt) supplies the source and
compiler identities and independently generates the observer's expected
stream. Its 576 edge cases include both receipt kinds,
absent options, all assessment-coordinate mismatch combinations and
64-bit boundaries. Five pass, and 72, 249 and 250 produce codes 1, 2
and 3. The probe checks 61 growth checkpoints and all 50 million
live column bytes against independent expectations. For each error
class it tests zero-based indices 65,534, 65,535, 65,536 and 999,999.
The local accepted counts are 65,534, 0, 1 and 16,974. Retrying from
the refused row accepts zero and leaves the seven totals unchanged.

The separate defect check applies the receipt rules to payment 0 and
maintenance receipt 48. Each of the 26 edits is tested with all seven
opening balances nonzero. The outcomes are 7 conservation errors, 9
maintenance errors and 10 payment errors. A second attempt gives the
same error and unchanged balances in each case. The account 8 and
revision 2 controls each accept one otherwise valid payment.

The standalone [fixture](capture_rows/test.sh) and
[measured-code test](measured_code/test.sh) use the self-hosted
[reader build](receipt_build.sh), a C11 compiler and `jq`. The second
test also uses `xxd`. Run `sh toolchain/bootstrap.sh --snapshot` from
the repository root or set `MAKOTO_TOOLS` to an existing build.
The first fixture checks the independent 50,036,761-byte stream, its
24,944-byte report and all 33 report mutations. The bounded caller's
reference reads the eight live columns directly from this model.
The [projection reader](capture_rows/src/projection.mkt) verifies each
of 16 batch lengths, all eight capacities per batch, the exact live
column slices and each payload digest. An [independent packer](capture_rows/pack.mkt)
constructs the batches from the physical columns. Changing the first
live kind byte must fail. The [probe reader](capture_rows/src/probe.mkt)
checks the original five input digests. With `--report` it reads the
sources in place. With `--output` it copies the checked bytes to a private
directory and compiles only `kernel.c`. The name in the retained CaptureRetail Lean
comment refers to the historical observer host.
The fixture exercises
the reader with sample image metadata and one targeted word in the
template. The archive controls additionally use the measured image,
all regenerated sources, five input files and the inherited objects.

Set `v` to the extracted `7f2d9dfc-delta-capture`. The offline readers
execute no retained programs. Use a trusted checkout. The fresh proof
build needs Lean 4.30.0, `leanchecker` and LLVM. The fresh probe needs
the pinned Apple ARM64 clang and the self-hosted toolchain. Use new output
paths.

```sh
audit=formal/native/reconciliation
run="$v/stack/caller/arm/validation/delta-run"
sh "$audit/capture_rows/test.sh"
sh "$audit/archive_replay/test.sh"
bash "$audit/lifetime_archive.sh" --stage capture --archive "$v"
bash "$audit/lifetime_archive.sh" --stage capture --archive "$v" --controls
bash "$audit/capture_probe.sh" --run "$run" --report "$v/probe.json" --independent --controls
bash "$audit/capture_probe.sh" --run "$run" --output new-probe.json
PYTHON=python3.12 bash "$audit/projection_verify.sh" --stage capture --archive "$v/stack" \
  --lean-bin "$LEAN_BIN" --output fresh-capture --jobs 4
bash "$audit/lifetime_archive.sh" --stage capture --archive "$v" --rebuilt fresh-capture --observed new-probe.json
bash "$audit/lifetime_controls.sh" --stage capture --archive "$v" --rebuilt fresh-capture --lean-bin "$LEAN_BIN"
```

The build checks 98 modules with 376 dependency reports. Every one
of the earlier 239 proof files must match. The final comparison
checks all 300 proof files byte for byte and the record of the fresh probe.
The final test command also runs Lean on [seven changed sources](proof_series/capture.json)
and checks which proofs fail. Supply only a trusted local rebuild for
these imports.
Use `--independent` on the archive reader to also regenerate the
21 million earlier seed rows. Native source replay is separate. Use
`carry_run.sh --variant delta --archive "$v/stack/caller/arm/validation"` with the
matching trusted Makoto tools as above.

## Linked receipt generator

For the frozen Apple ARM64 deferred benchmark, the [linked proof](SeedDriver.lean)
starts just after the original receipt allocation succeeds. It follows
the fixed seed through the generation of one million receipts, the eight
columns and the selected closure to the seven sums at normal return.
The [earlier driver proof](#receipt-array-to-closure) supplies the part
from the initialized allocation onward, including its assumptions on
allocation, relocation and intervening calls. This extension is specific
to the unmodified run. Fault injection remains a separate model.

### Matching the generator

The [reader](measured_code/src/seed.mkt) takes 133 instructions in
`[0x1000037a0, 0x1000039b4)` and six 64-bit constants starting at
`0x10004a6d0` from the measured image. Addresses are unslid. Lean
[reassembles the blocks](SeedImage.lean.in) and checks the literals,
positions, transfers and exact equality of the instruction list.
The model refuses any different list or table. The reader also rejects
each of 4,256 single instruction bit changes and 384 constant bit changes.

The [arithmetic](SeedArithmetic.lean) and [remainder](SeedRemainder.lean)
proofs recover the decisions from unsigned products, high halves, shifts,
a rotation and comparison thresholds. The [branch proof](SeedPaths.lean)
bounds the tariff index and excludes the zero-divisor path. The
[single traversal](SeedPass.lean) relates the resulting state, including
the occasional fourth draw, to a typed receipt. The [loop proof](SeedLoop.lean)
works for any incoming generator word and positive counter with room
for every slot. It threads the actual scratch and registers between
iterations. It constructs the inactive payloads from the stores.
Each slot receives 154 bytes and keeps six old padding bytes. On exit
x2 is zero, x8 is one million and x22 retains the allocation address.
The final x10 is the end address plus 122 modulo 2⁶⁴. The loop makes
no further access through this cursor.

### What the result reveals

[The two-run proof](SeedIsolation.lean) compares arbitrary initial
registers, scratch, old memory and layouts satisfying the arena conditions.
For the linked seed, the two runs return identical values in all twelve
64-bit words of the seven totals. This is a property of the returned
tuple. It does not establish confidentiality of the input buffer.

In particular, the first receipt is a payment with no effective time.
Its bytes 8 through 15 still contain the original word from scratch
offset 176 at return. Other inactive fields can reuse scratch offsets
368 and 880. This rules out assuming that the physical representation
is cleared. Keep these allocations private. For logging or interchange,
encode the active fields explicitly and omit padding and absent payloads.

The [machine model](SeedMachine.lean) uses a private bank of scratch
words indexed by byte offset and separate receipt memory. It assumes
ordinary little-endian memory, including the unaligned pair store starting
at byte 122. The [program](SeedProgram.lean) groups straight-line operations
and uses explicit transfers and a projected store model. Reassembly
checks the fixed words. The instruction interpretation, grouping, address
projection and correspondence with the processor remain trusted. The
proof does not establish pointer provenance, allocator behavior, the
effects of the clock or other intervening calls, or timing independence.

### Reproduction

Set `v` to the extracted `7f2d9dfc-delta-seeded` directory. Use a trusted
checkout and new output paths. Offline checks treat the archive as data.
The fresh proof build needs Lean 4.30.0, `leanchecker` and LLVM.
For the seed, refill and push probes, first run
`PATH=/usr/bin:/bin sh toolchain/bootstrap.sh --snapshot` at the repository
root. The [build script](receipt_build.sh) uses `target/toolchain` or the
directory named by `MAKOTO_TOOLS`. It compiles only local Makoto sources
with the seed and the system C11 compiler. The measured images supply data.

```sh
audit=formal/native/reconciliation
run="$v/capture/stack/caller/arm/validation/delta-run"
sh "$audit/seed_words/test.sh"
sh "$audit/measured_code/test.sh"
bash "$audit/lifetime_archive.sh" --stage seed --archive "$v"
bash "$audit/lifetime_archive.sh" --stage seed --archive "$v" --controls
bash "$audit/capture_code.sh" --run "$run" --controls
bash "$audit/seed_image.sh" --run "$run" --controls
bash "$audit/seed_probe.sh" --run "$run" --report "$v/probe.json" --independent --controls
bash "$audit/seed_probe.sh" --run "$run" --output new-seed.json
PYTHON=python3.12 bash "$audit/projection_verify.sh" --stage seed --archive "$v/capture" \
  --lean-bin "$LEAN_BIN" --output fresh-seed --jobs 4
bash "$audit/lifetime_archive.sh" --stage seed --archive "$v" --rebuilt fresh-seed --observed new-seed.json
bash "$audit/lifetime_controls.sh" --stage seed --archive "$v" --rebuilt fresh-seed --lean-bin "$LEAN_BIN"
```

The proof build checks 114 modules with 423 dependency reports. All
300 inherited files must match the prior qualification. The new proof
directory has 349 files. The offline controls reject 25 reader changes,
16 image changes and 19 report changes. The [Lean controls](proof_series/seed.json)
import only the trusted local rebuild. They check that Lean rejects a changed word,
lost state propagation, acceptance of unchecked constants and an
incorrect claim that the first absent timestamp is zero.

The standalone [test](seed_words/test.sh) uses the self-hosted tools,
`jq`, 133 instruction words and six literals. It checks the original
64-row sample, runs the million-row trace and independently regenerates
the archived report. It uses one word in the Lean template to test a source edit.
The archive checks additionally require the measured executable, its
identity and fixup checks, the full generated source and the inherited
proof files.

The [interpreter](seed_probe.mkt) executes the extracted words in a
separate model with synthetic starting bytes. The [Makoto reference](seed_words/src/model.mkt)
independently computes expected bytes and states using ordinary remainders.
The [host](seed_probe.sh) checks the measured image digest and extracts
the [generator and constants](seed_words/spans.json) from its immutable
text segment using the native image reader. For a fresh
`--output`, the host compiles the pinned interpreter. Makoto then
checks all 160 million receipt bytes, including six million padding
bytes, one million post-receipt states, instruction visits and the
final 1,048 scratch bytes. It also changes 17 instructions or constants
one at a time on a 64-row sample. Thirteen first mismatches and four
faults match the predictions. With `--report`, `--independent` regenerates
the expected record without running the interpreter. The measured path
took 60,340,253 modeled instructions and 3,020,062 draws for 800,218
payments and 199,782 maintenance receipts, including 20,062 waivers.
Native S0 replay and timing comparisons remain separate.

The archived seed, refill and push reports retain their Rust source hashes.
Fresh reports name the Makoto interpreter in `interpreter_sha256` and the
push report also names refill in `generator_interpreter_sha256`. The
[seed](seed_words/src/audit.mkt) and [refill](refill_words/src/audit.mkt)
readers pin both complete encodings. They accept identical pinned bytes or
an archived report followed by its specific Makoto replay. Reversing that
pair, combining interpreter versions or changing any other byte fails.
The [standalone tests](receipt_test.sh) compare the full outputs after
substituting only the source hashes in a private copy of each fixture.

## Bounded receipt projection

The [optional caller](../../../crates/makoto-cgen/benchmarks/reconciliation/projection.md)
fills one set of eight columns directly from a typed producer. It uses
the earlier Makoto batch object. The measured deferred generator is
the reference for the fixed-seed comparison. The caller does not need
a million-element raw receipt array.

### Connecting the bytes to the batch

[ProjectionLive](ProjectionLive.lean) equates a direct fold with
the measured receipt reader on an arbitrary fitting source. It also
covers a window starting in the middle of a slice. The proof applies
for arbitrary inactive fields and padding satisfying the original
reader contract. [ProjectionBuffer](ProjectionBuffer.lean) models
resetting all eight lengths without releasing their capacities. It
establishes that a fitting refill needs no growth and that every live
byte agrees with fresh projection. Earlier bytes past the new lengths
can survive. The capacity guard models the bound on the batch.

[ProjectionBacking](ProjectionBacking.lean) installs the new prefixes
at the allocation addresses. The old growth policy limits capacity to
twice the length or a small minimum, which need not hold on a short
final refill. The proof trims the capacity in a logical view only. The
installed bytes coincide, and the allocation hypothesis still covers
the full original capacities. The read of every selected element is
in range and reconstructs its projected field. Equal projected receipts
give identical live bytes across distinct old heaps and base addresses.

[ProjectionExecute](ProjectionExecute.lean) joins this refill to
the decoded Makoto batch. It reconstructs the rows from the installed
byte memory before each call, carries the same buffers into the next
iteration and stops on refusal. This reconstruction specifies what the
batch can read. The adapter itself passes slices. [ProjectionChunks](ProjectionChunks.lean)
and [ProjectionPrefix](ProjectionPrefix.lean) show agreement with
a serial reference for every valid width from 1 to 65,535, including
empty input, short tails, nonzero opening ledgers and overflow. A
retry of the refused suffix may use any other valid width.

[ProjectionRead](ProjectionRead.lean) checks the ordered producer
indices, caller arithmetic and assertions. If the first failure occurs
at zero-based index `k`, the read count is the smaller of the length
and `(k / width + 1) * width` with natural division. The implementation
adds a bounded remainder to the current start, so the mathematical
round-up need not fit in a word. [ProjectionResult](ProjectionResult.lean)
gives the global prefix, seven sums, retry and read trace. For the
linked million-row seed, the new result agrees with the tuple returned
by the earlier capture for every admissible layout.

### Scope and reproduction

The proof assumes successful reservations, valid typed inputs, a stable
producer, the pinned ABI, the modeled instruction semantics and disjoint
allocations. The connection to the new Rust source and its compiler
is manual. The previously checked batch semantics apply to the unchanged
object. The new linked application has no machine-code proof. Old
storage outside a live slice is private and may retain earlier contents.
There is no guarantee of erasure, producer rollback or timing independence.

Set `v` to the extracted `7f2d9dfc-delta-projection`. The offline archive
reader treats retained files as data. Use trusted local sources, new
output paths, Lean 4.30.0 with `leanchecker`, LLVM and the pinned Apple
ARM64 toolchain for fresh builds. Only the fresh build supplies imports
for the proof mutation checks.

```sh
audit=formal/native/reconciliation
bench=crates/makoto-cgen/benchmarks/reconciliation
run="$v/seeded/capture/stack/caller/arm/validation/delta-run"
bash "$audit/lifetime_archive.sh" --stage projection --archive "$v"
python3.12 -OB "$bench/projection_stats_test.py"
python3.12 -OB "$bench/projection_cases.py" --run "$run" --study "$v/study"
bash "$audit/boundary_probe.sh" --run "$run" --output fresh-observed
PYTHON=python3.12 bash "$audit/projection_verify.sh" --archive "$v/seeded" \
  --lean-bin "$LEAN_BIN" --output fresh-projection --jobs 4
bash "$audit/lifetime_controls.sh" --stage projection --archive "$v" \
  --rebuilt fresh-projection --lean-bin "$LEAN_BIN"
bash "$audit/lifetime_archive.sh" --stage projection --archive "$v" \
  --rebuilt fresh-projection --observed fresh-observed
```

The combined build checks 122 modules and 462 dependency reports.
The qualification compares all 374 proof files, including 349 from
the earlier generator. Five proof changes fail at the intended theorem.
The fresh execution compares 50 million column bytes and 262 ledger
cases, with 229 refusals retried. The
[driver test](../../../crates/makoto-cgen/benchmarks/reconciliation/driver/test.sh)
also runs six altered callers, which give the predicted wrong answers or
read counts, and refuses each of the eight reservations. Run the
[paired benchmark](../../../crates/makoto-cgen/benchmarks/reconciliation/projection.md#reproduction)
separately for new timings. Native source replay still uses `carry_run.sh --variant delta`
with the matching trusted tools and the validation directory above.

## Relinked bounded caller

The `7f2d9dfc-delta-boundary` qualification retains a fresh Apple
ARM64 link of the [bounded caller](../../../crates/makoto-cgen/benchmarks/reconciliation/projection.md).
It uses the earlier pinned sources and Makoto object. The original
four-arm study did not retain its Rust executable. Its clock readings
cannot establish the identity of this link. No new timings enter
this qualification.

### What the proofs cover

[BoundaryImage](BoundaryImage.lean.in) checks four fragments of
`bounded::<true>` at half-open word ranges [16,25), [50,53), [82,101)
and [185,228). Reassembly checks 74 words. The decoded reservation
limit, slice limit and decrement drive the scalar model. Both limits
must be 65,535 and the decrement must be one. The match fixes stack
offsets, registers, local edges and call targets in the fragments.
The rest of the caller is checked separately by the image reader.

[BoundaryControl](BoundaryControl.lean) proves the remaining-length
subtraction, unsigned minimum, nonwrapping end index and countdown
over 64-bit values. A success must consume the slice and a refusal
must leave at least one row. Only the low byte of the status is
defined. [BoundaryLoop](BoundaryLoop.lean) establishes agreement
with the producer trace for every representable length, any opening
ledger and any upper 56 status bits. Each push supplies one row in
order. The callee in this model is the decoded `Linked.call`.

[BoundaryAdapter](BoundaryAdapter.lean) interprets the relocated
guard, descriptor setup and return. The only adapter word changed
from the previous link is the BL at index 71. The proof checks both
BL destinations and links under a common slide. Given the live
headers, the kind-length load into X3 and a zero lower bound, the
lengths read back from all eight output descriptors match the
computed span. The opening totals survive the handoff. The return
requires the callee write bound, restored SP and correct LR. Its
two result registers reach the caller intact. The linked Makoto
symbol matches all 354 words in the earlier instruction proofs.

[BoundaryReserve](BoundaryReserve.lean) models requests and ordinary
cleanup for every prefix of successful reservations. A failed attempt
precedes every producer read and ledger update. Each acquired column
is released exactly once. For valid widths the requested payload is
at most `50 * min(width, length)` bytes. An empty input has eight
source-level zero-capacity reservations and no allocator request.
The failing column is a model observation. The public error is
`TryReserveError`.

[BoundaryResult](BoundaryResult.lean) connects the checked fragments
to the reusable byte model, serial prefix, seven balances and the
million-receipt result. After a refusal, retry may use a different
valid width, buffers, addresses and previous memory, provided the
new reservation and layout assumptions hold. The timed harness
asserts full success before returning the tuple. A refused payment
takes the assertion path. A reservation failure reaches the separate
unwrap failure. Only `check_case` retries a refused suffix.

### Independent checks

| Reader | Extent | Single-bit changes rejected |
| --- | --- | ---: |
| [Timed caller](bounded_words/src/pattern.mkt) | 290 words including 113 pinned generator words | 9,280 |
| [Storage](bounded_words/src/linked.mkt) | 497 helper words, 31 stub and resolver instructions, 5 offsets | 17,056 |
| [Retry](bounded_words/retry.json) | 654 of 920 words with the entire function pinned | 20,928 |

The timed reader checks the 768-byte frame, the 192-byte header copy,
eight length resets, argument setup, panic edges and twelve-word
permutation of the returned totals. The retry reader starts from
the oracle's prefix and status, checks the 160-byte stride, both
adapter calls, zero accepted on retry, matching status and twelve
unchanged ledger words. Each negative control edits one bit before
the reader checks the candidate. A digest rejection in a pinned
region establishes byte identity only. The [binding reader](boundary_bindings/src/imports.mkt)
checks the common resolver and five stubs against the loader's section,
symbol, relocation and pointer data. Another 37 controls change
import or fixup metadata and ten change observation data or inventory.
Four targeted Lean mutations break the release order, refusal branch,
full-refusal check and producer sequence.

The separate [instrumented process](../../../crates/makoto-cgen/benchmarks/reconciliation/driver/observer.c)
returns a null pointer on a chosen request of the bounded Makoto caller. An
[independent calculator](boundary_words/src/allocation.mkt)
predicts the exact request sizes, alignment, release counts, totals
and read-ahead. The observer checks pointer identity and order before
each release. All 32 failures across four capacities release the 112
prior allocations in aggregate. The other 20 cases cover eleven
refusals, four successful nonempty inputs, two empty inputs and three
invalid widths. These results concern the instrumented process. They
do not measure allocator metadata or resident memory.

### Reproduction

Set `v` to the extracted `7f2d9dfc-delta-boundary` directory. Use a
trusted checkout, the pinned Apple ARM64 clang, Lean 4.30.0 with
`leanchecker`, LLVM and fresh output paths. The offline readers
never run retained binaries. The proof build uses local sources and
the retained relink as data. The archived executable contains a retired
Rust caller, so this checkout cannot link that image again. A fresh
`boundary_probe.sh` run reproduces its observations with the Makoto caller.

```sh
audit=formal/native/reconciliation
prior="$v/projection"
base="$prior/seeded/capture/stack/caller/arm/validation"
sh "$audit/projection_inputs/test.sh"
sh "$audit/boundary_words/test.sh"
sh "$audit/boundary_bindings/test.sh"
sh "$audit/bounded_words/test.sh"
bash "$audit/boundary_image.sh" --image "$v/observed/project" --run "$base/delta-run"
bash "$audit/boundary_image.sh" --image "$v/observed/project" --controls
bash "$audit/lifetime_archive.sh" --stage boundary --archive "$v"
bash "$audit/lifetime_archive.sh" --stage boundary --archive "$v" --controls
bash "$audit/boundary_probe.sh" --run "$base/delta-run" --output fresh-observed
PYTHON=python3.12 bash "$audit/projection_verify.sh" --stage boundary --archive "$prior" --image "$v/observed/project" \
  --lean-bin "$LEAN_BIN" --output fresh-proof --jobs 4
bash "$audit/lifetime_controls.sh" --stage boundary --archive "$v" \
  --rebuilt fresh-proof --lean-bin "$LEAN_BIN"
bash "$audit/lifetime_archive.sh" --stage boundary --archive "$v" \
  --rebuilt fresh-proof --observed fresh-observed
bash "$audit/carry_run.sh" --variant delta --archive "$base" --tools "$TOOLS" --output native-replay.json
```

The [source reader](projection_inputs/README.md) keeps the
original checked loop separate from the optimized variant. The standalone
`boundary_words/test.sh` reconstructs the 52 requests,
the output bytes and the complete allocation report using the five
build identities in the reservation fixture. To run only the fresh
allocation probe on the pinned host, use
`bash "$audit/boundary_probe.sh" --run "$base/delta-run" --allocation`.

The [bounded caller fixture](bounded_words/README.md) assembles the eight
retry ranges, checks the four reservation routines and matches the
caller, including its cold paths. The standalone `boundary_bindings/test.sh`
models all five imports and their common resolver. It also checks 384
single-bit changes and eight metadata edits for the resolver and `_free`
in isolation, and the six altered allocation records. The archive command with
`--controls` reads all five imports from the retained program, checks
function fixups and submits the changed reports and filesystem entries
to the same observation reader used by the boundary audit.

The six new modules add 29 dependency reports to the 122-module
projection qualification. The comparison covers 393 proof files,
including all 374 inherited files. The caller comparison includes
the 14 populated file-backed sections and the parsed call and
storage metadata. It reports whole-file SHA-256 values separately.

The proof assumes the scalar interpretation of the matched fragments,
one correct push per generated row, live vector headers, memory
ownership, allocation, pointer provenance and separation, and
preservation of the caller's registers and stack across calls.
The new generator has different instructions from the earlier
receipt capture. The [generator follow-up](#bounded-receipt-generator)
covers the arithmetic and stores of both pinned ranges.
The adapter and scalar proofs are separate at the ABI boundary.
The outer caller, allocator, panic and unwind code,
dynamic loader, compiler and ISA semantics remain unverified. Clearing
lengths provides no erasure guarantee. This local S0 study leaves
the signed Norito inventory unchanged.

## Bounded receipt generator

The `7f2d9dfc-delta-refill` qualification addresses the two generator
ranges that the [caller audit](#relinked-bounded-caller) identified
by their bytes. The retained Apple ARM64 image is a relink from the
pinned sources. The earlier clock readings belong to the original
four-arm experiment. This extension adds no new timing observations.

### From the image to one receipt

[RefillImage](RefillImage.lean.in) reassembles setup words [53,82)
and body words [101,185) in the 290-word `bounded::<true>` caller.
These 113 words are disjoint from the 74 previously reassembled
control words. The theorem checks their positions in the same caller,
six constant loads from twelve 64-bit lanes and the original frame,
seed and argument assignments. [The image reader](refill_image.sh)
extracts operands, offsets, targets and the file-backed constant
range. It rejects fixups overlapping that range.

[RefillMachine](RefillMachine.lean) uses relative stack addresses.
[RefillReady](RefillReady.lean) establishes the live registers and
the constants cached at SP+32 through SP+127. Maintenance materializes
five tariff words at SP+608 through SP+647. [RefillDraws](RefillDraws.lean)
proves the reciprocal reductions, decisions, tariff lookup, nonzero
divisor and X21 transition. The second draw starts before the kind
branch. A partial maintenance charge takes a fourth draw.

[RefillWrite](RefillWrite.lean) applies the actual store groups in
order. [RefillSlot](RefillSlot.lean) checks the layout against the
encoding with arbitrary previous contents at SP+416. The 160 bytes
include six bytes of tail padding. The inactive timestamp on a
payment and inactive assessment and hash bytes on maintenance may
retain prior contents. Neither they nor the padding affect the eight
projected fields. The result gives no erasure guarantee.

[RefillDispatch](RefillDispatch.lean) joins the three paths at word
185, before X0 and X1 are assigned for `push_row`. It proves that
the model reaches this point with the source receipt and next seed
for every live input state. A transfer to the zero-divisor trap or
an unexpected successor has no successful result.

### Batches and refusals

[RefillStream](RefillStream.lean) reads the projected bytes before
each intervening call. Such calls may change every byte of the slot
and every register outside the live set. They must preserve the
cache, live constants and X21. The logical list records producer
observations. It requires no physical array of receipts. The proof
allows arbitrary splits, including the short last batch. Empty input
skips setup.

[RefillResult](RefillResult.lean) relates the scalar caller's index
trace to exactly that many generated rows and the internal seed
after those rows. For a request of length `n` and first refusal
after `a` accepted rows, the producer stops at

```text
min(n, (a / 65535 + 1) * 65535)
```

Here division rounds down. The producer can be ahead by one to
65,535 rows. The timed wrapper asserts success. A retry starts at
the committed count and must retain or regenerate the unread part
of the filled batch. X21 at the producer cut is neither a return
value nor a retry checkpoint. On the million-row success path the
proof connects the complete projected list to the same totals as
the earlier array model.

### Independent replay

The [interpreter](refill_probe.mkt) executes the extracted instructions
twice with different initial scratch bytes. A separate calculation
using ordinary division predicts the state and each write. The check
covers the full slot including untouched bytes, write footprint,
projected fields and seven balances. Each retail run visits all 113
instructions and executes 42,340,245 of them. The 3,020,062 draws
produce 800,218 payments and 199,782 maintenance receipts, including
20,062 fourth draws. Four further inputs have lengths 1, 65,534,
65,535 and 65,536 with distinct seeds.

The [Makoto reader](refill_words/src/trace.mkt) checks visit counts,
balances and scratch patterns in the interpreter's binary trace. It
uses [streaming SHA-256](../../../std/sha256.spec.mkt) to hash each
column across chunks without copying the column. The
[archive reader](lifetime_archive.sh) passes both earlier observations
to the [comparison](refill_words/src/audit.mkt). It matches every retail
chunk and column digest with the compiled observation, and the state
sequence, decisions and totals with the earlier seeded run. Physical
slot hashes may differ across initial patterns. The eight columns
agree over all 50,000,000 live bytes.

| Control | Rejected changes |
| --- | ---: |
| One instruction bit or one constant bit | 3,616 + 768 |
| Operand, span, transfer or mapping | 20 |
| Altered execution with a predicted first divergence | 25 |
| Replay report field | 18 |
| Independent observations and canonical bytes | 13 |
| Lean theorem with a specified failing goal | 5 |

The bit checks cover the generator again with a semantic reader.
They overlap earlier whole-caller byte checks. The [Lean controls](proof_series/refill.json)
alter a branch destination, tariff placement, payment count,
assessment field and waiver subtraction.

### Reproduction

Use a trusted checkout on Apple ARM64. Set `v` to the extracted
`7f2d9dfc-delta-refill` directory. Use the matching Apple Clang, LLVM and
Python 3.12 tools, Lean 4.30.0 binaries in `LEAN_BIN`, the frozen
compiler and verifier in `TOOLS`, and fresh output paths. Treat all
retained code and proof objects as data.

```sh
audit=formal/native/reconciliation
prior="$v/boundary"
image="$prior/observed/project"
base="$prior/projection/seeded/capture/stack/caller/arm/validation"
sh "$audit/refill_words/test.sh"
bash "$audit/lifetime_archive.sh" --stage refill --archive "$v"
bash "$audit/lifetime_archive.sh" --stage refill --archive "$v" --controls
bash "$audit/boundary_probe.sh" --run "$base/delta-run" --output fresh-observed
bash "$audit/refill_image.sh" --image "$image" --controls
bash "$audit/refill_probe.sh" --image "$image" \
  --output fresh-replay.json --controls
PYTHON=python3.12 bash "$audit/projection_verify.sh" --stage refill --archive "$prior" --image "$image" \
  --lean-bin "$LEAN_BIN" --output fresh-proof --jobs 4
bash "$audit/lifetime_controls.sh" --stage refill --archive "$v" \
  --rebuilt fresh-proof --lean-bin "$LEAN_BIN"
bash "$audit/lifetime_archive.sh" --stage refill --archive "$v" \
  --rebuilt fresh-proof --observed fresh-observed --replay fresh-replay.json
bash "$audit/carry_run.sh" --variant delta --archive "$base" --tools "$TOOLS" --output native-replay.json
```

The [standalone script](refill_words/test.sh) needs the same self-hosted
tools as the seed test. It uses [extracted words](refill_words/machine.json),
two compressed historical samples and the two original reports. It checks
the generator and push interpreters on all five input lengths and checks
each predicted refusal. Makoto reads a snapshot of the 452,322,028-byte
trace and constructs the 18,235-byte canonical report. The standalone
comparison reuses the generator report's logical fields. The archive
controls use the separate seeded and compiled observations and check both
replay files. Rebuilding the bounded caller still requires the original
toolchain.

Nine modules add 35 checked dependency reports. The complete build
compares 421 proof files, including 393 inherited files, for 137
modules and 526 reports. The matching native release has 1,796
proved obligations, zero assumed and zero open.

This is a local S0 result about a specified scalar interpretation.
It assumes an aligned, nonwrapping private frame, the slot at SP+416,
disjoint storage, correct relocation, one correct push per row,
live headers, successful reservation for the result theorem and the
stated call preservation. The [store follow-up](#bounded-column-stores)
checks these pushes and header updates. The generator model separates
the cache, tariff and receipt memories. Full Rust control flow and
stack ownership, panic and unwinding, allocator and loader semantics,
the compiler chain and independent ISA correspondence remain open.
The ABI and scalar proofs meet through their stated assumptions.
The signed Norito inventory is unchanged.

## Bounded column stores

The [generator proof](#bounded-receipt-generator) stops at a receipt
in a reused slot. The `7f2d9dfc-delta-push` qualification follows that
receipt through eight stores into the columns read by the Makoto
batch. It covers the Apple ARM64 relink of the bounded Rust caller.

### From reservation to the first row

[PushCopy](PushCopy.lean) begins on the successful reservation edge.
The caller moves 192 bytes of vector headers from SP+416 to SP+224
before reusing SP+416 for receipts. The model tracks the two loads
held in X8 and Q0 across the intervening transfers. It proves all
192 destination bytes equal the original source bytes and that
addresses outside the destination keep their contents.

The 13 transfers and address setup account for 28 caller words.
Words 21 and 22 also belong to the earlier control proof. Together
with the generator, the models reassemble 213 distinct positions in
the 290-word caller. [PushImage](PushImage.lean.in) checks the
argument addresses, branch, return link, countdown, eight clears
and final length load at their original positions. It also reassembles
all 143 words of `push_row` at the unslid address `0x10000701c`.

### What a successful push writes

[PushFields](PushFields.lean) checks 18 receipt load sites and
the decisions for absence, account, month and revision. Even an
absent assessment causes two payload loads. Their bytes must be
readable. The selected values are zero independently of those bytes.
The flag calculation handles the skipped coordinate comparisons
and the hash and effective-time tags.

[PushHeaders](PushHeaders.lean) interprets eight 24-byte headers
with capacity, pointer and length at offsets 0, 8 and 16. It proves
the batch clears change only the length slots. [PushSteps](PushSteps.lean)
reads each guard from the state left by earlier writes. A missing
header read fails. On the fast path it reads the pointer, writes
the indexed payload and increments the length.

[PushAddress](PushAddress.lean) uses allocated, disjoint ranges and
spare capacity to prove alignment, bounds and absence of wrap.
[PushPayload](PushPayload.lean) relates the physical bytes to a
logical append, including untouched addresses. Each row writes two
bytes and six 64-bit values for 50 payload bytes, plus 64 bytes of
length updates. Clearing lengths leaves old payload bytes in place.

**Growth is a partial update.** The guard tests equality of length
and capacity. If column `c` is the first full column, the growth edge
has already applied the writes for columns before `c`. The proof
stops there. Valid vector headers and sufficient reservation exclude
this path in the bounded run. A malformed length above capacity lies
outside the guarantee. A ledger refusal occurs later, after all
columns for the batch are ready.

### Between calls and across batches

[PushFrame](PushFrame.lean) models the four saved register pairs
in a private 64-byte frame. It establishes preservation of X19
through X29, including X21 for the random stream and X25 for the
countdown, and recovery of the link. The register model permits
arbitrary volatile state and assumes an intact save area and cache.

[PushBatch](PushBatch.lean) alternates generator steps and successful
pushes, carrying the slot contents and memory forward. The induction
allows an existing prefix or freshly cleared columns. [PushSnapshot](PushSnapshot.lean)
recovers the rows from the updated memory and loads X3 from the
first length. Its separate forwarding theorem checks the adapter
handoff under the stated ABI and ledger premises.

[PushLoop](PushLoop.lean) passes the recovered rows to `Linked.call`
and repeats only after success. [PushResult](PushResult.lean) joins
this memory model to the earlier scalar caller through equality of
their results. Given a successful reservation of at least
`min(65535, n)` entries per column, it covers an arbitrary seed,
opening ledger and request length below 2^64. Empty input needs no
row. A refusal returns the committed prefix even when more rows
were produced. The timed wrapper accepts only success. For the
million-row retail run the model yields all seven totals of the
earlier array calculation.

### Independent replay of the helper

The [instruction interpreter](push_probe.mkt) takes physical receipt
slots from the [generator interpreter](refill_probe.mkt). The
[Makoto reader](refill_words/src/push.mkt) compares state, decisions, totals and live
column bytes with the earlier run, including the short last chunk.
The [image checker](push_image.sh) predicts visit counts separately.

| Input | Checked result |
| --- | --- |
| Retail, each of two scratch patterns | 800,218 payments at 108 instructions and 199,782 maintenance rows at 94 instructions |
| Each million-row pass | 105,203,052 helper instructions, 113 distinct words, 16 chunks and 50,000,000 live bytes |
| Four additional lengths per pattern | 1, 65,534, 65,535 and 65,536 rows |
| Five assessment paths, eight tag combinations and four patterns | 160 successful returns, 115 distinct words |
| Each possible first full column | 80 stops at the growth calls, ten per column, including the preceding stores |

Together the synthetic cases visit 131 of 143 words. The 12 words
after the growth calls are checked as encodings only. The interpreter
stops at the calls and makes no claim about their results.

| Control | Rejected changes |
| --- | ---: |
| One bit of the helper | 4,576 |
| Image structure, mapping or caller | 25 |
| Execution with a specified failure | 42 |
| Retained report field | 22 |
| Generator comparisons and interpreter inputs | 55 + 5 |
| Success and growth visit counts | 286 |
| Lean theorem with a specified failing goal | 12 |

The bit checks overlap the previous storage inventory. The
[comparison tests](refill_words/src/comparison.mkt) exercise the checks separately
from the archive digest. The [Lean controls](proof_series/push.json)
require the expected diagnostic at the edited theorem.

### Reproducing the bounded store qualification

Use a trusted checkout on Apple ARM64. Set `v` to the extracted
`7f2d9dfc-delta-push` directory. Use matching Apple Clang, LLVM and Python
3.12 tools, Lean 4.30.0 binaries in `LEAN_BIN`, the frozen compiler
and verifier in `TOOLS`, and new output paths. Read archived files
as data and rebuild proof objects locally.

```sh
audit=formal/native/reconciliation
prior="$v/refill"
image="$prior/boundary/observed/project"
base="$prior/boundary/projection/seeded/capture/stack/caller/arm/validation"
sh "$audit/refill_words/test.sh"
bash "$audit/lifetime_archive.sh" --stage push --archive "$v"
bash "$audit/lifetime_archive.sh" --stage push --archive "$v" --controls
bash "$audit/boundary_probe.sh" --run "$base/delta-run" --output fresh-observed
bash "$audit/refill_probe.sh" --image "$image" \
  --output fresh-generator.json --controls
bash "$audit/push_image.sh" --image "$image" --controls
bash "$audit/push_probe.sh" --image "$image" \
  --output fresh-push.json --refill fresh-generator.json --controls
PYTHON=python3.12 bash "$audit/projection_verify.sh" --stage push --archive "$prior" --image "$image" \
  --lean-bin "$LEAN_BIN" --output fresh-proof --jobs 4
bash "$audit/lifetime_controls.sh" --stage push --archive "$v" \
  --rebuilt fresh-proof --lean-bin "$LEAN_BIN"
bash "$audit/lifetime_archive.sh" --stage push --archive "$v" --rebuilt fresh-proof \
  --observed fresh-observed --generator fresh-generator.json --replay fresh-push.json
bash "$audit/carry_run.sh" --variant delta --archive "$base" --tools "$TOOLS" --output native-replay.json
```

Twelve modules add 41 dependency reports. Compare 458 proof files
including the 421 inherited files. The combined build has 149
modules and 567 reports. The native release still has 1,796 proved
goals, zero assumed and zero open.

This local S0 result uses separate scalar models for receipt reads,
header and payload writes, register saves and the caller. Their
composition assumes disjoint private memory, correct relocation,
valid allocation and pointer provenance, X19 preserved on return
from reservation and stable buffers across the adapter. The model
groups receipt reads before stores using separation. The
[shared-memory follow-up](#shared-memory-across-bounded-calls)
checks the adapter and buffer preservation in one byte memory.
Complete Rust control flow, panic and unwinding, growth and allocator
execution, the compiler chain and independent ISA semantics remain
open. No stale-byte erasure, timing or deployment guarantee follows.

## Shared memory across bounded calls

The `7f2d9dfc-delta-bridge` qualification follows one memory through
the header copy, the eight column stores, the linked Makoto batch,
the return to Rust and the next batch. Both a full batch and a short
last batch reuse the previous call's buffers. The earlier
[store model](#bounded-column-stores) reconstructed a list of rows
at the call boundary. The new execution reads its descriptors and
ledger from the memory that the caller supplies. The row list appears
in the proof of correspondence.

### A call and its return

[BridgeStore](BridgeStore.lean) uses a single byte memory. Each
length and capacity load sees the effects of all prior stores. For
a valid allocation with spare capacity the payload writes commute
with the earlier length writes because their byte ranges are
disjoint. This justifies comparing the sequential machine with
the previous split store model. The shared model returns
no result on growth. The split model records the preceding writes
at that edge.

[BridgeLayout](BridgeLayout.lean) separates the entire capacity of
every column from the 768-byte caller, 160-byte adapter and 144-byte
kernel frames. [BridgeMemory](BridgeMemory.lean) checks that copying,
resetting and filling the vectors preserve the ledger, cache bytes
and saved registers. [BridgeFill](BridgeFill.lean) alternates
the generator and the single-memory stores.

| Offset from caller SP | Contents and lifetime |
| --- | --- |
| −304 to −161 | Private kernel saves and scratch |
| −160 to −1 | Adapter descriptors, stacked argument and saved FP/LR |
| 0 to 31 | Caller bookkeeping, outside the producer cache |
| 32 to 127 | Cached constants, preserved across calls |
| 128 to 223 | Twelve 64-bit ledger words, updated by the batch |
| 224 to 415 | Eight vector headers, preserved by the adapter and batch |
| 416 to 671 | Reservation result, receipt scratch and tariff workspace |
| 672 to 767 | Saved caller registers, preserved through the loop |

[BridgeView](BridgeView.lean) establishes the byte view after
descriptor construction. The first seven descriptor pointers are
in registers and the eighth is on the stack. [BridgeCall](BridgeCall.lean)
uses the relinked branch destination, checks the kernel's twelve
saved words against the returning bank and reloads the adapter's
FP and LR from the actual post-call memory. Its write bound covers
both sides of the private stack interval.

[BridgeBank](BridgeBank.lean) converts the generator's relative
addresses to absolute X24 and FP for the call and back on return.
[BridgeReturn](BridgeReturn.lean) loads X3 from the first live length.
It checks the returned SP and link and extracts the count and low
status byte. The scalar caller tests the count and status.
Every caller byte outside the ledger and every reserved payload byte,
including the inactive tail, is unchanged by the call. This permits
[BridgeLoop](BridgeLoop.lean) to feed the post-call state into the
next iteration. It reads the twelve final ledger words from memory.

### Commit, retry and the timed wrapper

[BridgeResult](BridgeResult.lean) relates the machine to the
existing committed-prefix and read-ahead results for arbitrary
opening balances, seeds and representable lengths under the stated
capacity and memory premises. [BridgeRetry](BridgeRetry.lean)
restarts from the returned memory before buffer destruction. It
uses the seed at the **committed count** to refill the first batch
of the uncommitted suffix. An unchanged rejected row yields the
same code, zero new accepted rows and the same ledger. A retry
after a timed assertion or destruction is outside this theorem.

[BridgeInit](BridgeInit.lean) checks the prologue, six register
pairs and the three paired vector stores that zero all 96 ledger
bytes. [BridgeEdges](BridgeEdges.lean) connects the first capacity
load to the reservation failure sentinel and the final two tests to
the timed success predicate. [BridgeTuple](BridgeTuple.lean) decodes
the six load pairs and six store pairs that reorder the ledger into
the returned Rust tuple. [BridgeExit](BridgeExit.lean) reads the
saves from the resulting memory and restores X19 through X30 and SP.

[BridgeNormal](BridgeNormal.lean) and [BridgeProgram](BridgeProgram.lean)
compose these results for the timed wrapper with its blank opening
ledger. Successful execution delivers the complete tuple to the
original X8 destination and returns through the incoming X30.
A refused batch leaves its committed ledger at the pre-destruction
cut. The timed wrapper has no normal tuple result on that path.

The [image reader](bridge_image.sh) checks the 13 direct calls,
19 direct jumps and conditional branches, one return and one trap.
The reassembled fragments cover all 290 caller positions. Three
positions overlap earlier fragments, at words 13, 21 and 22. The
last 42 words include assertion paths and unwind transfers. Coverage
of an encoding does not imply that execution visits it. The proofs
stop at transfers to external handlers.

### Compiled observation

The archived ARM64 harness used a private 768-byte caller
frame and synthetic alternating rows. All 352 calls entered the measured
Rust adapter. It rejected 13 invalid ranges or shapes with code 7 before
calling the kernel. The other 339 calls reached the Makoto object. The
[driver's observer](../../../crates/makoto-cgen/benchmarks/reconciliation/driver/observer.c)
repeats the same 352 cases with a 768-byte frame of its own.
The [case generator](bridge_calls/src/model.mkt) predicts the complete
input and output streams, including the returned ledger after each
retry or split.
The [launcher](bridge_probe.sh) checks the 77 adapter words and
354 kernel words of the measured executable. It resolves each BL before
masking its displacement. The report also keeps the digest of the 57
archived observer words. The complete column storage is initialized
for observation, including spare capacity. The harness reads the
caller frame after return and avoids the dead callee frames.

| Observation | Result |
| --- | ---: |
| Initial calls, by code 0 to 7 | 35, 18, 9, 9, 18, 45, 18, 13 |
| Unchanged refusals retried from the first uncommitted row | 117 |
| Additional rows accepted on those retries | 0 |
| Successful ranges also checked as two parts | 35 |
| Calls including both halves and retries | 352 |
| Reserved payload bytes checked across calls | 328,115,250 |
| Of those, spare bytes | 108,950 |

Each follow-up reuses the same columns without refilling them and
copies the 96 returned ledger bytes. The harness checks SP, distinct
test patterns for preserved registers and caller storage, and the
entire payload. The [transcript reader](bridge_calls/src/transcript.mkt)
independently derives the output lines from case records, including
all 4,224 ledger words. It counts pairs and the final odd row, writes
each field in [big-endian order](../../../std/big_endian.spec.mkt)
and reads the 96-byte ledger back as twelve words.
The total number of accepted rows counts repeated and split tests.

| Negative control | Rejected changes |
| --- | ---: |
| Direct transfers, terminal instructions and coverage map | 61 |
| Adapter and kernel bit changes | 2,464 + 11,328 |
| Report fields | 23 |
| Observed words and payload bytes in the first case | 115 + 675 |
| Continuation SP, count, status or ledger word | 2,280 |
| Independent prefix and sum changes | 1,320 |
| Lean goals with specific diagnostics | 36 |

### Reproducing the shared-memory qualification

Use a trusted checkout on Apple ARM64, matching Apple Clang, LLVM and
Python 3.12, Lean 4.30.0 binaries in `LEAN_BIN` and the frozen
release tools in `TOOLS`. Set `v` to the extracted
`7f2d9dfc-delta-bridge` directory. Choose fresh output paths.
Treat the retained programs and proof objects as data.

```sh
audit=formal/native/reconciliation
prior="$v/push"
image="$prior/refill/boundary/observed/project"
base="$prior/refill/boundary/projection/seeded/capture/stack/caller/arm/validation"
sh "$audit/bridge_calls/test.sh"
bash "$audit/lifetime_archive.sh" --stage bridge --archive "$v"
bash "$audit/lifetime_archive.sh" --stage bridge --archive "$v" --controls
bash "$audit/boundary_probe.sh" --run "$base/delta-run" --output fresh-observed
bash "$audit/refill_probe.sh" --image "$image" \
  --output fresh-generator.json --controls
bash "$audit/push_probe.sh" --image "$image" \
  --output fresh-push.json --refill fresh-generator.json --controls
bash "$audit/bridge_image.sh" --image "$image" --controls
bash "$audit/bridge_probe.sh" --run "$base/delta-run" --output fresh-bridge.json --controls
PYTHON=python3.12 bash "$audit/projection_verify.sh" --stage bridge --archive "$prior" --image "$image" \
  --lean-bin "$LEAN_BIN" --output fresh-proof --jobs 4
bash "$audit/lifetime_controls.sh" --stage bridge --archive "$v" \
  --rebuilt fresh-proof --lean-bin "$LEAN_BIN" --jobs 3
bash "$audit/lifetime_archive.sh" --stage bridge --archive "$v" --rebuilt fresh-proof \
  --observed fresh-observed --generator fresh-generator.json --replay fresh-push.json \
  --compiled fresh-bridge.json
bash "$audit/carry_run.sh" --variant delta --archive "$base" --tools "$TOOLS" --output native-replay.json
```

The standalone `bridge_calls/test.sh` compares both Makoto models
with reference digests for 25,377 input bytes, 33,537 output bytes
and 75,151 bytes of case data. The archive controls also check the
complete canonical report against the original build inputs and
instruction spans. Only the fresh compilation command runs the
instrumented process.

Seventeen new Lean modules add 75 dependency reports. The full
comparison covers 510 proof files including all 458 inherited
files, for 166 modules and 642 reports. The separate native replay
proves 1,796 of 1,796 source goals with no assumed or open entries.

### Remaining assumptions

These are local S0 results for a specific Apple ARM64 relink.
The timed wrapper assumes the following conditions.

* The incoming SP is 16-byte aligned with 1,072 bytes available
  below it. The reserved columns lie outside that region. They
  have at least `min(65535, n)` entries of capacity each. The first
  pointer is nonzero even for empty input.
* Reservation supplies valid headers and storage and preserves
  the initialized ledger and saved registers. The destructor on
  the reached state preserves X19 to X28, SP, the ledger and the
  saved register bytes. The [destruction proof](#bounded-column-destruction)
  derives this last condition under an external deallocator contract.
* X8 names a writable, 8-byte-aligned 96-byte result disjoint from
  the 768-byte caller frame. The model assumes valid ownership,
  pointer provenance and relocation.

The receipt slot and generator cache still use a relative model.
The physical loop uses mathematical counters and the checked scalar
model supplies its control trace. The destructor arguments and live
registers come from the input register bank and batch report.
Connecting them to the actual bookkeeping reloads remains open.
The proof leaves vector growth, panic handlers, unwinding, the
general compiler chain and independent ISA semantics open.
This qualification adds no timing samples, signed Norito coverage
or deployment approval.

## Bounded column destruction

A cleared vector can still own a buffer. In this Apple ARM64 build
each of the eight `Columns` headers has three 64-bit fields. The
destructor reads the capacity, skips the entry if it is zero, and
otherwise loads the pointer at byte 8. The live length at byte 16
plays no part in this decision.

### What the execution proof establishes

[LifetimeImage](LifetimeImage.lean) reassembles the 41 words at
`0x10000180c` and checks the incoming call at bounded word 219,
the conditional jumps, the seven regular calls, the final tail
branch and the import stub. [LifetimeMemory](LifetimeMemory.lean)
and [LifetimeRun](LifetimeRun.lean) track the register bank and
stack bytes. Each load uses the memory returned by the preceding
call. For the eighth column, both exits restore the frame before
returning directly or transferring control to `_free` with the
original return address.

Under the [external contract](LifetimeMemory.lean), `exactTrace`
gives the ordered list of requests. It includes each pointer with
nonzero capacity exactly once. Disjoint allocations give uniqueness.
[LifetimeExternal](LifetimeExternal.lean) supplies an example
callee that changes volatile registers and all bytes outside the
protected stack interval. On the tail transfer even the 32-byte
destructor frame may be overwritten.

* [LifetimeProgram](LifetimeProgram.lean) derives the earlier
  `Bridge.Released` condition on the actual post-loop memory. For
  success and ledger refusal the wrapper runs cleanup before its
  final comparison. The four stores at words 220 through 223 reuse
  the dead scratch space. They preserve the ledger at offsets
  128 through 223 and the save area at offsets 672 through 767.
  The million-row retail theorem returns the twelve-word tuple
  after eight distinct release requests.
* [LifetimeOutput](LifetimeOutput.lean) adds a separate condition
  for the successful return. X8 must designate an aligned, valid
  96-byte destination disjoint from the frame and **all original
  capacity ranges**. Under that condition `footprint` proves that
  every byte in those ranges has the same modeled value after the
  final stores as immediately after cleanup. This comparison of
  memory functions gives no right to read or reuse freed memory.
* [LifetimeFailureFrame](LifetimeFailureFrame.lean) matches the
  six-word `scratch` prologue and its four saved register pairs.
  Start at word 149 with exactly the first `k` allocations live,
  for any `k` from zero through seven. Assume the intervening
  reservation steps preserved the saves and supplied the expected
  stack state, ledger and error in Q0. The eleven-word failure
  sequence publishes the error, drops exactly that prefix and
  restores the four pairs and SP. [LifetimeFailureCaller](LifetimeFailureCaller.lean)
  checks the sentinel at caller SP + 416 and both error limbs at
  SP + 424 and SP + 432 via the restored X19. The caller selects
  word 270 with its ledger intact. This path stops before panic.
  The protected 768 bytes starting at the `scratch` SP include only
  the first 480 bytes of the outer frame.

### Independent checks on the relink and observer

[lifetime_image.sh](lifetime_image.sh) checks the executable bytes,
`_free` stub, lazy pointer and binding. The
[Makoto interpreter](lifetime_words/src/machine.mkt) runs the original
words with a resolved slot and synthetic inputs.
Each of the four incoming sites (bounded words 219, 282 and 287
and `scratch` word 153) gets all 256 capacity masks. Across 1,024
runs the model visits all 41 words, executes 31,232 body instructions,
reads 12,288 header words and makes 4,096 transfers. Exactly 512
runs take each exit. Starting at a landing pad does not establish
reachability or unwinding. The checks reject 2,432 single-bit
edits and 123 further changes to literals, metadata and execution.

Run `sh formal/native/reconciliation/lifetime_words/test.sh` with a
current Kamotsu for the standalone execution check. The
[test data](lifetime_words/record.json) contains the call pairs,
destructor, release sites and stub extracted from the pinned reservation
words. This check compares all 1,024 traces and the summary and requires
the expected diagnostics for 48 execution changes. The archive checks
below also inspect the loader metadata, Lean literals and caller code.

The archived Rust observer had a different, 226-word
destructor because it instrumented deallocation. The
[driver's observer](../../../crates/makoto-cgen/benchmarks/reconciliation/driver/observer.c)
repeats its requests on the Makoto columns. It checks actual
pointer identity, byte count, alignment and order for all 256
masks with empty, full, mixed, cleared and refilled columns. In
another 16 synthetic batch runs it arms the observer in the last
callback. Four runs succeed and twelve refuse a row. Together the
runs account for 1,296 drops and 5,248 releases, including 2,176
releases at length zero. The reserved bytes total 16,716,200,
compared with 11,625,850 live bytes. The observer rejects 26,245
changed event sequences. The [native audit](lifetime_events/src/audit.mkt)
independently checks the [predicted transcript](lifetime_events/src/observer.mkt)
against the retained digests, with 36,741 event edits and 208 batch
edits. The standalone `lifetime_events/test.sh` reproduces the exact
request and response bytes from the original model. It also changes
one release and updates its transcript digest to exercise the decoder's
order check. Run `lifetime_probe.sh` with `--output` to check fresh
execution of the Makoto columns. The instructions of the retired Rust
destructor are checked only in the archived image.

### Reproducing the destruction checks

Use trusted local audit sources and matching Apple ARM64 Clang,
LLVM and Python 3.12. Set `v` to the extracted
`7f2d9dfc-delta-lifetime` directory, `LEAN_BIN` to the Lean 4.30.0
binary directory and `TOOLS` to the frozen native release tools.
Choose fresh output paths. The archive reader treats retained
images and proof objects as data. The rebuild runs Lean and
`leanchecker` on the local proof sources.

```sh
audit=formal/native/reconciliation
prior="$v/bridge"
image="$prior/push/refill/boundary/observed/project"
base="$prior/push/refill/boundary/projection/seeded/capture/stack/caller/arm/validation"
bash "$audit/lifetime_archive.sh" --archive "$v"
sh "$audit/lifetime_events/test.sh"
bash "$audit/lifetime_probe.sh" --archive "$v"
bash "$audit/boundary_probe.sh" --run "$base/delta-run" --output fresh-observed
bash "$audit/refill_probe.sh" --image "$image" \
  --output fresh-generator.json --controls
bash "$audit/push_probe.sh" --image "$image" \
  --output fresh-push.json --refill fresh-generator.json --controls
bash "$audit/bridge_image.sh" --image "$image" --controls
bash "$audit/bridge_probe.sh" --run "$base/delta-run" --output fresh-bridge.json --controls
bash "$audit/lifetime_image.sh" --image "$image" --controls
bash "$audit/lifetime_probe.sh" --run "$base/delta-run" --output fresh-drops.json --controls
PYTHON=python3.12 bash "$audit/projection_verify.sh" --stage lifetime --archive "$prior" --image "$image" \
  --lean-bin "$LEAN_BIN" --output fresh-proof --jobs 4
bash "$audit/lifetime_controls.sh" --archive "$v" \
  --rebuilt fresh-proof --lean-bin "$LEAN_BIN" --jobs 3
bash "$audit/lifetime_archive.sh" --archive "$v" --rebuilt fresh-proof \
  --observed fresh-observed --generator fresh-generator.json --replay fresh-push.json \
  --compiled fresh-bridge.json --drops fresh-drops.json
bash "$audit/carry_run.sh" --variant delta --archive "$base" --tools "$TOOLS" --output native-replay.json
```

Twenty-two new modules add 96 dependency reports. Compare 577 proof
files, including the 510 inherited files, for 188 modules and 738
reports. The controls reject 61 changed Lean claims and
seven malformed dependency logs. Wrapped lists accept the same
specific dependencies as single-line lists. Compare the original
log bytes in the archived inventory.

### Remaining lifetime assumptions

Allow 1,088 bytes below the aligned incoming bounded SP for the
reservation failure path (768 + 288 + 32) plus space for external
callees. Keep the active stack separate from the heap.
Assume live owned allocations, pointer provenance, a page-aligned
image slide, correct dynamic resolution and a writable output
that survives cleanup. For a listed nonnull argument the external
primitive returns to its incoming X30 and preserves X19 through
X29, SP and the bytes from active SP up to the destructor entry
SP plus 768, exclusive. This abstracts the allocator and loader.
It does not prove the implementation of `free` or erasure.

Deriving the successful headers, partial prefixes and error inputs
from the grow operations remains open. So do the physical generator
cache, receipt scratch and bookkeeping reloads, panic and unwinding,
compiler correspondence and independent ISA semantics. The timed
executable was not retained. This local S0 relink supplies no new
timings, signed Norito entries or deployment approval.

## Reservation from entry to the caller branch

The [destruction proof](#bounded-column-destruction) starts
failure cleanup with a partial set of headers and the two error
words in Q0. The [reservation replay](reservation_replay.sh) checks
how those inputs arise in the same Apple ARM64 relink. It also
checks the successful headers used by [PushCopy](PushCopy.lean).
This is a separate executable model. The Lean theorems retain their
original hypotheses.

### Input partition and call contract

[reservation_replay.sh](reservation_replay.sh) runs the Makoto
Mach-O readers on a private copy of each relink. The [layout
reader](boundary_bindings/src/layout.mkt) checks symbol and section
addresses against the bytes, the lazy resolver, all five import slots
and the [143-word push routine](boundary_bindings/src/pusher.mkt).
The [native image check](reservation_words/src/binding.mkt)
checks the seven code ranges, their digests, the destructor symbol
and overlaps with loader writes or embedded data. The
[decoder](reservation_words/src/instruction.mkt) and
[interpreter](reservation_words/src/machine.mkt) follow the first 25 bounded
instructions, `scratch`, `try_reserve_exact`, `finish_grow` and
`drop`. Execution ends at the entrance to word 25 or 270.

Lengths range over the full unsigned 64-bit domain. The interpreter
uses three contiguous intervals, zero, 1 through 65,534, and 65,535
through the maximum word. Each positive interval has one successful
path and one for each possible first null return. The empty case
requests no allocation. Each register and stack word is an affine
function of length represented by its values at the two endpoints.

* Requiring a fixed quotient by 2⁶⁴ for addition, subtraction and
  multiplication keeps the low word affine. At least one factor
  must be constant. Address calculations and bit tests require
  fixed operands.
* Unsigned comparisons must select a single branch throughout the
  interval. For example, a difference of −1 at one endpoint and
  +1 at the other can hide equality inside the interval.
  The model rejects a difference spanning zero when testing equality.
* The stack starts at a fixed aligned address. The import model
  returns distinct aligned pointers in fixed nonoverlapping slots,
  or zero at the selected allocation. All volatile X registers,
  flags and vector registers become unavailable except for the
  returned pointer. The active stack and saved registers survive.
  `_free` must receive the expected allocated pointer in order.
  No allocator, lazy binder or external stack use is executed.

### Reached instructions and results

| Function | Positions visited | Positions in scope |
| --- | ---: | ---: |
| Bounded caller prefix | 25 | 25 |
| `scratch` | 193 | 193 |
| `try_reserve_exact` | 31 | 34 |
| `finish_grow` | 41 | 86 |
| `drop` | 37 | 41 |

The 19 interval paths include 6,652 instruction steps, 88 allocation
requests and 56 releases. These are counts in the model. A positive
success uses 545 instructions through the branch, excluding the
external calls. It transfers the eight headers with the requested
capacities, distinct pointers and zero lengths. The empty case uses
90 instructions and retains aligned dangling pointers.

Each failure reaches `scratch` word 149 with exactly the preceding
successful allocations, the original saves, an unchanged ledger and
the failed alignment and size in Q0. Cleanup releases the prefix
and the caller reloads both error words and the all-ones sentinel.
The last field has no allocation on any failure, so these paths
cannot exercise the destructor's tail transfer. The earlier separate
mask tests exercise that transfer. Other unreached instructions
include growth of existing storage and the aligned allocation path.

**Stack space depends on the path.** The empty path uses 1,056
bytes below entry SP. Null returns on allocations one through four
reach 1,136 bytes. Reaching the fifth allocation requires 1,200
bytes, comprising the caller's 768, `scratch`'s 288, the out-of-line
reserve helper's 64 and `finish_grow`'s 80. The 1,088-byte depth
during failure cleanup excludes these earlier helper calls.
Allow additional space for external callees.

### Reproduction and limits

Use a Kamotsu built from the trusted current checkout.
Set `v` to the
extracted `7f2d9dfc-delta-lifetime` directory. The replay is a
companion to that frozen archive. Its sources follow the archive's
snapshot. Choose a new output file.

```sh
audit=formal/native/reconciliation
obs="$v/bridge/push/refill/boundary/observed"
sh "$audit/boundary_bindings/test.sh"
sh "$audit/reservation_words/test.sh"
bash "$audit/reservation_replay.sh" --observed "$obs" --controls \
  --output reservation.json
bash "$audit/reservation_replay.sh" --observed "$obs" --tests
```

Add `--fresh DIR` to the replay command to compare a second retained
relink. It
checks the same instruction ranges in both images and identical
allocation reports. Image hashes can differ outside those ranges.
The separate compiled probe uses variable widths. At equal
capacity, 32 failed reservations agree on attempts, release counts
and peak requested bytes. Seventeen successful reservations agree
on attempts and payload size. Three invalid widths are outside the
fixed-width entry point.

The [controls](reservation_words/changes.json) change 41 reached words
in the archived image and require the intended diagnostic for each.
The `--tests` run compares 127 concrete runs with the interval paths.
It separately checks 230 uniform comparisons and rejects 256 ambiguous
ones. The [report calculations](reservation_words/src/reports.mkt)
check instruction counts, stack depths, allocated bytes, per-word hits
and the correspondence with the variable-width observer.

The standalone `test.sh` needs only Kamotsu. It checks the coverage
table, all 19 trace hashes, the 127 concrete runs, all 41 edits and
the [52 observer cases](reservation_words/allocation.json). The
[word fixture](reservation_words/binding.json) reconstructs the caller
from the boundary and refill instruction checks. The callee lists come
from [AcquireImage](AcquireImage.lean), [AcquireGrow](AcquireGrow.lean)
and [LifetimeImage](LifetimeImage.lean). Both stub encodings and all
five function bodies match the pinned SHA-256 digests. The fixture uses
modeled loader metadata. Reading the Mach-O load commands, checking
lazy bindings and comparing separate relinks require the archive.

The smaller [assembly fixture](reservation_words/fixture.s) exercises
the decoder and eleven common edits on a relocated caller with short
replacement callees. The pinned replay rejects its instruction counts.

Ownership, pointer provenance and the allocator contract are
assumptions. A universal proof of the reservation code, the loaded
ISA and the physical producer loop remains open. There are no new
timings or source proof rules.

## Reservation proofs for the bounded caller

The [reservation replay](#reservation-from-entry-to-the-caller-branch)
uses fixed addresses. The proofs in this section let the allocator
supply arbitrary distinct aligned ranges satisfying [Contract](AcquireHeap.lean).
They replace two assumptions in the [destruction proof](#bounded-column-destruction).
The proofs derive the initial headers on success and the
acquired prefix, saved registers and error words on failure.

### Where reservation can stop

[AcquireImage](AcquireImage.lean) checks the 193 words of `scratch`
and the 34 words of `try_reserve_exact`. [AcquireGrow](AcquireGrow.lean)
checks the 86 words of `finish_grow`. The proofs reassemble the
instructions and interpret the relevant operations in a specialized
model. The [Makoto reader](acquire_words/src/literals.mkt) matches the literal lists,
including the successful copy, and their addresses to the linked
image. The instruction-by-instruction replay remains a separate check.

* **Empty input.** [AcquireImageInit](AcquireImageInit.lean) derives
  all 24 initial words from paired stores. Each length and capacity
  is zero. The unused pointer is 1 or 8 according to alignment.
  The final three capacity checks skip growth. [`skipped`](AcquireSuccess.lean)
  needs no allocator effect or allocated storage.
* **Positive input.** The requested capacity is the unsigned minimum
  of length and 65,535. For each fresh column the high product is
  zero, the request is at most 524,280 bytes, and the size and
  alignment guards select the ordinary allocation call.
  [AcquireGrowResult](AcquireGrowResult.lean) checks the 24-byte
  return record. Only the count column uses the separate 64-byte
  reserve helper. Its result starts 56 bytes below the `scratch`
  SP. The other results occupy offsets 200 through 223, between
  the headers and the first register save.
* **Null return.** [AcquireFailure](AcquireFailure.lean) derives
  the partial headers and the alignment and byte count from the
  first failed request. The remaining steps make no requests.
  [`refused`](AcquireReturn.lean) composes the earlier
  cleanup proof. The caller reloads both error limbs and the
  all-ones sentinel, selects word 270 and preserves the opening
  ledger. [`decline`](AcquireProgram.lean) excludes
  entry into the batch loop. It stops before the panic handler.
* **Success.** [AcquireCopy](AcquireCopy.lean) follows six pairs
  of vector loads and stores through the full 192-byte transfer.
  [AcquireOpening](AcquireOpening.lean) derives `Bridge.Opening`,
  including the cleared ledger and saved register bytes. The
  payload may contain arbitrary bytes. The vector lengths remain
  zero. [`retail`](AcquireProgram.lean) composes the
  million-row result with the return of all eight original pointers
  to the deallocator in order.

### Rebuilding the extension

Use the trusted local sources, Kamotsu built from this checkout and
Lean 4.30.0. The acquisition reader checks the pinned predecessor,
rebuilds from the local source tree in import order and feeds the
dependency reports and linked instruction digests to
[the Makoto report writer](acquire_words/src/qualified.mkt).
Set `v` to the extracted `7f2d9dfc-delta-lifetime` directory.
Use the [lifetime rebuild](#reproducing-the-destruction-checks)
to produce `fresh-proof` outside that archive. The extension
checks the SHA-256 digest of all 577 previously qualified files
before loading the compiled dependencies. The digest covers file
names and bytes, including dependency logs. The reader regenerates
the extension report and checks it against a separate digest from
the two matching builds before the mutation tests load any objects.

The standalone `acquire_words/test.sh` check reads the local Lean
sources as text and compares their word lists and addresses with the
seven pinned reservation ranges. It exercises the image and report
controls. The archive commands additionally check the actual linked
image, the lifetime proof inventory and the host's rebuild guards.
Use new output paths. For a second retained relink, change the `obs`
assignment below.

```sh
audit=formal/native/reconciliation
obs="$v/bridge/push/refill/boundary/observed"
sh "$audit/acquire_words/test.sh"
bash "$audit/acquire_verify.sh" --tests --lifetime "$v" --observed "$obs"
bash "$audit/acquire_verify.sh" --lifetime "$v" --base fresh-proof \
  --observed "$obs" --lean-bin "$LEAN_BIN" --output fresh-acquire --jobs 4
bash "$audit/lifetime_controls.sh" --stage acquire --lifetime "$v" --observed "$obs" \
  --rebuilt fresh-acquire --lean-bin "$LEAN_BIN" --jobs 3
```

Twenty new modules add 100 dependency reports. The combined build
has 208 modules, 838 reports and 638 files. The controls require 31
different Lean mutations to fail for the expected reasons. They
also reject eight word or address changes, four invalid build
setups, two changed reports and seven malformed dependency logs.
The frozen native certificate remains separate from this extension.

### Scope of the allocator model

Provide a 16-byte-aligned entry SP, at least 1,200 bytes of space
below it plus external stack use, and a valid writable output.
Keep the output separate from the frame and all original allocations
when applying the [post-cleanup footprint proof](LifetimeOutput.lean).
Each successful pointer is at least 16, properly aligned, fits with
a representable one-past address, and names a disjoint allocation
outside the 1,200-byte stack region. Only successful allocations
before the first null result need these guarantees.

The model takes allocator results by request ordinal and allows
memory changes outside the protected caller and `scratch` frames.
It assumes the loader, allocator, deallocator and helper calling
conventions. It does not derive pointer provenance or the complete
register and stack behavior of the nested helper calls. The physical
generator cache, receipt scratch, caller bookkeeping, panic and
unwinding, compiler correspondence and independent ISA semantics
remain open. There is no timing or deployment claim.

## Assumptions and open work

The checked model starts at the batch function with the Darwin ARM64
little-endian ABI. It assumes initialized, naturally aligned, stable,
nonwrapping ranges, a writable exclusive 96-byte totals record disjoint
from all inputs, eight readable 16-byte descriptors, and a private
frame below the aligned incoming stack pointer, 112 bytes in the original, payment and capacity versions
128 in the wrapping-only, grouped and count-first versions, and 144 in
the deferred version. The first seven
descriptor addresses arrive in x1 through x7 and the eighth at the
incoming stack pointer. On valid shapes the list models exactly those
eight columns in order. The result is x0 and the low byte of x1.
Padding, timing and transient processor state are unobserved.

The timed path assumes the observed Rust layouts of the closure capture,
column vectors and return tuple. The closure proof takes the input and
output pointers as premises. The [driver proof](#receipt-array-to-closure)
derives them from the stack pointer and final allocation addresses.
In this build each vector occupies 24 bytes,
with its data pointer at offset 8 and its length at offset 16. The closure,
adapter and batch routine together require 448 or 464 bytes of private
stack on the earlier success paths and 480 for deferred maintenance.
The deferred proof stops at transfer to the assertion handler. Extending
the verdict beyond that point requires a nonreturning handler. Neither
the tuple nor the vector layout is a portable Rust ABI. The output is
assumed writable and separate from the closure frame. Preservation of
other objects after a normal return applies only outside the output and
stack regions.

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
