# Native source proof tasks

An unlocked package without a proof profile uses the embedded Makoto arithmetic
witness checker. Checking, emitting code, building and running require complete
replay and an empty assumption ledger. An unsupported definition or unproved goal
stops a native build. A release records its selected profile and the evidence
needed for independent verification.

Packages using the Lean profile, `saniwa/0.1`, send any remaining goals to Lean
after native replay. For this profile, Lean checks the entire regenerated package
when the embedded checker cannot admit its definitions. The machine-code audits
in `formal/native` have their own Lean dependencies.

## Current native qualification

| Package or entry point | Result with Lean, Lake and Elan absent |
| --- | --- |
| New project and unlocked manifest without a profile | Native check, run, release, independent verification and locked rebuild are available through the installed ARM64 tools. |
| Seven acceptance fixtures | 317/317 source obligations. All seven releases passed separate verification and locked reproduction. Each deliberately incorrect source was refused. |
| Signed Norito libraries | 2,747/2,747 on `5d44e692` and 2,804/2,804 on `00df9543`. Both releases rejected changed proof bytes and false source contracts. |
| Signed Norito executable | 2,814/2,814 on `00df9543`. The locked rebuild reproduced the executable, Ofuda and lock. |
| Other shipped examples | `parallel-map` passed 89/89 and `scalar-text` passed 69/69, including independent replay and locked reproduction. |
| Pointwise mixing benchmarks | Fixed shift, 34/34 scalar and 39/39 paired. Runtime shift, 42/42 scalar and 47/47 paired. Ordinary compilation proves the four-round result for every output. |
| Typed Norito benchmarks | 2,838/2,838 String and 2,845/2,845 Receipt. |

The installed ARM64 build `fb0606f4…5bcb357` replayed all 317 obligations from the seven acceptance packages and all 2,804 obligations from signed Norito `00df9543`. Every obligation ID and status matched the frozen compiler run. All eight packages passed separate verification before and after locked rebuilds. Norito reproduced all 2,807 files, including its lock, with Ofuda digest `6d6ea8970e52d2c7d23ec1bee9370b7fedcb0671a566c5f3378000119cce92a9`. An earlier distribution build `4f81ace6…bd3e4d` also released a bare manifest with a nonempty assertion, independently verified it, reproduced it with `--locked` and rejected the reversed inequality. [Installed toolchain measurements](#installed-toolchain-measurement) · [Remaining source-soundness work](#remaining-source-soundness-work)

The four `parallel-map` unit tests and two spec examples exercise empty buffers,
replacement of existing words, the largest admissible input, and validation of
every mapped word. Run `kamotsu test --native --coverage` in a temporary package
copy. All six cases agreed with native execution and reached 25/28 executable
lines, including all 13 in `src/map.mkt`. The three remaining lines allocate the
65,535-word buffers and invoke the shared workload. The full-entry regression
executes those lines after static proof replay, with runtime contract reevaluation
disabled. It checks exit status zero and records 28/28 lines. The native regression
also executes the release-mode program and compares its output and status.
[Report reproduction](../README.md#unit-tests-and-line-coverage)

Frozen macOS ARM64 compiler build `e268d001…0917f84b` replayed all 89 obligations.
All 56 `map` module obligations retained their IDs and replayed after the entry
loop moved into `map_and_check`. The independently verified release reproduced
all 91 release files and the lock in a clean `--locked` rebuild. Removing one
addition reopened the map invariant. Reproduce with `kamotsu build --release
--native-proofs`, then `kamotsu verify target/release/parallel-map.ofuda
target/release/parallel-map`. Move the temporary package’s `target` directory
aside, run `kamotsu build --release --locked`, and repeat verification. The
historical 63-obligation measurements below predate the unit tests.

### Linux executable releases

Frozen compiler build `0a4ea268…7d7994b7` released all seven acceptance packages with
317/317 source obligations on each Linux target. The ARM64 run used an Ubuntu 26.04 VM
with Clang 21. The x86-64 run used Ubuntu 24.04 userspace with Clang 18 under QEMU.
Each executable ran, passed independent verification and reproduced its binary, Ofuda,
evidence and lock under a locked rebuild. Changed transfer executable bytes and an
Ofuda naming the other architecture were refused on both targets.

On either supported build host, run `cargo test --release --locked -p kamotsu --test native_proofs executable -- --ignored --test-threads=1`.
The Linux recipes establish S0 source-proof replay and native reproduction.
Functional refinement from Core to the final Linux machine code remains open for both targets.
[Build requirements](../README.md#trying-it) · [CI matrix](../.github/workflows/kamotsu-package-tests.yml)

### Windows executable releases

The Windows release gate covers x86-64 and ARM64. From a native Windows checkout
with LLVM installed, run `cargo build --release --locked -p kamotsu`, then
`python scripts/check-windows-release.py target/release/kamotsu.exe x86_64`
or the same command with `aarch64` on ARM64. A fresh Kamotsu process verifies each
Ofuda, and the gate rebuilds from the lock after moving the original build directory
aside. It compares the complete release tree and checks that a changed executable,
target triple or evidence object is refused.

Frozen compiler build `3ad43780…c77639e5` used Windows Clang and LLD 20.1.8 under
Wine. The seven packages replayed 317/317 obligations on each architecture. All
14 PE32+ executables matched the interpreter's output and exit status, passed separate
verification, and reproduced their executable, Ofuda, evidence and lock bytes. On
both targets, the verifier rejected changed executable bytes, a certificate naming
the other architecture and damaged evidence.

The native GitHub-hosted Windows jobs qualified commit `90a2dd1` on
[`windows-2025` x86-64](https://github.com/soramitsu/makoto/actions/runs/48050592845/job/147423002281)
and [`windows-11-arm` ARM64](https://github.com/soramitsu/makoto/actions/runs/48050592845/job/147423002991).
Each host passed the original seven-fixture gate with 317/317 obligations, including
locked reproduction and all three rejection checks. The receipts record compiler
builds `c76f03a9…8eb31cb1` (x86-64) and `5a9091b6…66e938c2` (ARM64).
To repeat both jobs, run `gh workflow run kamotsu-package-tests.yml --ref <branch>`
on a branch containing the Windows workflow.

#### Windows entry refinement

The [Windows audit](../formal/native/windows/README.md) checks the seven
acceptance examples and three additional packages per architecture. For
each, Lean loads the linked PE, decodes the instructions at reached addresses
and proves the unique stdout, stderr, exit status and sizes of any live
heap blocks at exit. The table counts the normal path with empty stdin,
including modeled Kernel32 calls.

| Package | Source obligations per target | x86-64 transitions | ARM64 transitions |
| --- | ---: | ---: | ---: |
| transfer | 28 | 1,010 | 920 |
| search | 53 | 1,214 | 1,032 |
| divrem | 42 | 1,130 | 907 |
| mask | 11 | 184 | 161 |
| codec | 52 | 261 | 223 |
| fill | 54 | 1,443 | 1,190 |
| ledger | 77 | 438 | 361 |
| octet | 1 | 50 | 47 |
| workspace | 9 | 299 | 288 |
| pair | 12 | 186 | 174 |
| **Total** | **339** | **6,215** | **5,303** |

Each target has 275 interpreter comparisons and 32 concrete entry and
fault cases checked in the kernel, plus all 256 first bytes of `octet`.
The [input extension theorem](../formal/native/windows/Entries.lean) proves
that appending events after a completed run preserves the result. This
gives the `octet` theorem for every finite input stream. The
[`pair` theorem](../formal/native/windows/PairExecution.lean) uses symbolic
execution of each linked PE for every single byte and all 65,536 byte
pairs. Together with the empty case and input extension it proves the
result for every finite byte stream. The exit status is the first byte
minus the second modulo 256, with missing bytes defaulting to 23 and 7.
`workspace` recurses over zeroed storage. `pair` keeps two allocations
live at once. All ten normal paths finish with no live allocations.
On failure of the second allocation, `pair` exits with status 1 and one
four-byte block still allocated when it calls `ExitProcess`.

The [read-event proofs](../formal/native/windows/ReadSchedules.lean) cover
every byte, EOF and all 32-bit errors at each reached read in `octet` and
`pair`. Errors 38 and 109 select the EOF fallback. Any other error exits
with status 1 after attempting the read diagnostic. These entry theorems
assume working stderr and successful allocations. Four additional kernel
controls check the first allocation failure and three cases with a failed,
stalled or truncated diagnostic. The separate diagnostic proofs below
also cover failures in combination.

The runtime cases include transient and permanent write failures, varying
write lengths, zero progress, clean EOF, two EOF error codes, read failures
and failed allocations. A transient failure can truncate the first line
of `mask` while its second line succeeds and it exits with status 0.
Successful ordered writes remain the source assumption `E-IO`.
Another 391 executable checks per target exercise every output prefix
and uniform short-write limit for all seven writers. A separate
[compiled-model test](../formal/native/windows/pair_sweep.py) compares all
65,793 inputs of length zero through two for `pair` against the
[proof-admitted Core interpreter](../crates/kamotsu/examples/windows_pair_audit.rs).
Both targets matched on every exit status. The 65,793-byte sequence has
SHA-256 `3939c501509adb7c121268d6fa0f5fe954397388d99b139f3fa12c2aa76df35e`.
The ten native `pair` samples include a three-byte stream. The kernel
also checks three `pair` fault cases in the entry report.

The [write schedule audit](../formal/native/windows/README.md#write-schedules)
checks all seven writers in the Lean kernel on each target. The
[indexed tables](../formal/native/windows/WriteIndexed.lean) cover 8,590
distinct frames and 45,011 responses per target. The
[closure proof](../formal/native/windows/WriteProof.lean)
gives the output, empty stderr, status 0 and no live blocks for any modeled
write schedule. A failed or stalled write discards the remainder of the
current linked `fwrite` chunk. Positive short writes retry the suffix.
With a positive global limit, positive per-call limits and no failure
budget, [the output equals the full Core stdout](../formal/native/windows/WriteSuccess.lean).
The compiler can combine adjacent source prints into one chunk.
For each of the seven writers a concrete kernel proof checks the
complete run with a one-byte limit, transient failure, zero progress,
a two-byte limit and recovery.

The [diagnostic audit](../formal/native/windows/README.md#diagnostic-writes)
checks six tables with 3,261 frames and 34,155 responses per target.
The generated `workspace_all`, `octet_all` and `pair_all` theorems combine
all modeled allocation and write settings with every valid event at each
reached read. A fatal first read requires no second input. For `pair`,
the [five cases](../formal/native/windows/PairCoverage.lean) cover normal
execution, failure at either read and failure at either allocation.
They use the same PE. The [stack proof](../formal/native/windows/PatchGraph.lean)
accounts for saved input values during retries and at all 279 terminal
frames. Even when a diagnostic write stalls or fails, the program exits
with status 1 and the specified live blocks. The proof gives the exact
prefix sent to stderr.

The [Core correspondence proofs](../formal/native/windows/README.md#correspondence-with-the-released-core)
cover all ten programs on each target. The driver compares canonical
`makotoc emit-core` bytes with each verified Ofuda. Each `*_release`
theorem binds the complete [Lean serialization](../formal/native/windows/CoreBytes.lean)
of a candidate JSON tree to those bytes. The
[byte and buffer decoder](../formal/native/windows/DecodeSource.lean)
and [writer decoder](../formal/native/windows/DecodeWriter.lean)
independently project the executable declarations. Lean checks equality
with the program evaluated by the corresponding `*_core` theorem.

For every finite byte stream, the [byte and buffer evaluator](../formal/native/windows/CoreSource.lean)
establishes the status, remaining input, read count and empty scratch heap.
The PE result holds on the complete event stream and on the shortest
sufficient prefix. This prefix contains one event for `octet`, two for
`pair` and none for `workspace`. An explicit EOF counts as an event.
No shorter prefix permits any completed PE observation. For the other
seven programs the [writer evaluator](../formal/native/windows/CoreWriter.lean)
derives the status and complete output. The failure observations describe
the linked runtime outside the normal Core assumptions.

The local measurement used two frozen copies of `69633f3` and Windows
Clang and LLD 20.1.8 at a temporary tool path. The ARM64 copy selected
the ARM64 recipe on the x86-64 host. Both builds (`1d558694…ecca5029`
and `bc513be1…b5c4b448`) passed fresh verification, locked reproduction
and all three release mutations. All ten x86-64 images ran natively.
The ARM64 images were cross-built. Repeating the checks with the same
frozen compilers and the ten packages from `58a27ef` reproduced all 60
exported files byte for byte. The ten-fixture native ARM64 run and hosted
attestation check await CI. The older seven-fixture hosted results above
are separate.

The [comparison](../formal/native/windows/compare_targets.py) checks
648 Lean source files per target, including 68 entry modules, 309 stdout
modules and 271 diagnostic modules. It reconstructs the generated proofs
from each archived Core, the PE literals and the frame and successor
witnesses. It checks response totals, proof ranges, control paths and all
reported observations. With both exports supplied, the comparison rechecks
the release records. Local controls changed each of the four identities
for every package and target. All 80 substitutions were rejected.

On both targets Lean rejected replacing the second allocation failure proof
with the first in `PairAll.lean`. A separate negative check changed one
integer literal in each Core entry. All 20 changes failed the original
digest check. After recomputing the test digests, Lean rejected all 20
changed programs against the original PE observations.

For the independent decoder check, change the first integer literal in
the entry body of each of the ten candidate JSON trees. Keep the original
byte literal and projected program. Lean rejected all ten serialization
equalities and all ten executable-program equalities. These checks use the
Core shared by both targets. CI builds the proofs from fresh directories.

To reproduce, append `--proof-inputs target/windows-inputs/x86_64` to the release
gate command on x86-64. Use `target/windows-inputs/aarch64` on ARM64. On the audit host build
`cargo build --locked -p kamotsu -p makotoc --bin kamotsu --bin makotoc --example windows_pair_audit`,
put the pinned Lean tools on PATH, then
run `python3 -B formal/native/windows/refine.py x86_64 --unsigned --mutations --kamotsu target/debug/kamotsu --inputs target/windows-inputs/x86_64 --output target/windows-proofs/x86_64`
on a trusted local export. For the input sweep run
`python3 -B formal/native/windows/pair_sweep.py x86_64 target/windows-inputs/x86_64/pair.exe --core-runner target/debug/examples/windows_pair_audit --statuses target/windows-proofs/x86_64/pair.status --report target/windows-proofs/x86_64/results.json`.
For the stdout and diagnostic tables run
`python3 -B formal/native/windows/write_schedules.py x86_64 --inputs target/windows-inputs/x86_64 --report target/windows-proofs/x86_64/results.json --output target/windows-proofs/x86_64/writes`
and
`python3 -B formal/native/windows/diagnostic_schedules.py x86_64 --inputs target/windows-inputs/x86_64 --report target/windows-proofs/x86_64/results.json --output target/windows-proofs/x86_64/diagnostics`.
Repeat all four commands replacing `x86_64` with `aarch64`.
Run `python3 -B formal/native/windows/compare_targets.py target/windows-proofs --inputs target/windows-inputs --unsigned`
to compare all ten Core identities and observations and check the archived
sources, theorem inventories and release digests for both sets of tables.
Compare the two complete status sequences with
`cmp target/windows-proofs/x86_64/pair.status target/windows-proofs/aarch64/pair.status`.
[Hosted verification](../formal/native/windows/README.md#authenticate-a-hosted-run)
checks an attested manifest on the trusted branch. The workflow archives
all Lean sources and per-image digests.

The kernel checks the bounded runs and `leanchecker` replays the resulting
proofs. The source verifier, Lean encoder and decoders, fragment semantics,
audit driver, ISA and OS models and Lean kernel remain trusted. The Ofuda stays
at S0. The first open proof families are proving agreement with the
full Core semantics, proving general compiler refinement and extending the
ISA and import coverage beyond the ten linked programs. The CPU, loader
and OS contracts still need independent qualification.
[Build requirements](../README.md#build-from-source) · [CI matrix](../.github/workflows/kamotsu-package-tests.yml)

## Handoff checklist

- [x] Require compiler proof replay before ordinary check, emission, build, run and test. Verify all seven acceptance packages with Lean hidden and reject false contracts, unsafe operations, unproven dependencies and unused assumptions before execution or publication.
- [x] Implement native proof production, independent replay, locked releases and profile selection for new packages.
- [x] Reject a changed witness even after recomputing its digest. Enforce the package policy, artifact digest, and executable reproduction in the native verification path.
- [x] Check arithmetic, fixed-width operations, sequence reads and updates, scoped quantifiers, option contracts and signed division against positive and negative cases.
- [x] Admit the recursive unsigned list sum only after checking its actual domain, body, arguments, default, and decreasing measure. Exercise mutations to each condition.
- [x] Qualify every acceptance package through a Lean-free release, independent verification, locked rebuild and its deliberate source mutation.
- [x] Smoke-test the locally packaged ARM64 macOS installer in a fresh home. Create and certify the starter, then independently replay all 28 transfer obligations using the installed binary with Lean, Lake and elan absent.
- [x] Check guarded integer countdowns in both validated Core and the regenerated declaration, including the right-hand side of each local binding. This admits 16 of the 26 recursive definitions in the Norito source closure.
- [x] Extend recursion checks to interval measures such as `end - start`. Six pinned declarations use this form, including `sha2::zeroed`. Check every path and the actual integer-to-natural termination measure.
- [x] Cover the other four recursion cases. Resolve the scoped decrement alias in `frame::word`, establish strict decrease for the division by 128 in `payload::groups` and `payload::var_bytes`, and verify the list-length measure in `literal::crc`.
- [x] Replay every obligation on both immutable Norito revisions. The signed package passed 2,747/2,747 and the earlier catalogue pin passed 2,791/2,791 with Lean and elan outside the tool search path.
- [x] Pass full policy checks, release, separate replay and locked reproduction on both signed Norito revisions (2,747 and 2,804 obligations). Reject the modified witness, incorrect frame alignment and wrong text write destination.
- [x] Compare all nine native releases with separately verified Lean releases. All 5,868 original propositions matched in order, and every reference witness was a Saniwa proof term. Both revisions and the seven fixtures had empty assumption ledgers. [Paired verification](../formal/lean/audit/NativeProof/cross_profile.py)
- [ ] Independently establish soundness of the trusted goal translation, recursive schemas, witness kernel and its interpreter against the source logic. [Independent audit and remaining correspondence proofs](native-proof-soundness.md)
  - [x] Connect ordered declarations and raw mixed scalar inputs to sparse matrices, exact witness weights and the fixed interpreter call. Check both acceptance and rejection through an installed compiler.
  - [x] Check the shared term-count and depth limits for complete mixed visits, including the equality-premise path. Exercise compound hypotheses that retain state from an omitted suffix.
  - [x] Match reachable scalar countdown arguments to the original operands and prove descent for positive constant subtraction and division by at least two.
  - [x] Consume every pruned cut in order, check the weighted matrices and transfer the prepared claim back to the original for matched scalar renaming and hypothesis selection.
  - [x] Recompute each released goal and evidence digest and the complete ordered native replay base from the production statement inventory. Check every object across the seven acceptance packages and both signed Norito releases.
  - [x] Check four SHA byte-offset assertions and two payload quotient assertions against each signed Norito release. The quotient proofs use the declared variable and the selected nonnegative premise from the original statement.
  - [x] Check the domain, return equations and unique interpretation of `payload::groups` for all integers against both signed releases. Changing the divisor to one, the recursive increment to two, or the default to one fails the audit.
  - [x] Match all closed contextual examples to the signed definitions, raw receipt bytes and concrete reader. This covers 217 examples on `5d44e692` and 220 on `00df9543`. Each original proposition passed standalone Lean kernel replay. Changing the writer definition, statement, expected ID, or evidence failed the corresponding check.
  - [x] Check all 16 failed-writer postconditions in each signed revision against the original branch test, writer and output buffer. Both revisions reject using the live-writer path to justify the failed-writer conclusion.
  - [x] Check 80 fixed-length and 16 minimum-length index claims against each signed release, including the selected source conjunct, exact array binder, literal index, canonical receipt and actual kernel result. All 576 wrong-array, endpoint and changed-byte controls failed.
  - [ ] Extend raw source correspondence to the remaining direct Ukehi constructors and failure paths. Compose the source implications for the contextual, bounds, list and other selectors exercised by signed Norito.
  - [x] Check every emitted recursive declaration, total return equation and actual call site on both signed revisions. All 26 declarations and 27 calls on `5d44e692`, and all 27 declarations and 28 calls on `00df9543`, passed. Each call proves the entire callee domain and strict descent. The newer revision adds `frame::continued`.
  - [x] Connect the return equation, domain, measure and recursive operand of `frame::word` to the authenticated Core on both pins. The scoped `last = count - 1` also supplies the byte index and shift count. Mutations to the domain, argument, rank and result produce counterexamples, and a dangling binder is refused.
  - [x] Reconstruct every recursive body, domain, measure, default and reached call from the signed Core. The earlier revision passed all 26 function equations and 27 guarded calls, and the newer one passed all 27 equations and 28 calls. Both reject substitutions of wrong slots, fields, widths, operands or results.
  - [x] Derive each nonrecursive specification function’s return equation from its signed Core and check it against the emitted definition, for every input. The older pin passed all 57 and the newer pin all 59, including all 12 nonrecursive dependencies of the recursive routines on each pin. Changed UTF-8, hash-width and payload-layout returns produce counterexamples. [Source and command](../formal/lean/audit/NativeProof/nonrecursive_core.py)
  - [ ] Prove that arbitrary future declarations admitted by each recursive schema preserve the resolved Core interpretation and the source meaning of their callees. The signed Core corpus is complete. [Core projection and release commands](../formal/lean/audit/NativeProof/recursive_core.py)
  - [x] Derive an assertion from the compiled guarded branch for all signed 32-bit inputs. Check the reached loop state, invariant, arithmetic safety, decrease and exit assertion for every unsigned 32-bit input in the scalar countdown fixture.
  - [x] Prove Ukehi’s conjunction, disjunction, guarded implication and guarded universal builders preserve their source conditions for arbitrary lists, atoms and bound values, including erasure of syntactic `True`. The audit detects five changed compiler rules. [Source and commands](../formal/lean/audit/NativeProof/goal_connectives.py)
  - [x] Prove that Ukehi’s implicit type condition describes the intended values at arbitrary nesting of arrays, slices, sequences, options, refinements and records. The proof covers all nine machine integer types, the distinct slice limits, and empty aggregates. It assumes resolved field projections, carrier types and refinement meanings. [Implicit domains](../formal/lean/audit/NativeProof/WellFormedDomain.lean)
  - [ ] Establish source-to-Core and source-to-Ukehi preservation for arbitrary programs, including statement and loop facts and the complete assumption inventory.
  - [x] Decode the raw certificate bytes into typed fields with an independent bounded reader. Check the inverse names for all 50 selectors and compare both readers on 110 controls and all 5,868 archived certificates.
  - [x] Prove the complete byte-to-certificate round trip and uniqueness for every encodable certificate with SHA-256-width digests. An accepted replay through any decoder also succeeds through the concrete reader with the same typed certificate and original goal.
  - [x] Reconstruct all 5,868 canonical statements from original ordered syntax, including binder identities and preferred spellings. Compare the resulting goal digests, complete replay base and witness identities with each release.
  - [x] Check the compiled canonical string writer on all 1,112,064 Unicode scalars. Lift that complete alphabet to arbitrary strings and pre-existing output buffers. Changing case in a control escape, the tab escape or the last escaped code point is detected.
  - [x] Prove that any nonempty suffix changes an accepted canonical certificate into rejected evidence. Check the append case even when the suffix is a second valid object or malformed UTF-8. Prove canonical member order for any enumeration of the certificate’s keys, including all eight combinations of optional fields.
  - [x] Match the independent printer to the extracted Rust carrier and operator rules for every nested carrier and all 15 infix operators. Five changed compiler rules break the correspondence proof.
  - [x] Prove that writing the typed certificate fields in sorted UTF-8 key order, formatting its signed integers, and enforcing the output size cap gives exactly the canonical encoding, including every refusal. The concrete byte reader recovers every encodable certificate with properly sized digests.
  - [x] Prove the outer Rust statement layout for arbitrary lists of premises and binders, including call order and printing errors. The source extractor, independent kernel, 11 altered rules and two discarded-error controls all passed. [Outer statement theorem](../formal/lean/audit/NativeProof/StatementFrame.lean)
  - [x] Connect the full derived serde certificate to the canonical byte writer for any typed witness, output size, field order and integer payload. Check the actual expanded serializer, 21 build cases and 12 mutations. [Serde correspondence](../formal/lean/audit/NativeProof/SerdeCertificate.lean)
  - [ ] Establish correspondence of the remaining Rust term-printing, selector dispatch and interpreter code with their models, including the compiled runtime. The serde schema, canonical byte writer, independent decoder, statement frame and carrier rules have independent proofs.
- [x] Run the scalar and paired-input pointwise mixing benchmarks through `--prove-result` with the native checker. The two public runs checked 34/34 and 39/39 goals and compared 65,535 output words with Rust. Changing the last multiplier, input index or loop increment reopened the prefix obligation in both variants. [Runner and commands](../examples/norito/benchmark/README.md)
- [x] Parallelize an ordinary checked map with a loop-invariant shift count. With `--runtime-shift --prove-result`, the compiler discharged 42 scalar and 47 paired obligations. Removing the shift precondition or changing the last shift blocks C emission. The benchmark covers all 64 legal counts. Removing a guard, swapping two capture slots or narrowing a mask in the emitted C fails the separate guard audit. [Benchmark and timings](../examples/norito/benchmark/README.md#single-core-and-automatic-parallel-execution) · [Guard proof and compiled controls](../formal/lean/audit/parallel_shift_guards.py)
- [x] Qualify both public typed Norito benchmarks. The installed `makoto-linear/3` compiler replayed the String and Receipt packages, emitted release C and rejected both false postconditions. Earlier checked and release runs on signed Norito `00df9543`, SHA-2 `cd075577` and SIMD UTF-8 `09845600` replayed all 2,838 String obligations and all 2,845 Receipt obligations with an absent Elan home. Returning 1 on a failed String write and returning 1 for an empty prepared Receipt batch each left the changed postcondition open. The historical `cf2f34d6` String runner reproduced its archived executable, SHA-256 `5608736b3e351b362fde0dac316b3a5bd5a7648d5f92d7faebdada26df708e4d`. [String benchmark](../examples/norito/benchmark/typed.md) · [Receipt benchmark](../examples/norito/benchmark/typed_batch.md)
- [x] Inventory the separate ARM64 qualification proofs and their use of Lean. The [qualification inventory](arm64-qualification-inventory.md) identifies the per-entry, whole-image, release and benchmark checkers and their retained evidence.

### Remaining source-soundness work

The package release and installer gates are complete. The open assurance item concerns arbitrary source goals. The independent audit describes each proved statement and the assumptions it still needs. [Audit and reproduction commands](native-proof-soundness.md#open-correspondence-obligations)

The Boolean traversal proof connects literals, negation, conjunction, disjunction, equivalence and implication over existing inputs to certificate replay. The compiled comparison checks every graph node and result index from 16 calls to the production term lowerer and distinguishes six compiler mutations. Two changes affect node allocation order while preserving the truth value. From `formal/lean`, run `bash audit/NativeProof/check.sh` for the full audit, or `python3 -B audit/NativeProof/boolean_traversal.py --mutations` with the audit modules built. Composing the traversal with production binder allocation, arithmetic leaves and partially lowered premises for arbitrary terms remains open. [Traversal proof](../formal/lean/audit/NativeProof/BooleanTraversal.lean) · [Compiled comparison](../formal/lean/audit/NativeProof/boolean_traversal.py)

| Area | Starting point for the next change |
| --- | --- |
| Regenerated source goals | Draft collection, duplicate refusal and statement inputs pass the independent [goal inventory proof](../formal/lean/audit/NativeProof/GoalInventory.lean). Assertion snapshots and guarded joins have a [branch proof](../formal/lean/audit/NativeProof/BranchGoal.lean). The [loop proof](../formal/lean/audit/NativeProof/LoopGoal.lean) checks clause order, both guards and ranking. Connect statement evaluation, binder types, definitions and the facts used at a loop cut to source semantics. Test changes against an original goal and a deliberately false one. [Ukehi](../crates/ukehi/src/enumerate.rs) |
| Translation rules | The [scheduler theorem](../formal/lean/audit/NativeProof/SchedulerStorage.lean) connects root polarity, allocation, worklist execution and the arithmetic witness check. Connect its graph atoms and binder encounters to the actual typed Ukehi input, then prove the remaining selectors’ source implications. The paired `00df9543` native release `88e0355b…993b79e` used 43 top-level selectors. It chose `direct` for 1,185 witnesses, `contextual` for 444, and `bounds` for 368. The Ofuda and evidence objects identify the exact goal and rule. [Rule dispatch](../crates/kamotsu/src/native_proof/mod.rs) |
| Recursive declarations | The checker reads the original argument and ordered keys at a reached call and proves a decreasing scalar measure for `n - c` and `n / d` when the observed guards supply the required lower bound. The compiled fixture covers two calls, both branches, and seven refusals. The signed Core audit proves the return equations, original path conditions and strict descent for every signed site, including aliases, intervals and list prefixes. Generalize the typed Core projection and the interpretation of nonrecursive callees to arbitrary admitted declarations. Run `python3 -B formal/lean/audit/NativeProof/countdown_occurrences.py`. [Argument theorem](../formal/lean/audit/NativeProof/CountdownArguments.lean) · [Emitted operands](../formal/lean/audit/NativeProof/CountdownOccurrenceObserved.lean) |
| Runtime correspondence | Keep the exact Core digest, typed decoder, host adapter and interpreter proofs in agreement. The optional audit exercises both successful execution and refusals. [Kernel audit](../formal/lean/audit/NativeProof/core_witness.py) |

For the direct translation rule, begin at `Lowering::term` in [lower.rs](../crates/kamotsu/src/native_proof/lower.rs). The logical visitor now derives its ordered node requests from raw Boolean syntax. The arithmetic leaf proof takes a finite signed row through normalization and insertion. The composed theorem starts with an empty graph, visits the claim and premises and uses the fixed Makoto checker’s accepted matrices to establish the original logical formula for every assignment. It covers a supplied table of affine tests, successfully translated premises and a permutation of all dense input columns. The installed compiler released and independently verified `x >= 0` implying `2*x + 1 >= 0`. Changing `+ 1` to `- 1` reopened `main::affine#s2.assert.1`. [Raw formula to kernel acceptance](../formal/lean/audit/NativeProof/RawAffineGoal.lean) · [Positive and negative matrices](../formal/lean/audit/NativeProof/DirectAffineCases.lean)

For variables and nested lets, the visitor now derives its binder reads from the term, including reads retained after an unsupported body. Starting with empty storage, two scoped integer operands produce their own rows and declaration-order columns. Replay through the four compiled checker functions proves a sibling-let equality for all integer assignments. Changing its right operand yields two counterexample branches. Each admits a concrete assignment, and every candidate weight vector fails on each branch. Scoped proposition premises also feed the scheduler directly. An unsupported premise can allocate a list-length fact before it is omitted. An invalid premise stops the run. [Scoped equality](../formal/lean/audit/NativeProof/ScopedEquality.lean) · [Positive and negative replay](../formal/lean/audit/NativeProof/ScopedEqualityCases.lean) · [Premise traversal](../formal/lean/audit/NativeProof/ScopedPremises.lean)

The compiled Rust and Lean comparison matched 36 calls in 16 scenarios and three complete goal translations. It distinguished 11 changed implementations. Four additional renderer controls distinguish ordinary substitution from explicit recursive lets. With the static modules built, run `python3 -B formal/lean/audit/NativeProof/direct_let.py --mutations` and `python3 -B formal/lean/audit/NativeProof/scoped_render.py --mutations`.

The stock compiler checked, built and ran three packages with Lean absent. The nested Boolean/arithmetic and guarded two-input packages each proved one assertion. The recursive package with a shadowed binding proved termination and its assertion. For each package a false edit stopped ordinary checking, building, execution and C emission at the changed assertion. Neither false edit produced a debug executable. Both valid releases passed separate verification and reproduced byte-for-byte under a locked rebuild. Run `python3 -B formal/lean/audit/NativeProof/scoped_package.py --kamotsu /path/to/bin/kamotsu --makotoc /path/to/bin/makotoc`.

A partially supported conjunction can allocate rows for its arithmetic left operand and a length gate while visiting its right operand. The checked visitor keeps those effects when a scoped suffix reports an unsupported term, and stops on an invalid suffix. Ten production comparisons checked the exact root, graph, cache, columns and length facts. The general case still needs a source-directed model for a failure inside either arbitrary operand and for nested sequence operations. [Compound premises](../formal/lean/audit/NativeProof/MixedPartial.lean) · [Production comparison](../formal/lean/audit/NativeProof/mixed_partial_cases.py)

The product comparison proof derives a concrete early exit from the two factors' coefficient rows. A nonlinear product omits its enclosing premise, retains the columns visited for both factors, and skips the comparison's right operand. The receipt theorem establishes the original claim for all typed inputs satisfying the original premises. In a source package with `x*y >= z` and `x >= 0`, ordinary compilation proved `x+1 >= 1`. Removing the second premise left a counterexample at `x = -1, y = z = 0`, and stopped checking, building and execution. The valid package also passed separate verification and reproduced its locked release. [Byte-to-source proof](../formal/lean/audit/NativeProof/MixedProductSource.lean) · [Compiler regression](../crates/makotoc/tests/cli.rs)

The direct mixed scalar audit now starts with the ordered binder declarations and raw Ukehi terms. It checks duplicate IDs, declaration and premise counts, carrier agreement and lexical scope. The source visitor builds its own rows, graph, roots and sparse matrices. For every admitted assignment, replay of all matrices establishes the original claim under its original premises. Run the comparisons below from `formal/lean` after building the static audit modules. [Declaration-to-replay proof](../formal/lean/audit/NativeProof/MixedSourceGoal.lean) · [Exact raw input and refusal controls](../formal/lean/audit/NativeProof/MixedParserCases.lean)

| Reproduction command | What it checks |
| --- | --- |
| `lake env python3 -B audit/NativeProof/mixed_declarations.py --mutations` | Declaration order, duplicate IDs, all carrier branches, and the 4,096-declaration and 128-premise boundaries. |
| `lake env python3 -B audit/NativeProof/mixed_integer.py` | 24 integer expressions and seven altered Rust implementations. |
| `lake env python3 -B audit/NativeProof/mixed_compare.py --mutations --cases` | All six relations, 72 comparison cases including 28 overflow refusals, and four changed rules. |
| `lake env python3 -B audit/NativeProof/mixed_scalar_cases.py` | 40 successful mixed terms matched on sort, root ID, every node and physical column. Seventeen malformed or unsupported terms were refused. |
| `lake env python3 -B audit/NativeProof/mixed_visit_limits.py` | Eight real goal traversals with a shared counter. 4,096 visits at depths up to 128 are permitted. Visit 4,097 and depth 129 are refused. |
| `lake env python3 -B audit/NativeProof/mixed_partial_cases.py` | Ten compound-premise visits including retained list facts, eager traversal under false and refusal of an invalid suffix. |
| `lake env python3 -B audit/NativeProof/scoped_visits.py --mutations` | The exact state and counter at the first refused visit, including limits reached after a premise is omitted. The observer compares 66 term calls and ten whole-goal search and replay pairs. |
| `lake env python3 -B audit/NativeProof/sparse_goal.py --mutations` | Exact matrices, witness verdicts and traversal limits for mixed goals, including six product cases, four nonlinear-product limit cases and nine altered implementations. |
| `python3 -B audit/NativeProof/mixed_receipt.py` on an ARM64 Mac | Ordinary compilation accepts the affine, guarded and product assertions and rejects their false edits. Independent replay connects the 263-, 263- and 270-byte release witnesses to the original assertions for every admitted assignment. |
| `python3 -B audit/NativeProof/branch_execution.py` | For the guarded fixture, derive the range and branch premises from its compiled Core. Check both arms, operand order and asserted constant against the released certificate and the reference interpreter. |
| `python3 -B audit/NativeProof/loop_execution.py` | Check the five released countdown obligations, every reachable scalar loop state and its exit assertion for every `u32` input. The guard and assertion mutations fail compilation. |
| `python3 -B audit/NativeProof/bounds_receipt.py` | Relate a released remainder bound to the original integer assertion. Check its canonical evidence and the concrete counterexample to `(x as int) % 7 < 6` at `x = -1`. |
| `lake env python3 -B audit/NativeProof/pruned_receipt.py` | Compiles the production abstraction, cut replay and witness search. Compares both sets of declarations, claim and hypotheses, exact branch rows for cuts `[1]` and `[2,3]`, and refusal of altered source, weights and cuts. |

With Lean, Lake and Elan absent, the installed compiler checked `main::compare#s1.assert.1` in an unlocked, profile-free package. Its assertion was `ordered ==> 2*(x as int) - 2*(y as int) + 1 >= 0`, with `ordered = x >= y`. The release carried one witness and an empty assumption ledger. Verification and a locked rebuild in a second directory reproduced the executable, evidence, certificate and lock. Substituting `- 1` for `+ 1` reopened the assertion at `x = y = 7`.

The identity audit regenerates the original statement at every obligation, computes its goal digest and the package-wide replay base, and checks each evidence object against that position and identity. It matched 317 acceptance obligations and both signed Norito inventories of 2,747 and 2,804 obligations. Run `python3 -B formal/lean/audit/NativeProof/receipt_identity.py --package PATH --ofuda FILE` on a verified native release. Duplicate or reordered goals, changed definitions, mismatched evidence and altered bytes are covered by seven refusal controls. [Byte framing and positional theorem](../formal/lean/audit/NativeProof/ReceiptIdentity.lean) · [Release audit](../formal/lean/audit/NativeProof/receipt_identity.py)

To check the production statement printer from raw syntax, run `python3 -B formal/lean/audit/NativeProof/statement_syntax.py --package PATH --ofuda FILE`. The independent model shares the declaration-wide counter across the claim and all premises. It checks every emitted binder name as well as the exact UTF-8 statement and the regenerated receipt identities. [Executable printer](../formal/lean/audit/NativeProof/StatementPrinter.lean) · [Release comparison](../formal/lean/audit/NativeProof/statement_syntax.py)

Run `bash formal/lean/audit/NativeProof/check.sh` from the checkout to reproduce the formal and compiled checks. For the production translator regressions alone, run `cargo test --locked --offline -p kamotsu --lib native_proof::lower::tests`.

### Signed Norito qualification

These checks take the original package and its matching Ofuda. The SHA audit covers two assertions each for SHA-256 and SHA-512 output bytes. The quotient audit covers `payload::groups` and `payload::var_bytes`. Together they check 12 archived certificates over the two signed revisions. The recursive audits check the raw `payload::groups` operands and every typed emitted declaration. Add `--inventory FILE` to `recursive_domains.py` to save the result for each declaration and call.

```sh
python3 -B formal/lean/audit/NativeProof/contextual_receipt.py --package "$pkg" --ofuda "$ofuda"
python3 -B formal/lean/audit/NativeProof/contextual_closed.py --package "$pkg" --ofuda "$ofuda"
python3 -B formal/lean/audit/NativeProof/scoped_word.py --package "$pkg" --archive "$ofuda"
python3 -B formal/lean/audit/NativeProof/quotient_core.py --package "$pkg" --archive "$ofuda"
python3 -B formal/lean/audit/NativeProof/length_bounds.py --package "$pkg" --ofuda "$ofuda"
python3 -B formal/lean/audit/NativeProof/signed_bounds.py --package "$pkg" --ofuda "$ofuda"
python3 -B formal/lean/audit/NativeProof/raw_bound_facts.py --package "$pkg" --ofuda "$ofuda"
python3 -B formal/lean/audit/NativeProof/countdown_domain.py --package "$pkg" --archive "$ofuda"
python3 -B formal/lean/audit/NativeProof/recursive_domains.py --package "$pkg" --archive "$ofuda"
python3 -B formal/lean/audit/NativeProof/recursive_core.py --package "$pkg" --archive "$ofuda"
python3 -B formal/lean/audit/NativeProof/nonrecursive_core.py --package "$pkg" --archive "$ofuda"
```

Frozen ARM64 compiler build `95368c4d18528cd5e6085aec9d8bc33362ab8ed26987bf18cff870d37e982082` passed 178 native proof unit tests, 13 ordinary release tests and both opt-in signed release tests. Its executable SHA-256 was `e1442e8f5621ae304b20710cd9a4bcdceedbe67510a3ed9992bc8ea69507091a`. The seven acceptance packages replayed all 317 obligations. Across all nine releases, every source obligation ID, class, span, digest, dependency and status matched build `4f81ace6`. The selector, steps and weights also matched for each of the 5,868 witnesses after removing the build-specific base digest. Both signed packages had empty assumption ledgers, passed independent verification, reproduced their witnesses under a locked rebuild and rejected the changed evidence and source contracts. Lean, Lake and elan were absent from the native commands’ search path.

| Signed revision | Proved | Ofuda SHA-256 for build `95368c4d` |
| --- | ---: | --- |
| `5d44e692` | 2,747/2,747 | `1294baf1c47c37df3dbc3af1cb9a93446bd6eddb3cc89d5dc56f85bead9c1f2a` |
| `00df9543` | 2,804/2,804 | `4daeb9c160a5bdd8eb490e019d9c20ed3d653ce53f95ecd5690876f54546bf5a` |

Frozen Kamotsu `f6f46672…989d9201` passed both signed regressions after the checked-mode scheduling change. Each revision passed independent verification before and after its locked rebuild with an empty assumption ledger. The checker rejected rehashed false evidence and both changed source contracts in each case. The seven acceptance fixtures replayed 317/317. All 2,804 ordered obligation IDs and replay statuses on `00df9543` matched the preceding coverage report.

| Signed revision | Replayed obligations | Ofuda SHA-256 for this build |
| --- | ---: | --- |
| `5d44e692` | 2,747 | `6aafc185302a21d41b403cdfdc541c9e0177a6c81c7ac5977f2c06fa2fa822f9` |
| `00df9543` | 2,804 | `58287b87c5fa9873263eed479153fb8e7037737f2ad9c4c9ad71630f2d8619cd` |

Reproduce the signed runs with `cargo test --release --locked --offline -p kamotsu --test native_proofs signed_norito -- --ignored`. Run `cargo test --release --locked --offline -p kamotsu --test parallel_loops` for scheduling and scalar fallback, and `cargo test --release --locked --offline -p makotoc --test cli` for ordinary compiler admission.

The ARM64 installer build `4f81ace6…bd3e4d` and the pinned Lean verifier independently accepted all 2,804 ordered source obligations on signed Norito `00df9543`. Both assumption ledgers were empty. The native Ofuda digest was `88e0355b3998e22c79c547d50e8a0b99e6a71f6853a74e5c6a79863df993b79e` and the matching Lean Ofuda digest was `08677d7e6a39a90cc4bf2330c2dd956f2c716e3044ac12b1fe38536bab053161`.

On `5d44e692`, native Ofuda `9f58958af28be66f650463c6b7e7d3e9cd8c1b11ec7fcbd5335cc9db7ed3295d` and Saniwa Ofuda `9341e1620f45a7620ee7aa16d1ee35eb20c929c933f678f11d94761a6f098d1b` agreed on every original statement, class, span, dependency and status. A clean second Saniwa build reproduced the Ofuda and all 2,747 proof objects byte for byte. The two archives supplied 2,744 candidate proof terms. Saniwa checked those against the regenerated statements and produced the last three using the original tactics. With the seven acceptance packages, all 5,868 reference objects contained Lean proof terms. The native receipts exercised 42 top-level selectors on `5d44e692`, 43 on `00df9543`, and 43 across all nine packages. These counts describe the published corpus. The four general correspondence tasks remain in the checklist above.

For the older revision, supply the original three package exports, both archived Saniwa releases with their adjacent evidence directories, and a fresh cache path to the helper. Use the frozen `4f81ace6` compiler and its own `formal/lean` sources. The paired check verifies each bundle and writes an entry for every obligation. [Candidate preparation](../formal/lean/audit/NativeProof/historical_lean_candidates.py) · [Paired verifier and controls](../formal/lean/audit/NativeProof/cross_profile.py)

```sh
python3 -B formal/lean/audit/NativeProof/historical_lean_candidates.py \
  --native "$native_ofuda" --old "$historical_lean_ofuda" --recent "$updated_lean_ofuda" \
  --packages "$packages" --lean-sources "$frozen/formal/lean" --cache "$fresh_cache"
KAMOTSU_EVIDENCE_CACHE="$fresh_cache" "$kamotsu" --package "$packages/norito" build --release --lean-proofs
python3 -B formal/lean/audit/NativeProof/cross_profile.py --package "$packages/norito" \
  --native "$kamotsu" "$native_ofuda" --reference "$kamotsu" "$packages/norito/target/release/norito.ofuda" \
  --selector-report "$report" --mutations
```

Build `f1fc2907…2f955` checked the signed-revision example under `makoto-linear/3`, released and independently verified all 2,814 obligations, reproduced its locked binary, certificate and lock, and printed `Decoded 10 UTF-8 bytes from a 51-byte Norito frame.` All 2,814 original propositions matched the separately checked Lean certificate from the same source. The same native build released, independently verified and reproduced the shipped `parallel-map` (63 goals) and `scalar-text` (69 goals) packages with the Lean tools hidden.

Signed Norito `00df9543`, with SHA-2 `cd075577` and SIMD UTF-8 `09845600`, passed all 2,804 source obligations across 409 source files. Independent Lean-profile and native-profile verification regenerated identical Core and source goals with an empty assumption ledger. The frozen native compiler (`3b226f23…b2495b`, Kamotsu) reproduced all 2,807 files in its locked release. The released library Core is `sha256:f578fa16548253868a9e55483144320685cb8c29185eaa7d3a96c55f2ba6c79b`. The catalogue at `110d6d3` pinned this signed three-library closure. The current catalogue keeps Norito and SIMD UTF-8 and advances SHA-2 to `234a3df9`. Fresh GitHub checkouts passed all three revision and tracked-file SHA-256 checks. The signed SHA-2 prefix work is [commit `cd075577`](https://github.com/soramitsu/makoto-sha2/tree/cd075577ea22a764a9f4b30b2224db24146948c1) on `master`. [Optimized ARM64 evidence](../formal/native/README.md#optimized-release-qualification)

The installer build `8c868ef3…d0068` independently reproduced the updated signed library and its 2,804 evidence objects, certificate and lock. Rehashing a false witness, changing frame alignment and moving the text write each failed the regression. The example also passed release, independent replay of 2,814 witnesses and execution. Its verifier reproduced the ARM64 executable `4c6447d06ecadf217298edb5717e60799b8bec5989306622e585c398b8894d48`. The library Ofuda was `40fe2308f7c05a9bbe00083631de454e4152d71a1458c4fdbe38a560636d8e31` and the example Ofuda was `0cee0dfd4cab1da5d3daea9b0c54aa3a957d348835fa98daaa1fd9a5e9f0a8f0`.

The `makoto-linear/2` build with the audited Core digest check and the binder-name fix, `8c868ef3a8bfc01b0b98a42e43cbc6f6588a36bcd0823a152cdf21b00a5d0068`, passed the complete signed release regression, including both verification processes, the locked rebuild and all three mutations. It also replayed the 2,791-obligation catalogue and all 317 obligations in the seven acceptance packages. Each acceptance release, locked rebuild and negative source control passed. The signed binary example released with 2,757 witnesses and its independent verifier reproduced the executable. Its Ofuda digest was `7cbf1affeb0cd93988a2d905929be1a11fb5f116c253ff7d18a831f27e531f12`. All 2,757 goal IDs, proposition digests and replay statuses matched the build before the binder fix. All 2,791 catalogue obligation records also matched.

All 26 recursive declarations and all 2,747 obligations at the earlier signed Norito revision `5d44e692` passed native replay. The complete run includes the linked SHA-2 and SIMD UTF-8 code and every source example and assertion. Advancing a map entry to the key’s end instead of the value’s end left `collections::next_entry#s38.postcondition.1` open. Reading a signed byte as unsigned left `payload::read_signed#s19.postcondition.1` open.

- [x] Replay the prefix reader and writer and both array-reader returns. The signed prefix routines replayed 29/29 and 51/51. Returning zero after decoding or storing zero for the terminal quotient reopened the corresponding successful return.
- [x] Replay all 32 obligations for `payload::write_array`. Changing the length header from 1 to 2 left its loop invariant open.
- [x] Replay `payload::put_tagged`. Moving its tag store one byte forward into the prefix reopened its successful return.
- [x] Replay the backpatch invariant and successful return of `payload::finish_field`, including the overlapping copy and zero-shift paths.
- [x] Replay the signed malformed-frame, streamed-header, literal CRC and text assertions.
- [x] Replay all seven obligations comparing prepared and in-place frames. Changing the second payload byte from 9 to 8 reopened the buffer equality.
- [x] Replay the successful return of `frame::write_frame`. The checker verifies the shift between the payload and frame checksum intervals, the bytes copied at each offset and the preserved bytes outside the frame.
- [x] Confirm complete linked SHA-2, SIMD UTF-8 and collection coverage in the full signed package run, including the map-entry boundary assertions.
- [x] Qualify both signed revisions with `cargo test --release --locked --offline -p kamotsu --test native_proofs signed_norito -- --ignored`. Each test exports its three pinned source repositories and checks the inventory and all obligations, verifies the released Ofuda in separate processes before and after a byte-for-byte locked rebuild, and exercises evidence and source mutations.

## Compiler admission and native execution

- Ordinary compiler commands enforce public specification and example requirements, proof-kernel restrictions, capability ceilings and the requested assurance stage across the linked source packages. [Compiler admission](../crates/kamotsu/src/compiler.rs) · [CLI regressions](../crates/makotoc/tests/cli.rs)
- `read_byte` is verified for every byte or EOF response. Call-scoped scratch buffers start with their exact zero-filled contents. Native certificates record the corresponding input-progress and storage assumptions for packages that use them. `os_wipe` has a compiler-owned byte-store implementation. [Input checks](../crates/kamotsu/tests/binary_input.rs) · [Scratch and wipe checks](../crates/kamotsu/tests/host.rs)
- External file, socket, TLS and crypto operations still require effect contracts and a native runtime covered by the artifact guarantee. The compiler identifies and refuses those operations during goal generation. [Host ABI](../crates/makoto-core/src/host.rs)
- Eligible pointwise loops can execute across cores after source proof replay, dependency analysis and runtime range checks. Lean checks chunk coverage, preservation of read values, the pointwise output contract for every worker order, the worker's unsigned chunk arithmetic and the byte-distance comparison used to rule out overlapping writes across iterations. Signed right-shift maps use the scalar helper in workers. Its word-level proof covers 8-, 16-, 32- and 64-bit values and every unsigned 32-bit count. The native regression compares checked faults and dispatches a 65,535-word signed map. The S0 recognizer and machine-code translation remain trusted. [Signed shift proof](../formal/lean/audit/ParallelSignedShift.lean) [Checked-map theorem](../formal/lean/audit/ParallelMap.lean) · [Guard and schedule proofs](../formal/lean/Makoto/NativeLoops.lean) · [Chunk arithmetic proof](../formal/lean/audit/ParallelChunkWords.lean) · [End-to-end native test](../crates/kamotsu/tests/parallel_loops.rs)

- The Darwin ARM64 Norito streaming proofs cover the protocol-default and bounded header, arbitrary-seed CRC and bounded field backpatches. The signed-library checks now cover owned UTF-8 assignment, stateful field and byte writes, and the public compact Text encoder’s complete frame or unchanged caller heap on refusal. The complete Text encoder proof follows the argument registers into the linked CRC helper and checks every physical return across the full owned Text range. Whole-package source-to-machine refinement remains open. The benchmark results and per-image inventories identify the exact binaries and outstanding native obligations. [Norito release proofs](../formal/native/README.md) · [Prevalidated string measurements](../examples/norito/benchmark/typed.md)

## Acceptance fixtures

Cross-checkout witness reuse is exercised by `cargo test --locked --offline -p kamotsu --test shared_witnesses` on arm64 macOS. A warm native release of `transfer` replayed all 28 obligations with zero searches and reproduced the cold release bytes. [Two-checkout measurements](design/kamotsu-package-management.md#transfer-release-in-two-checkouts)

| Package | Obligations | Deliberate mutation |
| --- | ---: | --- |
| transfer | 28 | Remove the credit overflow guard |
| mask | 11 | Replace XOR with OR |
| fill | 54 | Write one element past the requested range |
| codec | 52 | Swap the byte positions in the decoder |
| divrem | 42 | Remove the signed minimum divided by minus one guard |
| search | 53 | Stall an iteration of binary search |
| ledger | 77 | Credit one extra unit |

All seven packages release and independently verify with native proofs, covering 317 of 317 obligations. The integration tests run in disposable package directories with an absent
`ELAN_HOME`. On the supported Apple silicon build host they verify executable artifacts.
Other hosts use the library artifact where the executable build recipe is unavailable.
[Native release tests](../crates/kamotsu/tests/native_proofs.rs)

The legacy Lean codec profile also replayed all 52 goals. Independent verification
accepted the artifact before and after a locked rebuild. Swapping the decoder's
byte positions left its postcondition open and prevented release.

## Linked Norito coverage

Coverage replays each actual witness. The JSON report records the selected translation for each accepted obligation and the first refusal for each open obligation.
Native compiler acceptance requires both base admission and complete replay. The checker
replayed **2,747 of 2,747 obligations** on the signed Norito revision
`5d44e69281dcc1b52056e0fe1913ba0489f5c8ad`, source tree
`sha256:96f72271f72daf68df85f85274468884a716c06266a41fbafa200ba87a462f23`. All 26 recursive declarations pass admission.
Ten independent source mutations to the interval, alias, quotient and sequence
measures each caused the changed declaration to be refused. The native coverage report SHA-256 was `f1cda518a3bde6362b0afddc1993d5923b4bb3954ade317e9b7ba08e19932cf4`. The binary in `examples/norito` has ten additional entry-point obligations.

Targeted native replay subsequently accepted all 94 `sha2::compress` obligations, all 82 `sha512::compress` obligations and all 60 `simdutf8::utf8_words` obligations. The selected `sha512::finalize` run accepted all 34 obligations, including the postcondition relating the loop's eight-word state to the specified final state. The separate SIMD UTF-8 package subsequently proved all 305 obligations and independently verified the released artifact, including all 148 for `valid_utf8`. Its locked rebuild reproduced all 305 witness files, the lock, the Ofuda and the library artifact byte for byte. Changing the three-byte lead to require three continuation bytes left `s43.postcondition.7` and `s78.invariant_entry.8` open. Both payload digit lemmas passed in full, with 34 obligations for `append_digit` and 20 for `digits_le`. Incrementing the recursive quotient left `digits_le#s4.assert.1` open. Swapping the high and low length words left `sha512::finalize#s51.postcondition.3` open. Use a disposable package copy for selected-item runs because `prove` updates its lock.

The signed `literal::prefix_crc` item replayed all 40 obligations. Changing the input byte shift from 8 to 7 left the inner loop entry invariant at statement 12 open.

## Current Norito library pin

The catalogue at `110d6d3` pinned signed Norito `00df9543`, SHA-2 `cd075577`
and SIMD UTF-8 `09845600`. The current catalogue advances SHA-2 to `234a3df9`;
the measurements in this section used `cd075577`. The installed version 3
checker accepted all 2,804 obligations for the library and all 2,814 for the
executable example. That checkout also supplied the examples required by the
public String and Receipt benchmarks. Their `typed.py --release` runs verified 2,838 and 2,845
obligations, respectively, during both Core and release C emission and passed
their comparisons with Rust. [Catalogue](../libraries/sources.toml) ·
[Typed benchmark commands](../examples/norito/benchmark/typed.md)

On fresh Git exports of those pins, `proof-coverage` matched the earlier
signed report on every obligation ID, in order, with zero open goals and zero
unadmitted definitions. Version 3 selected `pointwise_store` for
`sha512::finalize#s35.invariant_preserved.2` and
`literal::format#s38.invariant_preserved.2`. The other 2,802 selectors matched.
The `110d6d3` catalogue bundle contains 409 files across three packages. To
reproduce it, set `KAMOTSU_TEST_CATALOG` to that revision's
`libraries/sources.toml`. Its canonical source lock is `sha256:8c70f18d65d31e35fe7ff70c0195c07f06cca738088698395e8e1a4b0d15873e`.
[Bundle and relocation check](design/kamotsu-package-management.md#relocated-norito-source-bundle)

The version 3 verifier accepted signed Norito’s 2,804-goal Ofuda
`88e0355b3998e22c79c547d50e8a0b99e6a71f6853a74e5c6a79863df993b79e`.
The matching Lean verifier accepted Ofuda
`08677d7e6a39a90cc4bf2330c2dd956f2c716e3044ac12b1fe38536bab053161`
on the same package. The two certificates agree on every original proposition,
in order, and both have empty assumption ledgers. Version 3 also verified the
earlier 2,747-goal native release. Both native locked builds reproduced their
artifacts, certificates, locks and individual witnesses byte for byte.
[Cross-profile check](../formal/lean/audit/NativeProof/cross_profile.py)

### Earlier Norito library pin

Standalone native coverage replayed **2,791 of 2,791 obligations** for revision
`cf2f34d629a25e3f4bf0e9151d8e8cd38c62d571`. All linked definitions passed admission.
Native replay accepted every source goal. The catalogue’s separate public-example policy is described below.
The linked source tree was
`sha256:72939f75202fbaece2d6c4f98a87645c2293f4db9bffef732dba587b80903ae2`.
The run used disposable Git exports of the pinned Norito revision, SHA-2 revision
`b6d8dbc248bc61a219b3a70238fa664677696983` and SIMD UTF-8 revision
`09845600b07faa44e04d6ef9d793fef046bf02f1`.

To compare this source inventory and compiler Core with a relocated exact-pin bundle,
run `cargo test --release --locked --offline -p kamotsu --test source_bundles pinned_norito_bundle -- --ignored --nocapture`
with the three repositories available under `libraries/`. The package-management
qualification records the bundle's lock digest and the independent Git archive comparison.
[Relocated Norito source bundle](design/kamotsu-package-management.md#relocated-norito-source-bundle)

The frozen Kamotsu build was
`sha256:38c6dc2033b7b66dd40e6703627106b9727d570fc600bcce05aff54f0e261f16`.
The native coverage command regenerates the goals without indexing Lean proof scripts.
Native release and verification still bind those files as part of the source inventory.
The per-goal report SHA-256 was `9a5878d1a331e575cb6ca8f66fc33e6b2ffdaacf34afd2a2f9f0b2bf75f5f4d5`.

A later item-level run on the same pin proved all 12 obligations for
`text::write`, including the return postcondition. Changing the text copy
destination from the first byte after the length prefix to the start of the
prefix left exactly `text::write#s35.postcondition.1` open. Both runs used
build `sha256:de9910dfccd3088ec62871e8c387318b5cc2711028935411af3156c193e3279b`
with Lean and elan outside the tool search path.

A separate guarded read-equality run proved 84 of 85 obligations for
`frame::write_header`. It recovered `#s40.invariant_entry.5` from the previous
item run. Moving the flag write from index 39 to `start` left that invariant
open. The binary also proved `frame::write_word#s1.invariant_preserved.3`.
Moving each word store one slot past its intended destination left this
outside-write invariant open. These item runs used build
`sha256:e4292c026a5a2e49299db8c49b46e2d805f32ceabc487ca74d09bf80b9ea8e23`.

The checked byte-store and recurrence build
`sha256:f9b6eed30326a7a9d52f8967a64a80df990b2f4841f59da9de786681a4b8cb4b`
proved all **85** `frame::write_header`, **35** `frame::write_word` and
**19** `frame::crc64_xz` obligations on that same source tree with Lean hidden.
Moving each byte store one slot forward reopened both byte-content loop
invariants and an index bound. Flipping an extra bit when adding a byte to
the checksum left exactly `frame::crc64_xz#s3.invariant_preserved.2` open.
An earlier build also rejected changing the header’s fixed-layout flag to 1
and changing the word model’s byte shift from eight bits to seven.

Build `sha256:7cff69ca977b72df67ba1a9c91e91778156281bcbdd0a9136101240e846aa955`
proved all **36** `frame::inspect_header_bounded`, **21** `frame::seal_frame`
and **10** `payload::write_wide` obligations. Allowing flag 3 in place of 2
reopened both the rejected-header and successful-header postconditions.
Flipping one checksum bit before sealing reopened both successful-return
postconditions. Overlapping the high and low word stores by one byte left
exactly `payload::write_wide#s11.postcondition.1` open. On the same source
tree, reversing the padding-byte check reduced `frame::open_frame` from
**16/16** to **14/16** in build
`sha256:7ce05dfd4a596fd2b442746237c9b8bf6b76357c8850d6b9e3469868b44758ae`.

Build `sha256:5236fb4a595d343a8ed08403a08273b3b9c95eb666645d5956a282e3e37d018e`
proved **27/28** `payload::finish_field` obligations, including the shifted
copy invariant. XORing its stored byte with one reopened that invariant and
left the successful return open, for **26/28** proved.

Build `sha256:92c8d63888669ddc9ac6c8b425af3906e9bbc10823119a9172b78d259fc2cb7e`
proved **6/6** `payload::put_tagged` obligations. Moving the tag store from
`at` to `at + 1` overwrote a prefix byte and left the successful postcondition
open, with **6/7** proved.

Build `sha256:5a0d5e8b754ad6045dbb819aa9861ccfe4a1af9beefd823fa1a576a484686bee`
proved **28/28** `payload::finish_field` obligations. The same XOR mutation
left precisely the shifted-copy invariant open, with **27/28** proved.
Returning one byte beyond the actual end left precisely the successful
postcondition open, with **28/29** proved.

### Installed toolchain measurement

The local `0.1.0-proof-compiler.4` Apple silicon archive (SHA-256 `ace3a24b590688b38f22f2e4a15a41c6ecf48a23d27f5dffad6ba96105fd397b`) includes the checked-mode runtime-shift optimization. The installed compiler replayed the 42 scalar and 47 paired source obligations before C emission. Both generated kernels matched Rust on 65,535 words for all 64 legal shift counts. Ordinary `kamotsu build` also linked and ran standalone examples with shifts 32 and 63, proving 50 and 55 obligations respectively. Both executables retained the system dispatch import and returned the expected values at both ends of the array. Deleting the loop's shift bound in either package blocked checking, Core and C emission, building and execution. [Benchmark and reproduction commands](../examples/norito/benchmark/README.md#single-core-and-automatic-parallel-execution)

The locally packaged Apple silicon `makoto-linear/3` build `f1fc2907ef078c5721fd293aa4a9a4b1215c26e02ff1f7ca077508916cd2f955` installed and ran in an empty home without Lean, Lake or Elan. Both installed compilers checked the starter. Kamotsu released an unlocked package with its profile line removed, verified its certificate in a separate process and reproduced its locked release. The same binaries passed both pointwise benchmarks and rejected the changed multiplier. The ARM64 archive SHA-256 is `6969b2608d4d2ef7e04b3a36e183d76825eb85c0e19b403382ef98c2a4b3b0c2`. The corresponding 293-entry compiler source archive SHA-256 is `a92e735f13bc4989a4a60e64896b963b0e5df2c601d5ad235399048f9fd9fb53`.

Distribution `0.1.0-proof-compiler.3` uses `makoto-linear/3`. Its build is
`sha256:4f81ace63321720fc943440bb58aa5a4699cc2639e23e51ca339f1679bbd3e4d`.
The ARM64 macOS archive SHA-256 is `6c4870a12a6f3f725da2e600b1056722616f55addce99f2407d81fddbea94e8d`.
On ARM64 macOS, the installed compiler checked all seven acceptance fixtures
(317 obligations) and the parallel-map executable (63). Each package passed
separate verification before and after a byte-identical locked rebuild. The
installed map executable invokes `dispatch_apply_f`. Both timed mixing variants
also ran with Lean and elan absent and an empty evidence cache. The compiler
replayed all 34 scalar and all 39 paired-input obligations while emitting Core
and C. The resulting workers matched all 65,535 words from serial Makoto and Rust.
[Benchmark commands](../examples/norito/benchmark/README.md#single-core-and-automatic-parallel-execution)

The independent dispatch audit links the production grain and C callback arguments
to a partition of the input. Its theorem preserves the scalar output contract for
all callback orders under the checked memory-range conditions and synchronous
dispatch semantics. Reproduce it with `python3 formal/lean/audit/parallel_dispatch.py`
after building the Lean library. [Dispatch proof](../formal/lean/audit/ParallelDispatch.lean)

Run `python3 formal/lean/audit/parallel_guards.py --makotoc /path/to/makotoc`
to check the alias guards emitted for the scalar and paired loops by a particular
compiler binary. The audit rejects a missing check for the second input and a
comparison that treats the number of elements as a byte count. [Guard proof](../formal/lean/audit/ParallelGuards.lean)

The earlier `makoto-linear/2` Apple silicon installer archive with SHA-256 `7b9436fd4b074a5194ea3805aa24f9a8ad0fa0b9b1e561e9d1b665db31699903` contains compiler build `474380aa3b3795914055f452ad096651728113b34f17cbeefc563ba98cc4bd8b`. In a fresh home without Elan, Lean or Lake, its installed binaries checked and ran the starter and released a package with no manifest profile. That package passed independent verification and a locked rebuild. The installed compiler also checked the scalar and paired map programs (34 and 39 obligations) and rejected a changed multiplier.

The earlier locally built Apple silicon archive with SHA-256 `0f19d32adabdc43cc5c20a298701a8394ee85bac93767f9ff9725ac26122bd76` passed the real installer’s `--from-dir` path in a fresh home. With the proof tool search path limited to `/usr/bin:/bin`, its default starter completed `check`, `run`, native release and separate verification. The starter’s Ofuda selected `makoto-linear/2`. The same installed build released a disposable copy of `transfer` and the verifier replayed all 28 stored proof objects with the evidence cache disabled.

#### Earlier packaged compiler

The ARM64 macOS compiler in `0.1.0-proof-compiler.2` reports build
`sha256:751f006cefced96fa5a3c36d8d112d4025036e1a8c0d3933335e7938f5736156`.
With Lean hidden and the evidence cache disabled, ordinary `check` replayed all
**2,804** obligations for the corrected local Norito library using
`makoto-linear/2`. Ordinary `build` replayed all **2,814** for the binary
and the executable decoded its 51-byte frame. The same compiler replayed the
seven acceptance packages (317 goals) and the parallel map (63 goals).
Removing one addition from the map left its loop invariant open and stopped
code generation. Version 2 checks the derivation fields specified in
[Appendix A3](../kotowari/A3-native-linear.md).

Independent verification accepted the corrected library's Ofuda
`f405711c695621abefe5ca650bc418a830f6bbdd68880f671451cf8becde53e3`
before and after a locked rebuild. The rebuild reproduced the library artifact,
the certificate, the lock and all 2,804 evidence files byte for byte. The parallel
map also reproduced its 63 evidence files and executable, which imports
`dispatch_apply_f` and returns success.

The ARM64 macOS archive in distribution `0.1.0-proof-compiler.1` reported build
`sha256:ace440b3a19511a111da72da01f8583d9d973a548d569d86c5089385a3160e7c`.
It replayed **2,451 of 2,791 obligations** for the same catalogue pin and source tree,
with **340 obligations open** and all recursive definitions admitted. The packaged build
uses an earlier frozen solver snapshot than the source-tree measurement above.

The installed `makotoc obligations` enumerated all 2,791 goals. `kamotsu explain`
reported the first open goal, `sha2::rotr#d.spec_wf.2`, and `kamotsu audit` passed with
the legacy Lean sidecars present. The commands preserved the package lock. The native
coverage report SHA-256 was `cb860778d363352e186657f6adc4038b730ad715035ed590dd3e35b6be0d6596`.

With the corrected local Norito and SHA-2 sources, this same installed compiler
passed ordinary `kamotsu check` for all 2,804 obligations. It replayed 2,464
natively and 340 with Lean, preserving all three package locks. The SHA-512
padding proof unfolds the prefix model used by the current implementation.

### Local library examples

The corrected local package passed a native release and independent verification of **2,804/2,804** obligations. The binary built against it passed **2,814/2,814**. The verifier reproduced the executable byte for byte, and it printed `Decoded 10 UTF-8 bytes from a 51-byte Norito frame.` Both releases used the `makoto-linear/2` build `c064d7ee6451cb9457f1346dff15b8a3334ad9f14a0955ecae7f8022c6ed6a4e` with the evidence cache disabled and Lean and elan outside the search path. The released Ofuda digests were `ca3879f425955c8148fd7a1545a672f704dc3882125fd4d96cbccde42d658fca` for the library and `647bf072a5f4b4681941c5be9e45bdbd2d7c37c025a2010fbf36f487f45ddc10` for the example. Follow the release and verification commands below with a disposable copy of the corrected sources.

#### Earlier mixed-profile measurements

The earlier catalogue pins lacked both required examples for `frame::inspect_header_bounded`,
`frame::extend_crc_range` and `sha512::update_prefix`. Signed Norito `00df9543` and SHA-2
`cd075577` supply these pairs. All 13 new obligations replayed natively with Lean
hidden.
The local working copies also update the Lean scripts for the streamed-header, CRC and
SHA-512 prefix obligations. The compiler's audited Lean base replayed serialized proofs
for the 11 migrated goals left open by build
`sha256:e0f99e3fd6b92fbb7fb4bef7b89e1cc0a57949e01655503d60b13793949f50e0`.

Ordinary compilation of the corrected local library accepted **all 2,804 obligations**.
Build `41d0e3b296fbedd7a61cc4632b87bf482554610a4aa895187a71543ba6adf4b5`
replayed 2,787 with the embedded checker and 17 with Lean 4.30.0. The run started
in a fresh package directory with the evidence cache disabled. It checked 153 functions,
86 specification functions, two lemmas and 172 examples. The existing lock retained
its original bytes. Core SHA-256 was `f578fa16548253868a9e55483144320685cb8c29185eaa7d3a96c55f2ba6c79b`.
Reproduce from the checkout containing the corrected Norito and SHA-2 sources with
`KAMOTSU_EVIDENCE_CACHE=off kamotsu --package libraries/norito check`.

The same compiler built `examples/norito` against those working copies through
ordinary `kamotsu build`. It accepted **all 2,814 obligations** (2,797 native,
17 Lean). The 33,768-byte executable printed
`Decoded 10 UTF-8 bytes from a 51-byte Norito frame.` and exited successfully.

The frame writer proofs now follow the header specification through its
`bounded_metadata` helper. Saniwa independently replayed the two return
postconditions for `seal_frame` and `write_frame`, the loop-entry and
preservation obligations for `write_header`, and the loop-preservation obligation
for `write_frame` against this Core. On an earlier compiler build
(`d84568f467d54fdf32f96f9dd30d1fefed482beec74a9891f813cd2bbfad151d`),
ordinary `check` had reported the header loop's entry obligation as open. Repeating
that command with the repaired scripts accepted all 2,804 goals (2,764 native,
40 Lean).

## Source proofs for the signed Norito revision

The signed library completed the policy audit, ordinary check, native release, verification and locked rebuild regression. All 2,747 stored witnesses and the resulting library artifact, certificate and lock reproduced byte for byte. Independent verification rejected a changed mathematical witness after its digest was recomputed. The two source mutations left their expected obligations open. The binary example using this signed library separately released and verified **2,757/2,757** obligations. Its 33,656-byte ARM64 executable printed `Decoded 10 UTF-8 bytes from a 51-byte Norito frame.` The release used build `8c868ef3a8bfc01b0b98a42e43cbc6f6588a36bcd0823a152cdf21b00a5d0068`. [Release regression](../crates/kamotsu/tests/native_proofs.rs)

The historical Lean compiler `acf10288…30542` generated 1,731 different proposition digests for this revision. Its `sha2::update#s3.div_zero.1` slice bound was 65,535. The paired release above uses the current bound of 67,108,864 and independently checks all 2,747 current propositions.

#### Earlier mixed-profile measurements

On Norito `5d44e69281dcc1b52056e0fe1913ba0489f5c8ad`, the larger Makoto slice
limit exposed an implicit assumption in the proof of `text::write`. A caller can
now pass an output slice longer than the 65,535-byte owned text buffer. At the
successful return, the function's own capacity check establishes that the
requested count fits the text buffer. The revised proof derives this fact from
the checked branch. Saniwa independently replayed its serialized evidence against
the signed source goal `778c5ec7c55d76fe498d60bb9a2094ea99b7bd6296748fe1faac1629e207f4fc`
and the current local library goal `96880872a314372e4ac5d4c6211a01522c33aafc797ff85e6e5bee7459181954`.

With the revised proof script and the signed library's original source and
contracts, ordinary `kamotsu --package libraries/norito check` accepted all
**2,747 obligations**. The frozen compiler `2835b653d8e23240a2ea4f4b1799539ed232f1634f7fb772750fc30e4a8d9314`
replayed 2,329 natively and 418 with Lean. The checked package contained 147
functions, 83 specification functions, 2 lemmas and 166 examples. Its Core
digest was `c4c98a9336d27b6b71d94e35dfc861864cf3534996db67dce8f5e918b8212620`.

The binary example's entry point generates ten obligations. Its proof for the
decoded byte uses the successful decoder's end bound, the checked length of
the text and the loop's index guard. All ten entry-point proofs passed the
Lean producer and replay. [Entry-point proof](../examples/norito/proofs/main/main.proof)

With that entry point and the same signed library, ordinary `kamotsu build`
accepted all **2,757 obligations** (2,338 native, 419 Lean) for Core
`977bd18b6180e468b55366a6d1253ce3dab9250ca060cd1a3a0631126130095d`.
The compiler linked a 33,768-byte S0 debug executable. Running it printed
`Decoded 10 UTF-8 bytes from a 51-byte Norito frame.` and exited with status 0.

The SHA-512 test vector `sha512::widths_and_padding#s20.assert.1` exceeded
the 600-second producer watchdog on the loaded host. The library and binary
generated the same proposition under different declaration names. For this
measurement, the library term was supplied as a candidate with the binary's
declaration name and envelope. Saniwa checked it against the binary's own
definitions and goal, and the full build replayed those bytes again. A
separate source proof run also produced fresh
evidence for that binary goal using the original SHA-2 script. All four
test-vector obligations passed. To reproduce the source run in a temporary
package copy, use the following command.

```sh
KAMOTSU_JOBS=1 SANIWA_PRODUCER_SECONDS=1800 \
  kamotsu --package examples/norito prove --lean-proofs --item sha512::widths_and_padding
```

## Reproduce

Run from the Makoto repository root with the libraries checked out at the revisions in
`libraries/sources.toml`. The first command builds Kamotsu and its embedded kernel.

```sh
cargo build --locked --offline --release -p kamotsu
cargo test --locked --offline -p kamotsu --lib --test native_proofs --test manifest_profile
cargo test --locked --offline -p ukehi -p ofuda
k="$PWD/target/release/kamotsu"
out="$PWD/target/native-proof-coverage"
mkdir -p "$out"
for p in transfer mask fill codec divrem search ledger; do
  ELAN_HOME="$out/absent-elan" "$k" --package "examples/$p" check || exit
  "$k" --package "examples/$p" proof-coverage --report "$out/$p.json"
done
"$k" --package libraries/norito proof-coverage --report "$out/norito.json"
```

To measure the current Norito library pin while a library checkout has local edits,
export every dependency at the revision in the manifest. Keep all three
directories as siblings so the package resolves its normal path dependencies.

```sh
work=$(mktemp -d)
for p in sha2 simdutf8 norito; do
  rev=$(python3 -c 'import sys,tomllib; print(tomllib.load(open("libraries/sources.toml","rb"))["libraries"][sys.argv[1]]["revision"])' "$p")
  mkdir "$work/$p"
  git -C "libraries/$p" archive "$rev" | tar -x -C "$work/$p" || exit
done
ELAN_HOME="$work/absent-elan" PATH=/usr/bin:/bin KAMOTSU_EVIDENCE_CACHE=off \
  "$k" --package "$work/norito" proof-coverage --report "$out/norito-current.json"
```

To verify a release from a separate process, use the supported executable host and a
temporary working copy. The locked rebuild uses the profile selected by the first release.

```sh
work=$(mktemp -d)
mkdir "$work/transfer"
cp -R examples/transfer/src examples/transfer/Kamotsu.toml examples/transfer/Kotowari.toml "$work/transfer/"
export ELAN_HOME="$work/absent-elan"
"$k" --package "$work/transfer" check
"$k" --package "$work/transfer" run
"$k" --package "$work/transfer" build --release --native-proofs
"$k" --package "$work/transfer" build --release --locked
(cd "$work/transfer" && "$k" verify target/release/transfer.ofuda target/release/transfer)
```
