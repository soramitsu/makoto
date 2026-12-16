# Windows PE entry refinement

The audit checks [ten verified packages](../../../docs/native-proof-tasks.md#windows-entry-refinement)
on x86-64 and ARM64. For each linked executable it starts at the PE entry
point and runs the program and its runtime. It proves the unique stdout,
stderr, exit status and sizes of any blocks still live at `ExitProcess`.
For all ten packages, Lean also evaluates the executable fragment of the
Core identified by the release Ofuda and proves agreement with the PE on
normal execution. Separate theorems describe the linked runtime's behavior
when the environment fails.

## Reproduce locally

From a native Windows checkout, use Clang and LLD 20.1.8 at the Windows
recipe's paths under `C:/Program Files/LLVM/bin`. CI extracts those two tools
from the SHA-256-pinned upstream Windows package for each host architecture.
Different code generation can change the instructions and stack locations
that the proofs check. Use one frozen compiler throughout the gate.
Set `$arch` to `aarch64` on ARM64. Choose new export directories on each host.

```powershell
$arch = "x86_64"
cargo build --release --locked -p kamotsu
python scripts/check-windows-release.py target/release/kamotsu.exe $arch --proof-inputs target/windows-inputs/$arch
```

The gate uses temporary package copies and runs both builds and independent
verification with `--unreviewed`. It requires the strict verifier's accepted
verdict with `"reviewed": false` before executing the PE. Hosted attestations
authenticate the exported inputs. They confer no specification approval.
For every sample the gate checks that the
interpreter ran the Core identified in the verified Ofuda. It moves the
build aside, rebuilds from the lock and compares every release file and
the lock. It also checks
rejection of a changed executable, target and witness. Each export includes
the PE, Ofuda and JSON verifier verdict for each package.

Place both exports under `target/windows-inputs/x86_64` and `target/windows-inputs/aarch64`
in the same source revision on the audit host. Use Python 3.11 or later
and put `lean`, `leanchecker` and `leanc` from the [pinned toolchain](../../lean/lean-toolchain)
on PATH. The Linux CI job verifies the toolchain archive against
[its SHA-256](../../lean/lean-toolchain.sha256). Use fresh proof directories.

```sh
cargo build --locked -p kamotsu -p makotoc --bin kamotsu --bin makotoc --example windows_pair_audit
python3 -B -m unittest discover -s formal/native/windows -p '*_tests.py'
for arch in x86_64 aarch64; do
  python3 -B formal/native/windows/refine.py "$arch" --unsigned --mutations \
    --kamotsu target/debug/kamotsu --inputs "target/windows-inputs/$arch" \
    --output "target/windows-proofs/$arch"
  python3 -B formal/native/windows/pair_sweep.py "$arch" "target/windows-inputs/$arch/pair.exe" \
    --core-runner target/debug/examples/windows_pair_audit \
    --statuses "target/windows-proofs/$arch/pair.status" \
    --report "target/windows-proofs/$arch/results.json"
  python3 -B formal/native/windows/write_schedules.py "$arch" --inputs "target/windows-inputs/$arch" \
    --report "target/windows-proofs/$arch/results.json" --output "target/windows-proofs/$arch/writes"
  python3 -B formal/native/windows/diagnostic_schedules.py "$arch" --inputs "target/windows-inputs/$arch" \
    --report "target/windows-proofs/$arch/results.json" --output "target/windows-proofs/$arch/diagnostics"
done
python3 -B formal/native/windows/compare_targets.py target/windows-proofs --inputs target/windows-inputs --unsigned
cmp target/windows-proofs/x86_64/pair.status target/windows-proofs/aarch64/pair.status
```

`--unsigned` explicitly trusts the local producer. Use it only with trusted
exports. The driver records that choice in `results.json`. Use `--jobs 1` to
reduce peak memory. Each result directory contains all Lean sources and
a report identifying the compiler, Core, executable, Ofuda, source hashes,
observations and transition counts. The `stream_theorems` and `read_theorems`
fields name the byte-stream and read-event results for `octet` and `pair`.
The three follow-up commands check the executable and shared machine-model
hashes against that report. Both schedule reports record its SHA-256. The `theorem`
and `success_theorem` fields identify proofs for all schedules and for
successful schedules. The `mixed_theorem` field identifies one concrete run.
The [cross-target check](compare_targets.py) requires the same Core identities,
obligations, reference case counts, observations and scenario names. It checks
the exact inventory of generated modules, the pinned Lean version, the
static proof sources against the checkout and all archived sources against
their manifests. It reconstructs the generated modules from the PE literals,
the archived Core bytes and the frame and successor witnesses. It checks
each entry theorem and each table's ranges, response counts, joins, output
chunks, failure triggers and control cases. It also compares all 65,793
status bytes with the ordered input domain. Reconstructing source text does
not replay the Lean proofs. The entry and schedule drivers perform that step.
Each target has its own compiler fingerprint, artifact digests and step counts.
Both reports must come from the same hosted invocation or both be unsigned.

With `--inputs`, the comparison independently checks the original exports.
It binds each Core identity, PE, Ofuda and toolchain fingerprint to the
strict verification record and compares them with the proof report.
A comparison without the exports checks only the internal consistency
of the archives. It cannot authenticate the producer.

## Authenticate a hosted run

The [workflow](../../../.github/workflows/kamotsu-package-tests.yml) runs
the release gate on native Windows hosts. A push or manual dispatch on
`soramitsu/makoto`'s `master` creates a per-target manifest covering every
exported byte, the run ID, attempt, commit and architecture. A separate job
with no checkout attests that manifest. The proof jobs use
[GitHub CLI verification](https://cli.github.com/manual/gh_attestation_verify)
to check the signature, hosted runner, repository, workflow, source revision,
signer revision and invocation. They recompute the manifest from the
downloaded files. A saved verifier log alone cannot authenticate an export.

For an independent check of those artifacts, download
`windows-inputs-<arch>-<attempt>` from the expected run. In the commands
above replace `--unsigned` in the entry and comparison commands with
`--run-id "$RUN_ID" --attempt "$ATTEMPT" --commit "$COMMIT"`. Supply the
full expected Git object ID (64 lowercase hex digits for SHA-256 or 40
for SHA-1) and authenticate `gh` with read access to the
repository and its attestations. A retry must include both producers and
the signer because each attempt has a different identity. Pull requests
and branch tests run explicitly unsigned and have no signing permission.
The two follow-up jobs per target check ordinary and diagnostic writes in
parallel. All jobs download inputs for the same run attempt. The comparison
downloads the inputs again, verifies the expected producer identity and
requires the entry report and both sets of schedule proofs for each target.

## Correspondence with the released Core

The [entry driver](refine.py) invokes `makotoc emit-core` with the evidence
cache disabled. It looks for `makotoc` beside `kamotsu` unless given
`--makotoc PATH`. [Core binding](core_link.py) removes the command's final
newline and requires the domain-separated digest of the canonical bytes to
equal the verified Ofuda's Core identity. The entry archive retains these
bytes in `core/<package>.json`. The two schedule jobs read the same archive.
Each schedule report's `core_theorems` field identifies the evaluation
results. Its `release_theorems` field names the final byte-level results.

Each generated `<Package>Release.lean` proves that a JSON tree exists whose
complete [Lean serialization](CoreBytes.lean) reproduces the length and
little-endian value of the archived Core. The tree includes the original
spans, contracts, declarations and bodies. This encoder accepts the printable,
unescaped ASCII and unsigned JSON numbers used by these releases. Integer
operands, including negative values, have string spellings in Core. The
[shared decoder](DecodeCommon.lean) uses the independent
[Core JSON representation and decimal reader](../../lean/audit/NativeProof/CoreJson.lean).
It rejects unsupported integer spellings. Lean then decodes the executable
part of the same tree with the [byte and buffer decoder](DecodeSource.lean)
or [writer decoder](DecodeWriter.lean) and checks definitional equality
with the candidate program. The kernel checks the equality by reflexivity.
Neither a Python-generated tree nor the Python translation serves as
a theorem premise.

* For `octet`, `pair` and `workspace`, the [byte and buffer projection](core_translate.py)
  emits `CorePrograms.lean`. The [evaluator](CoreSource.lean) tracks locals,
  checked arithmetic, reads, zeroed scratch buffers and writes through
  reborrowed references. For every finite byte stream the
  [octet](OctetSource.lean), [pair](PairSource.lean) and
  [workspace](WorkspaceSource.lean) proofs derive a return status, the exact
  remaining Core input after one, two or zero reads respectively, and an
  empty scratch heap. The `ExactPrefix` result also shows the PE finishes
  with the same observation on that exact number of events and cannot
  finish with any observation on a shorter prefix. For example, an empty
  byte stream gives `pair` two explicit EOF events. Replacing the last
  event with a fatal error changes stderr. Uniqueness and input extension
  rule out any earlier exit. The PE observation records status, stdout,
  stderr and live allocations.
* For the seven programs without input, the [writer projection](writer_translate.py)
  emits `WriterPrograms.lean`. The [writer evaluator](CoreWriter.lean)
  checks integer ranges, division toward zero, shifts, array accesses, loop
  heads, calls, mutable argument updates and the bytes from the print
  intrinsics. Each generated `<Package>Source.lean` proves that the output
  of Core is the concatenation of the linked chunks. It combines this fact
  with the machine proofs for arbitrary write replies and successful writes.

The projections preserve function and local indices. They rely on admitted
Core for types, contracts, ghost erasure and disjoint loans. Unsupported
executable forms stop generation. A checked fault or exhausted execution
bound prevents a successful evaluation theorem. The depth limits are 128
for the byte and buffer fragment and 512 for the writers. These theorems
cover normal Core results. The PE failure observations below describe
behavior outside the source assumptions.

### Full interpreter checks

With `--core-runner`, the [pair sweep](pair_sweep.py) passes the entry
report to the [Rust interpreter audit](../../../crates/kamotsu/examples/windows_pair_audit.rs)
as `--suite results.json`. The audit replays the proofs and matches the
Core digest for each of the ten programs. It checks the live streams and
recorded output, status, contract results, read count and unread bytes.
Reading at EOF counts as a request even when it consumes no byte.

| Programs | Inputs through the last read | Repeated with unread bytes `00 ff` |
| --- | ---: | ---: |
| Seven writers and `workspace` | 8 | 8 |
| `octet` | 257 | 256 |
| `pair` | 65,793 | 65,536 |

Only full prefixes get the suffix, since appending a byte at EOF would
change a read. The program emits the original 65,793 ordered `pair` status
bytes only after all ten checks succeed. The compiled Lean PE model must
agree on every status. The extra executions test the full interpreter.
General equivalence between its semantics and the Lean projections remains open.

## Checked behavior

| Package | Environment and observation |
| --- | --- |
| Seven acceptance examples | With successful writes, full stdout, empty stderr and status 0 |
| [octet](fixtures/octet/src/main.mkt) | EOF gives 77. Any nonempty byte stream gives its first byte plus one modulo 256. |
| [workspace](fixtures/workspace/src/main.mkt) | Allocate eight zeroed bytes, recurse over the slice, load after return, free it and exit with 36. |
| [pair](fixtures/pair/src/main.mkt) | Read twice and subtract the second byte from the first modulo 256. Missing bytes default to 23 and 7 respectively. Use distinct four-byte and three-byte buffers and free both. |
| All seven stdout writers | Any modeled write schedule gives the output specified by the write loop below, empty stderr, status 0 and no live allocations. |
| octet and pair read errors | Error 38 or 109 gives EOF. Every other 32-bit error starts the read diagnostic and exits with 1, even if stderr fails. |
| workspace error | Allocation failure starts the allocation diagnostic and exits with 1. |
| pair allocation errors | Failure of either allocation exits with 1. The first failure leaves no live blocks. The second leaves the four-byte block live. |

Every read consumes exactly one event. An explicit EOF event is different
from an exhausted event list, which stops the proof. [Entries.lean](Entries.lean)
proves that a completed execution has the same observation after any input
suffix is appended. The `octet` theorem uses this result with every first byte
and EOF to cover all finite byte streams. The [shared execution prefix](Prefix.lean)
has a proof that resuming at the first read preserves the result and remaining
step budget.

For `pair`, the native gate compares ten representative inputs with Core.
[PairExecution.lean](PairExecution.lean) proves the exit status, empty
stdout and stderr and absence of live allocations for every finite byte
stream. [PairStreams.lean](PairStreams.lean) combines the empty case with
one and two symbolic bytes and the input extension theorem.

[ReadSchedules.lean](ReadSchedules.lean) also admits any mixture of bytes,
EOF and 32-bit error codes at the reached reads. The first fatal error stops
the program. In particular, `pair` needs no second event in that case.
[OctetReads.lean](OctetReads.lean) and [PairReads.lean](PairReads.lean) prove
the result for arbitrary remaining input, with successful allocations and
diagnostic writes. The [octet](OctetContract.lean) and [pair](PairContract.lean)
controls check the exported statement types and concrete combinations of
read or allocation failure with a stalled, failed or truncated diagnostic.

The [symbolic evaluator](Symbolic.lean) uses the same instruction fetch
and transition definitions as concrete runs. The kernel checks that
the proposed image equals the result of loading the complete executable
and that each decoded instruction agrees with the linked bytes.
[Packed.lean](Packed.lean) proves the bit operations used to follow
symbolic values through registers and memory. [Blocks.lean](Blocks.lean)
checks up to 100 blocks of 24 transitions, composing proofs for each
block and requiring a successful exit in the last. An unresolved branch
or an exhausted bound leaves the proof open.

The [input sweep](PairSweep.lean) separately runs the compiled Lean model
for all 65,536 pairs of bytes, 256 one-byte streams and empty input. It
checks the subtraction formula, empty stdout and stderr, and no live blocks.
The [driver](pair_sweep.py) checks the executable digest against the supplied
report and compiles local model sources. With `--core-runner` it compares all
65,793 exit statuses with the [reference interpreter](../../../crates/kamotsu/examples/windows_pair_audit.rs).
That runner replays the source proofs, requires the released Core digest
and checks for exactly two one-byte reads, empty output and no failed or
unknown contract checks on each input. The saved `pair.status` contains one
byte per case, ordered by two-byte inputs in lexicographic order, then
one-byte inputs in increasing order, then empty input. The sweep is a regression test.
The kernel proofs use no premise from either evaluator's status sequence.

## Write schedules

The [writer driver](write_schedules.py) splits the Core stdout into specified
chunks for the linked `fwrite` calls. The emitter can combine adjacent source
prints. Each reached `WriteFile` must request the current chunk or the suffix
left by a short write. A positive count emits that prefix. Zero progress or
failure discards the rest of that chunk and allows later chunks to run.
For example, a failure after one byte of the first line of `mask` can leave
that byte followed by the complete second line.

The [enumerator](WriteGenerator.lean) runs the compiled model from the PE
entry. A frame stores the machine state and pending chunks. Already emitted
stdout and the call index are handled separately by the [history proof](WriteSeek.lean).
Each segment reaches the next write or exits within 4,096 transitions.
Between writes only instructions, `GetStdHandle` and `ExitProcess` are allowed.
For an *n*-byte request the table covers failure and every success count from
zero through *n*. The kernel checked all seven tables on each architecture.

| Writer | Distinct frames | Responses |
| --- | ---: | ---: |
| mask | 100 | 347 |
| codec | 94 | 303 |
| ledger | 299 | 1,050 |
| fill | 721 | 2,452 |
| search | 1,910 | 8,152 |
| divrem | 2,332 | 10,381 |
| transfer | 3,134 | 22,326 |
| **Total** | **8,590** | **45,011** |

For each writer the generator supplies frames and successor indices. The
[indexed check](WriteIndexed.lean) requires each index to be in range and
the list of referenced frames to equal the transitions computed from the
PE, in response order. The kernel checks small batches, then joins adjacent
ranges to prove [initial membership and closure](WriteGraph.lean) for the
entire table. Normalizing the instruction address before decoding lets the
kernel reuse reductions. A function equality proves this preserves the image.
The proof needs every response to be covered. It does not rely on the
enumerator discovering each frame exactly once.

[WriteProof.lean](WriteProof.lean) proves termination and the exact
[output](WritePlan.lean) for every modeled schedule. The proof uses the
decreasing number of bytes plus chunks still pending. [WriteSuccess.lean](WriteSuccess.lean)
shows that a positive global limit, no failure budget and arbitrarily varying
positive per-call limits preserve the complete Core stdout. A separate
kernel check for each writer requests a limit of one byte, failure, zero
progress, a limit of two bytes and then normal service. It compares the full
run with `writeOutput` even if the program exits before using every response.

## Diagnostic writes

The [diagnostic driver](diagnostic_schedules.py) starts at the linked PE entry
and checks [the path to the first write](DiagnosticPrefix.lean) for each
trigger. The [response table](DiagnosticGraph.lean) keeps the stderr bytes
already emitted so a global byte budget can run out mid-message. The
[termination proof](DiagnosticProof.lean) gives the exact stderr prefix,
empty stdout, status 1 and the live block sizes for every modeled schedule
and any unread input suffix. Failure or zero progress ends the single
diagnostic chunk. A successful short write retries the rest.

| Package | Trigger | Diagnostic | Live block sizes | Frames | Responses |
| --- | --- | --- | --- | ---: | ---: |
| octet | Read error 5 | Read | None | 494 | 4,903 |
| workspace | First allocation fails | Allocation | None | 593 | 6,482 |
| pair | First read returns error 5 | Read | None | 494 | 4,903 |
| pair | Byte 0, then read error 5 | Read | None | 494 | 4,903 |
| pair | Two zero bytes, first allocation fails | Allocation | None | 593 | 6,482 |
| pair | Two zero bytes, second allocation fails | Allocation | 4 | 593 | 6,482 |
| **Total per target** | | | | **3,261** | **34,155** |

The messages are `read_byte: stdin read failed` and
`scratch_bytes allocation failed`, each followed by a newline. These
six tables are the starting points for symbolic proofs. Each trigger
selects a particular path to the first `WriteFile`. The subsequent writes
range over the full schedule, including the global byte budget.

### Combining read, allocation and write outcomes

[ControlRun.lean](ControlRun.lean) proves which settings can affect a
prefix of execution. For example, a fatal first read precedes every
allocation in `pair`. The proof can therefore vary both allocation settings
without replaying that prefix. The `workspace_all` and `octet_all` theorems
in the diagnostic archive give the result for every allocation and write
schedule, with any first read event and suffix for `octet`.

The [pair driver](pair_controls.py) checks four paths for each nonfatal
read. A byte stays symbolic, and explicit EOF and errors 38 and 109 have
separate proofs. This covers 259 × 259 nonfatal event pairs. The
[normal proof](PairNonfatal.lean) applies when both allocations succeed.
A fatal error can be any other 32-bit code. The first-read failure theorem
also accepts an empty suffix.

After a second-read or allocation failure, saved input values can still
differ from those in the table. The [stack proof](StackPatch.lean) accounts
for 16 bytes beginning at offset 3,912 on x86-64 or 4,032 on ARM64, and
one additional byte at offset 3,880 on x86-64. For each retry, the
[closure proof](PatchGraph.lean) checks that these bytes cannot affect
the next write. At each of the 279 terminal frames per architecture,
[the exit proof](Terminal.lean) follows the remaining instructions with
the saved values left symbolic. [HandleCalls.lean](HandleCalls.lean)
provides evaluation rules proved from the modeled `GetStdHandle` call.

The generated `PairAll.lean` imports all five cases. It applies the
[case split](PairCoverage.lean) to the same loaded PE, so Lean must check
that the program definitions from the different tables agree. The
`pair_all` theorem gives the observation for any two read events, suffix,
allocation settings and write schedule. A failed or stalled diagnostic
can truncate stderr, including to zero bytes. It leaves the exit status
and live allocation sizes unchanged.

## Proof and assumptions

1. [Receipt binding](receipt.py) checks the strict verifier verdict, both
   domain-separated file digests, target, recipe, exact source obligation
   counts, empty assumption ledger and per-package environment. The reference
   interpreter runs with an empty PATH and evidence caching disabled. It
   must report the same Core digest, a completed run and no unknown checks.
2. [PE.lean](PE.lean) reads the complete file as a length and a little-endian
   integer. It checks the PE32+ layout, initialized sections, entry point,
   permissions, Kernel32 imports and DIR64 relocations. The separate
   [Python reader](pe.py) provides early diagnostics and mutation locations.
   Every reached PC fetches linked bytes through [Raw.lean](Raw.lean).
   [X86.lean](X86.lean) and [Arm64.lean](Arm64.lean) decode a restricted
   instruction set directly in Lean.
3. [Windows.lean](Windows.lean) models simultaneous instruction effects,
   register clobbers, stack alignment, tagged addresses, bounds, stream
   error flags, fresh allocation identities and eight Kernel32 imports. A branch,
   address or emitted byte requiring an unknown value stops the run.
   Unsupported instructions, malformed images and exhaustion of the
   step bound (4,096 for concrete runs) cannot establish a result.
4. [Entries.lean](Entries.lean) connects a successful file load and run to
   finite execution and uniqueness. The concrete execution proofs use
   `decide +kernel`. The symbolic execution proofs use `cbv` and `omega`.
   The [driver](refine.py) replays each module with
   `leanchecker` and checks the final axiom inventory against `propext`,
   `Classical.choice` and `Quot.sound`. Native evaluation of diagnostics
   such as the step counts supplies no theorem premises.

With `--mutations`, the audit changes the target, PE, Ofuda, policy, verdict
and obligation status. It also tries a wrong expected byte or status,
exhausted fuel, a malformed PE, an unsupported import, a trap at entry
and a changed linked string. The changed string must produce the matching
changed stdout. The generated `OutputTests.lean` adds 391 executable checks
per target across the seven writers. For each output of length *n*, these
cover zero progress, every uniform write limit from 1 through *n*, and
write failure after every prefix of length 0 through *n* − 1. These tests
supplement the six kernel-checked `mask` fault and short-write cases.
The unit suite adds loader, ABI, memory and provenance controls.

The model assumes a conforming loader, the modeled CPU and ABI behavior,
disjoint aligned memory regions, sufficient stack and the stated synchronous
Kernel32 behavior. The ISA definitions and OS contracts have no independent
proof against hardware or the Windows implementation. The comparison also
trusts the source verifier, receipt reader, Lean encoder and decoders, proof driver,
semantics of the two Lean Core fragments and Lean kernel. Concrete
comparisons additionally use the Rust interpreter. Hosted attestation
authenticates the producer and bytes. Proving the Lean fragments agree
with the full Core semantics, general compiler refinement,
additional instructions and additional imports remain open. The installed
compiler and verifier retain the S0 release rules.
