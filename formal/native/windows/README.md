# Windows PE entry refinement

The audit checks [ten verified packages](../../../docs/native-proof-tasks.md#windows-entry-refinement)
on x86-64 and ARM64. For each linked executable it starts at the PE entry
point and runs the program and its runtime. It proves the unique stdout,
stderr, exit status and sizes of any blocks still live at `ExitProcess`.
For all ten packages, Lean also evaluates the executable fragment of the
Core identified by the release Ofuda and proves agreement with the PE on
normal execution. Separate theorems describe the linked runtime's behavior
when the environment fails.

The [variable-read audit](Compiler.md#readers-with-a-variable-number-of-reads)
also checks an unreviewed regression with a second read only on one branch.
Its export and proof are separate from the ten packages.

## Portable self-hosted controls

Run these controls from the checkout root on a POSIX host with a C11
compiler, jq, shasum, unzip and xxd. The [package driver](../toolchain.sh)
checks the bootstrap snapshot digest and embeds this checkout's standard
library. Use one driver for all tests in a run. Prepare a fresh driver
after changing the standard library.

```sh
(
  set -eu
  work=$(mktemp -d)
  trap 'rm -rf "$work"' EXIT
  export MAKOTO_DRIVER="$work/driver"
  sh formal/native/toolchain.sh --prepare snapshot "$MAKOTO_DRIVER"
  for test in bundle_reader bundle_zip entry_sources projection pe_reader report_checks comparison; do
    sh "formal/native/windows/$test/test.sh"
  done
)
```

Each test freezes the package inputs and builds the checked executable
against that lock. The comparison includes [both schedule drivers](write_sources/README.md)
and compares the regenerated sources, table rows and test reports for
both architectures. The test fixtures contain synthetic PE images.
To replay the [PE loader checks](pe_reader/README.md) as well, run with
`PE_LEAN=required` and the pinned Lean toolchain on PATH. These controls
leave Windows execution, authentication and release qualification separate.

On native Windows set `KAMOTSU` to the [native producer](#build-the-tools-on-windows)
before running the scheduler tests or [checker.sh](checker.sh). The producer
builds each Makoto package and its relative dependencies in a temporary
directory. Run `sh formal/native/binding_controls/run.sh` to check the
staged Core reader, rejected package requests and binding results.

The standalone [approval check](approval.sh) runs before the producer build. It
reconstructs the delegated scope with the independent host serializer.
Qualification compares the external pin again with the Makoto policy
reader.

The Ubuntu refinement job also uses the self-hosted driver for
[provider cases](provider_cases/test.sh) and [SDK cases](sdk_cases/test.sh).
These two scripts take the built executable as an argument. With Clang,
the pinned Lean distribution and `leanchecker` on the path, run the
following loop in the same subshell after preparing the driver.

```sh
for observer in provider_cases sdk_cases; do
  package="formal/native/windows/$observer"
  sh formal/native/toolchain.sh "$MAKOTO_DRIVER" "$package" "$work/$observer"
  sh "$package/test.sh" "$work/$observer"
done
```

Both native Windows jobs still use the PowerShell entry points.

## Build the tools on Windows

Run these commands at the checkout root in the shell of Git for Windows.
`WINDOWS_CC` names the C compiler for the
[compiler adapter](../../../toolchain/host/windows/cc), here LLVM with the
Windows SDK. The first compiler comes from the bootstrap snapshot and the
[program build](../../../toolchain/driver/build.sh) does the rest. Choose a
directory that does not exist yet in place of `target/makoto` for another
build of the same checkout.

```sh
export WINDOWS_CC='C:/Program Files/LLVM/bin/clang.exe'
export CC="$PWD/toolchain/host/windows/cc"
mkdir -p target/toolchain
gzip -dc toolchain/seed.c.gz > target/toolchain/seed.c
test "$(sha256sum < target/toolchain/seed.c | cut -c1-64)" = "$(cat toolchain/seed.sha256)" &&
  "$CC" -std=c11 -O2 -Werror=return-type target/toolchain/seed.c -o target/toolchain/makoto-seed.exe &&
  sh toolchain/driver/build.sh target/toolchain/makoto-seed.exe target/makoto
```

The PowerShell commands below and in the linked guides use
`target\makoto\bin\kamotsu.exe` from this build. Keep `libexec` beside
`bin`, because Kamotsu starts its other programs from there.

## Reproduce locally

From a native Windows checkout, use Clang and LLD 20.1.8 at the Windows
recipe's paths under `C:/Program Files/LLVM/bin`. CI extracts those two tools
from the SHA-256-pinned upstream Windows package for each host architecture.
Different code generation can change the instructions and stack locations
that the proofs check. Use one frozen compiler throughout the gate.
Set `$arch` to `aarch64` on ARM64. Choose new export directories on each host.

```powershell
$arch = "x86_64"
python scripts/check-windows-release.py target\makoto\bin\kamotsu.exe $arch --proof-inputs target/windows-inputs/$arch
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
in the same source revision on the audit host. Install jq 1.7 or later,
OpenSSL 3, shasum, unzip and xxd. Put `lean`, `leanchecker` and `leanc`
from the [pinned toolchain](../../lean/lean-toolchain) on PATH.
The Linux CI job verifies the toolchain archive against
[its SHA-256](../../lean/lean-toolchain.sha256). Use fresh proof directories.

```sh
sh toolchain/driver/build.sh target/toolchain/makoto-seed target/windows-tools
sh formal/native/windows/pair_audit/build.sh target/toolchain/makoto-seed target/windows-tools/pair-audit
export KAMOTSU="$PWD/target/windows-tools/bin/kamotsu" MAKOTOC="$PWD/target/windows-tools/bin/makotoc"
export MAKOTO_WINDOWS_TOOLS="$PWD/target/windows-checkers"
export MAKOTO_DRIVER="$PWD/target/windows-driver"
sh formal/native/toolchain.sh --prepare snapshot "$MAKOTO_DRIVER"
REFINEMENT_LEAN=required sh formal/native/windows/refinement/test.sh
PE_LEAN=required sh formal/native/windows/pe_reader/test.sh
for check in host core_links receipt_checks qualification_cases bundle_zip bundle_reader review_policy release_gate comparison; do
  sh "formal/native/windows/$check/test.sh"
done
for arch in x86_64 aarch64; do
  sh formal/native/windows/refine.sh "$arch" --unsigned --mutations \
    --kamotsu "$KAMOTSU" --inputs "target/windows-inputs/$arch" \
    --output "target/windows-proofs/$arch"
  sh formal/native/windows/refine.sh pair-sweep "$arch" "target/windows-inputs/$arch/pair.exe" \
    --core-runner target/windows-tools/pair-audit \
    --statuses "target/windows-proofs/$arch/pair.status" \
    --report "target/windows-proofs/$arch/results.json"
  sh formal/native/windows/refine.sh writes "$arch" --inputs "target/windows-inputs/$arch" \
    --report "target/windows-proofs/$arch/results.json" --output "target/windows-proofs/$arch/writes"
  sh formal/native/windows/refine.sh diagnostics "$arch" --inputs "target/windows-inputs/$arch" \
    --report "target/windows-proofs/$arch/results.json" --output "target/windows-proofs/$arch/diagnostics"
done
sh formal/native/windows/compare_targets.sh target/windows-proofs --inputs target/windows-inputs --unsigned
cmp target/windows-proofs/x86_64/pair.status target/windows-proofs/aarch64/pair.status
```

The shell hosts build each Makoto checker with the program named by
`KAMOTSU`, from private copies of the packages. That also checks the
obligations of the checker, and an open one stops the host.
`MAKOTO_WINDOWS_TOOLS` names a directory that keeps those builds for the
following commands. Delete it after changing a checker or the standard
library. Without `KAMOTSU` the self-hosted driver builds the checkers on a
POSIX system and leaves their obligations unchecked. The hosts say so on
standard error. `MAKOTO_DRIVER` selects a prepared driver. Without it the
hosts prepare one from the bootstrap snapshot.

[checker.sh](checker.sh) runs one of these checkers and prints its answer.
The [provider scripts](../../../scripts/windows-crypto/fixture.py) use it.

`approval.sh scope` is the exception. It checks the delegated scope on the
producer before a compiler exists, so it runs no Makoto program. It
rebuilds the scope with jq and a SHA-256 tool. Qualification compares the
external pin again with the Makoto policy reader. Keep the two apart.

The [process host test](host/test.sh) replaces Lean and the Windows
programs with models. It checks which modules reach Lean, in which order
and with which source, and that each modeled failure stops the command. It
proves nothing about a module. It also starts the hosts with `bash` and
`dash` when they are installed. One case changes a digit of a reviewer
signature in both an archive and the signature file, so that only OpenSSL
can notice. Other cases repeat names in the signature files, stop the
interpreter and check the delegated scope. Set `CLANG` to a Clang that
targets Windows to check the service objects too. The
[observer](host/observer.c) makes the Kernel32 checks that a shell cannot.
It has compiled for both targets and still needs its first run on Windows.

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
The [cross-target host](compare_targets.sh) runs an independent
[Makoto report check](report_checks/src/main.mkt) for Core identities,
obligations, reference case counts, observations and scenario names.
In `proofs` mode the checker derives the expected modules from the local
plans. It compares write lengths and bytes with the parent output and
binds each diagnostic case to the required triggers and conclusions.
The [archive reader](report_checks/src/archive.mkt) checks the pinned
Lean toolchain and every local Lean file against the manifest. It hashes
the original report bytes. The [module check](report_checks/src/module_set.mkt)
also checks each static source against the checkout and requires all the
generated modules for the reported case and part counts. The
[literal reader](report_checks/src/literals.mkt) recovers the complete PE
bytes, frames and response rows. In `table` mode it walks the range files
in plan order, including the last partial range. See the
[portable controls](#portable-self-hosted-controls) for reproduction. The comparison
reconstructs the generated modules from the PE literals,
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

## Native process and I/O checks

On each Windows host, add `--pair-statuses target/windows-$arch.status` to
the release gate command above to launch the linked `pair.exe` once for
every input of length zero through two. The gate requires empty stdout
and stderr and the expected exit code for each process. It saves the
65,793 observed exit bytes in [model order](PairSweep.lean), with
two-byte inputs first, single bytes next and empty input last. Compare
this file byte for byte with the corresponding `pair.status` from the
Core and Lean model sweep. The gate also runs `kamotsu test --native` for
all ten packages. The seven writers declare 45 tests and examples.
The three byte and buffer fixtures declare ten more. All 55 cases must
run and agree with the interpreter.

All ten packages have sealed public declarations. The [octet contract](fixtures/octet/src/main.spec.mkt)
covers the wrap and EOF cases. The [pair contract](fixtures/pair/src/main.spec.mkt)
covers both writes and the wrapping difference. The [workspace contract](fixtures/workspace/src/main.spec.mkt)
specifies each visited prefix and preservation beyond it. Every visit
returns the sum of the original and replacement bytes in the prefix,
modulo 256. The recursive specification updates the current slot before
descending to smaller indices, which cannot read that slot. The examples
include a wrapping sum with a preserved tail. The full entry result of
36 follows from [workspace_core](WorkspaceSource.lean).

The [detached review tests](../../../toolchain/package-tests/review-windows-release.sh)
use separate copies with a two-reviewer policy. The PE audit continues to
use the strict verifier's unreviewed rehearsal records. Export fresh Ofuda
and Core files after any contract edit, even when the PE bytes are unchanged.

Run the [I/O checks](scheduler.sh) only on the trusted local export
produced by this host. This command executes the binaries. It checks the
host architecture, PE layout, Ofuda, verifier records and common toolchain
build before the first launch.

```powershell
$env:KAMOTSU = (Resolve-Path target\makoto\bin\kamotsu.exe).Path
sh formal/native/windows/scheduler.sh native-io --architecture $arch --inputs target/windows-inputs/$arch
```

The [17 Makoto cases](io_expectations/src/main.mkt) specify the exact
process exit code, stdout and stderr.
The driver probes the inherited handles directly with `ReadFile` and
`WriteFile`. A regular empty file gives a successful zero-byte read,
a pipe with no writer gives error 109, and access in the wrong direction
gives error 5.

| Programs | Standard handles | Expected observation | Runs |
| --- | --- | --- | ---: |
| `octet` and `pair` | Empty file or closed pipe on stdin | Exit 77 or 16 respectively, no output | 4 |
| `pair` | One zero byte then a closed pipe | Exit 249, no output | 1 |
| `octet` and `pair` | Write-only stdin | Exit 1 and the complete read diagnostic on stderr | 2 |
| `octet` and `pair` | Write-only stdin and read-only stderr | Exit 1, no output | 2 |
| Seven writers | Read-only stdout | Exit 0, no output | 7 |
| `workspace` | Write-only stdin and read-only stdout | Exit 36, no output | 1 |

These process checks sample the CPU, loader and synchronous handle
behavior together. They do not observe internal registers, heap liveness
or the number of calls. Allocation failure, error 38, short writes,
stalls and recovery remain covered by the machine model. The OS and
instruction semantics still rely on the [stated assumptions](#proof-and-assumptions).

## Windows SDK comparison for services

Run the [Makoto ABI audit](sdk_cases/src/main.mkt) using PowerShell 7.4 or
later on Windows with the SDK and Visual Studio C++ headers. Build Kamotsu
and Makotoc first. Both targets can be checked from
the same host. Clang defaults to `C:/Program Files/LLVM/bin/clang.exe`.
Use `-Clang PATH` or `-Kamotsu PATH` to select another installation.

```powershell
& ./formal/native/windows/sdk_cases/run.ps1 -Architecture x86_64
& ./formal/native/windows/sdk_cases/run.ps1 -Architecture aarch64
```

Clang emits LLVM IR separately for the freestanding
[service declarations](../../../crates/makoto-cgen/src/recipe/windows/services.c)
and for the SDK headers. Each target compares the lowered return and
argument types of all 76 service imports and 304 numeric observations.
These cover scalar widths and alignment, 14 record layouts with field
sizes and offsets, and selected constants from the declarations and
call sites. The SDK probe sets `FD_SETSIZE` to one to match the single
socket passed in each set. Changes to a sampled call site can require an
update to the corresponding [source pattern](sdk_cases/abi.tsv). Each
`%` captures one integer. The second column fixes the expected occurrence
count and the last columns give the SDK expressions in capture order.

Run `sh formal/native/windows/sdk_cases/test.sh` with Kamotsu and Clang on
the path for host controls. The script compiles the freestanding probe for
both MSVC targets, changes signatures, offsets, declarations and import
lists, and checks the reported differences. Its second IR file is derived
from the first. Only the Windows run uses independent SDK headers.

This maintainer check compiles probes without linking or running them.
The freestanding services build uses neither the audit nor the SDK headers.
LLVM opaque pointer types do not establish pointee compatibility. The
audit checks the listed layouts separately and makes no claim about
service semantics or native execution on a cross target.

## Services scheduler

Run the [native controls](scheduler.sh) on each Windows architecture with
the release Clang and its sibling LLD. The [probe checker](io_expectations/src/main.mkt)
compares the ordered scheduler history, file contents, link identity and
exit status. It also supplies the 22 path cases. The
[model test](scheduler_cases/README.md) builds the separate
[io_cases](io_cases/src/main.mkt) from the checkout with Kamotsu.
Makoto generates the ten publication cuts, four incorrect publication runs,
59 accepted histories and 924 controls. The refinement host uses the
pinned Lean and `leanchecker` to replay all 38 distinct trace witnesses.
The same test builds [coff_cases](coff_cases/src/main.mkt) and reads the
eight fixed code sections from the scheduler and clock models. Makoto
constructs two COFF fixtures per architecture, the clock edit locations
and Lean equalities for every original section. The independent Makoto
[object readers](coff_checks/src/main.mkt) check the four fixtures and
reject 337 changed clock cases and
246 changed scheduler cases. These offline tests do not execute COFF code.

```powershell
$env:KAMOTSU = (Resolve-Path target\makoto\bin\kamotsu.exe).Path
sh formal/native/windows/scheduler.sh --architecture x86_64
sh formal/native/windows/scheduler.sh --architecture aarch64
sh formal/native/windows/scheduler.sh machine --architecture x86_64
sh formal/native/windows/scheduler.sh machine --architecture aarch64
```

On a POSIX audit host, use the driver prepared for the
[portable controls](#portable-self-hosted-controls).

```sh
SCHEDULER_LEAN=required sh formal/native/windows/scheduler_cases/test.sh
```

The [test process](scheduler.c) runs the production scheduler with a single
worker. The [file transfer and publication checks](FileIO.md) use a private
pipe for eight transfers, including cancellation between checking the task
and submitting I/O. The resolver controls cover cancellation, an answer
arriving during cancellation, a failed wait and a direct lookup failure.
Both cancellation paths must observe completion and return `-ECANCELED`.
Only the successful answer requires freeing. The probe records the order
of operations for both tasks. Lean replays all 38 distinct accepted histories
and the tests check dropped and reordered events. The ordinary
[loopback tests](../../../crates/makoto-cgen/tests/runtime/windows-net.h)
exercise real Winsock resolution.

The [scheduler model](Scheduler.lean) distinguishes one task among any
finite number of peers. For every finite interleaving, worker permits
plus running threads are conserved. Starting from idle tasks, the running
count cannot exceed the initial permits. Cancellation stays set and
prevents new disk registrations. An unregistered task cannot receive a
disk interruption before its next registration. A pending lookup must
observe completion before its task re-enters a worker.

For `mk_rt_yield`, the [object audit](coff_checks/src/main.mkt) checks the
entire compiled function, worker storage and call relocations on both
architectures. [SchedulerMachine](SchedulerMachine.lean) executes its
instructions under modeled semaphore, sleep and exit calls. It covers a
disabled worker pool, both semaphore outcomes and both wait outcomes.
The history proof allows other tasks to run and cancellation to arrive
between release and reacquisition. This uses a fixed relocation layout
and a stable worker handle.

The model treats semaphore operations and critical sections as atomic.
It assumes the task and thread identities are paired correctly and the
modeled transitions describe the C execution. It proves neither that
correspondence nor fairness, timely completion or driver behavior.
[CancelSynchronousIo](https://learn.microsoft.com/en-us/windows/win32/api/ioapiset/nf-ioapiset-cancelsynchronousio)
can miss submission. A pending transfer then waits on both events, requests
targeted cancellation when needed and drains the request before reusing
the slot. The service keeps the actual result and leaves cancellation set. A pending
[GetAddrInfoExW](https://learn.microsoft.com/en-us/windows/win32/api/ws2tcpip/nf-ws2tcpip-getaddrinfoexw)
keeps the request storage alive until its event signals.

The directory controls check both a writable directory and a second
handle that prevents opening it for write. Enumeration still works with
the read-only fallback. A successful sync requires a successful
[FlushFileBuffers](https://learn.microsoft.com/en-us/windows/win32/api/fileapi/nf-fileapi-flushfilebuffers)
call. [FileIO.lean](FileIO.lean) proves offset, cursor and staged publication
properties under explicit data and directory barrier assumptions. The
process termination probes keep the operating system running.

## Argon2id cost arithmetic and permutation

See [Crypto.md](Crypto.md) for all nine operations, including the ChaCha20
block proof and the linked BLS scalar predicate.

After the [Windows provider build](../../../docs/windows-services.md#static-tls-and-cryptography),
run the [C comparison](provider_cases/run.ps1) on each native architecture. It reads
the cached source archive under `target/windows-crypto/sources` and checks
the SHA-256 against [providers.json](../../../crates/makoto-cgen/src/recipe/windows/providers.json).
It also checks the audited OpenSSL `argon2.c` and Makoto
[host function](../../../crates/makoto-cgen/src/host_crypto.c) hashes.

```powershell
& ./formal/native/windows/provider_cases/run.ps1 -Architecture x86_64
& ./formal/native/windows/provider_cases/run.ps1 -Architecture aarch64
```

The [Lean model](Argon2.lean) covers the scalar cost guard after length
checks and the equal-segment calculation. It proves that every accepted
32-bit memory cost rounds down to the largest fitting multiple of four
times the number of lanes, with at least two blocks per segment and no
32-bit wrap. For all sixteen-word inputs it proves that the modeled
in-place permutation agrees with the integer formula and parallel
column and diagonal operations of [RFC 9106 §3.6](https://www.rfc-editor.org/rfc/rfc9106.html#section-3.6).

```sh
KAMOTSU="$PWD/target/makoto/bin/kamotsu" sh formal/native/windows/provider_cases/test.sh
```

The [test](provider_cases/test.sh) uses the pinned Lean and `leanchecker`.
It compares Lean with an independent [Makoto calculation](provider_cases/src/argon.mkt) for 144 boundary
cases and 36 permutations. The Windows probe checks those same vectors
by compiling the selected C fragments and compares all eight in-place
index tuples with Lean. This relies on the manual C model, the fragment
extraction and normal unsigned C semantics. It does not establish binary
correspondence, OpenSSL parameter dispatch, block addressing, the full
hash or any security or timing property.

## Byte order and Windows clock contracts

[ByteOrderTests.lean](ByteOrderTests.lean) checks x86-64 `BSWAP r32` and
ARM64 `REV Wd,Wn` in the instruction decoders and executor. Its arithmetic
theorem reverses any four low bytes and ignores arbitrary high bits.
The [Makoto control](byte_order.mkt) builds the operands and compares the
results. A [native shim](byte_order.c) executes the corresponding register-zero
encoding on each host. On Windows, run this in Git Bash with the pinned
Clang installation, using `aarch64` on ARM64.

```sh
sh formal/native/windows/byte_order.sh --windows x86_64
```

Windows uses a [generated snapshot](byte_order.inc) containing the test
and the portable subset of the seed runtime it needs. After
[bootstrapping](../../../toolchain/README.md#start-without-rust) on POSIX,
run `sh formal/native/windows/byte_order.sh` to compare the snapshot byte for
byte, reject an unbound identity function and test the host instruction.
Set `SEED` to use another compiler. After changing the Makoto control,
use `--emit` to print the updated snapshot for review.

The 196,608 cases cover every two-byte port value in three positions or
patterns. They also check that the upper 32 bits of the destination clear.
The Lean-enabled unit suite checks the arithmetic and decoder controls.

[ClockContracts.lean](ClockContracts.lean) takes a 64-bit Windows file
time and proves the signed range and floor conversions used for Unix
milliseconds and seconds. Agreement assumes a common sample. The steady
clock proof assumes ordered tick counts within a single interval between
wraps of the 63-bit mask.

With the same checkout build of Kamotsu, run
`sh formal/native/windows/scheduler.sh clocks --architecture x86_64`
and repeat for `aarch64`. The [object check](coff_checks/src/main.mkt) compares the six
Clang 20.1.8 COFF functions and nine relocations with the inputs to
[ClockMachine](ClockMachine.lean). The Lean tests execute the relocated
instructions symbolically for every 64-bit sample. This assumes the modeled
calls, register and stack state, and a fixed layout for the relocations.
It does not cover arbitrary linked layouts or the host clock implementation.
The [scheduler and clock tests](scheduler_cases/README.md) above check
the fixed object layouts on hosts without a Windows SDK.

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

Set `KAMOTSU` to the compiler built from this checkout for both production
and verification. The [Makoto checker](build_identity/src/main.mkt)
reads the hosted runner identity and hashes each regular file at the export
root. It refuses nested entries and links. On Windows the [producer](build_identity/create.ps1)
runs `build_identity create ARCH DIRECTORY` to write `provenance.json`
exclusively. On verification `build_identity directory` regenerates the
manifest from the expected identity and observed files. The [host adapter](receipt.sh)
executes the checker's `gh` command and returns its fresh reply to Makoto for
the certificate and subject checks. Run
`sh formal/native/windows/build_identity/test.sh` from the repository root
to check the exact bytes and policy against the recorded fixture offline.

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
The [final qualification](../../../docs/windows-services.md#ci-and-release-archives)
also binds the reviewed archives, sealed specifications, machine inputs,
eight proof report digests and named conclusions across both hosts.
The separate `windows-reader` input and its archived proof are bound
as an unreviewed regression. Production requires separate operator signatures.

Run `sh formal/native/windows/qualification/test.sh` for the offline controls.
Run `sh formal/native/windows/release_gate/test.sh` to check the eleven
native suite counts and all 65,793 input prefixes against an independent
status sequence. The [producer gate](release_gate/src/main.mkt) checks
the actual Windows process results in groups of 256, then checks the
last 257 single-byte and empty inputs. The [delivery checks](release_gate/src/delivery.mkt)
compare every reproduced file, including witnesses, before accepting a
reviewed subject. The portable test supplies local observations.

Run `sh formal/native/windows/review_policy/test.sh` with OpenSSL 3 to
exercise the [TOML policy reader](review_policy/src/main.mkt). It checks
the six operator policies, both excluded fixture keys, reviewer identities,
thresholds and transport encoding. OpenSSL verifies the disposable test
signatures. The production host independently verifies each selected
Ed25519 signature on the exact subject bytes.

The [release exporter](bundle_zip/README.md) uses Makoto to enumerate the
release, compress each member and write the ZIP exactly once. Run
`sh formal/native/windows/bundle_zip/test.sh` for both ZIP creator fields,
independent extraction, multiblock payloads and refusal to overwrite an
existing archive. Verify an attested archive directly. Recompressing the
same inputs with another encoder can change the archive digest.

The review-policy command checks [reviewed bundles](review_policy/src/bundles.mkt)
for `gate`, `octet`, `crypto` and `tls`. The [lock reader](review_policy/src/locked.mkt)
requires a unique ID for every obligation, its exact goal and the pinned
portfolio. It checks the integer Ukehi rule version (1 or 2) and compares
the kernel name, version and build in `[toolchain.kernel]` with the Ofuda
object. The version in that table is a string. Lock format 1 pins compiler
`0.1.0` even when the Ofuda names language `0.2.0`. The bundle tests check
both rule versions and reject changed fields and types in either file.

The [native ZIP reader](bundle_reader/README.md) rejects duplicate
names, invalid paths and mismatched headers. The host independently
decodes every member in directory order with `unzip`.
The ordered names, lengths and digests must agree before the host passes
the bytes to the policy checker and verifies the signature.

Run `sh formal/native/windows/qualification_cases/test.sh` for the cross-target
archive checks. The [fixture builder](qualification_cases/src/archive.mkt)
creates three reports per architecture with a total of 616 Lean files.
It uses separate synthetic entry observations and schedule cases, the actual
checkout sources and the pinned Lean toolchain. The checks exercise all four
review modes and reject edited proof sources, stale parent reports, a changed
producer, reordered goals and unsealed specification bytes. A local `gh`
stand-in checks the attestation command and failure path without contacting
GitHub. Those controls exercise the shell process hosts.

The [source comparison](qualification/src/claims.mkt) retains ordered goals
and nested metadata while removing the host-specific build fields, per-goal
evidence and the final provider component digest. The [proof inventory](qualification/src/proofs.mkt)
takes reports from the checked archive reader. The [qualification command](compare_targets.sh)
uses `--qualify` to collect both archives, check signatures and pass the
observations to [Makoto](qualification/src/main.mkt) for comparison and publication.
The offline controls exercise these projections with fixture data. They cannot
authenticate a release.

## Correspondence with the released Core

The [translation validators](Compiler.md) check the connection from canonical
Core bytes to each entry theorem and derive agreement between accepted
translations. The proof covers the supported source and writer fragments.

The [entry driver](refine.sh) runs the [Core export](core_links/links.sh)
with the evidence cache disabled. It looks for `makotoc` beside `kamotsu` unless given
`--makotoc PATH`. The [entry generator](entry_sources/src/main.mkt) builds
the observations and Lean declarations for each image, the 32 eight-byte
coverage blocks, their joined stream theorem and the writer prefix checks.
The [reader command](refine.sh) uses the same generator for its
[input declarations and branch selection](entry_sources/ReaderInput.lean.in).
The [reader checker](reader_plans/src/main.mkt) checks the dependency
transcripts, regenerates the two-read proof from the verified inputs and
compares the full archive. Only Lean sources, the toolchain pin, the
Core and the report may appear in the archive.

[Core binding](projection/src/main.mkt) removes the command's final
newline and requires the domain-separated digest of the canonical bytes to
equal the verified Ofuda's Core identity. The entry archive retains these
bytes in `core/<package>.json`. The two schedule jobs read the same archive.
The projector supplies module and theorem names with `--plan reader` or
`--plan writer`. Its `--programs MODEL ENTRIES CORE_DIR` command checks
the ten-file inventory and the digest and encoding of each selected
program before returning the corresponding Lean module. Run
`sh projection/test.sh` from this directory to check both models,
the byte-level bindings and their rejection cases.
Run `sh core_links/test.sh` to exercise the compiler boundary with a
local stand-in. The [comparison](core_links/src/main.mkt) reads the
checkout specifications through `std::file_manifest::hex_rows` and
checks the two program modules, ten release theorems and seven writer
sources against a fresh reconstruction. It compares both targets'
Core bytes before returning them. The [reader controls](reader_plans/test.sh)
exercise the 86-file archive separately.
Each schedule report's `core_theorems` field identifies the evaluation
results. Its `release_theorems` field names the byte-level entry results.
The `contract_theorems` field names the combined [public contract and
translation results](Compiler.md#public-function-correctness). The
contract proofs cover all 14 public functions in the ten packages.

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
The host checks canonical JSON bytes before passing them to the Makoto
[projector](projection/src/main.mkt). The [proof generator](core_sources/src/main.mkt)
uses the [Core tree renderer](../core_tree/src/core_tree.mkt) shared with
the S1 loan checks. The host stages both packages in a fresh directory
before building. The generated JSON tree and candidate translation occur
only in proof terms.

* For `octet`, `pair` and `workspace`, the byte and buffer projection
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
* For the seven programs without input, the writer projection
  emits `WriterPrograms.lean`. The [writer evaluator](CoreWriter.lean)
  checks integer ranges, division toward zero, shifts, array accesses, loop
  heads, calls, mutable argument updates and the bytes from the print
  intrinsics. Each generated `<Package>Source.lean` proves that the output
  of Core is the concatenation of the linked chunks. It combines this fact
  with the machine proofs for arbitrary write replies and successful writes.

The projections preserve function and local indices. They check operand
types, call signatures, effects and mutable arguments in these fragments.
The byte and buffer decoder also checks the origin of bounds checks. The
general typing, initialization, ownership and ghost erasure rules remain
frontend assumptions. Unsupported executable forms stop generation.
A checked fault or exhausted execution bound prevents a successful
evaluation theorem.

### Execution at arbitrary depth

The [common proof](CoreRefinement.lean) and the two fragment proofs
establish that increasing the depth bound preserves every successful
execution. The induction covers every statement, including both the
callee and the continuation of a call. `Returns` means the evaluator
succeeds at some finite depth. Its result is unique. A release still
needs a successful computation at depth 128 for the byte and buffer
fragment or 512 for the writers.

Each generated `*_release` theorem concludes `RefinesEntry` for the
decoded program and the linked PE. This retains the original `Agrees`
proof and relates the unique result to machine execution in both directions.

* The [byte and buffer proof](SourceRefinement.lean) shows that a
  successful execution leaves exactly the input after dropping the
  recorded number of reads. An EOF attempt counts as a read. On each
  prefix of the normal event stream, the PE completes with an observation
  if and only if the prefix supplies enough events and the observation
  matches the Core result.
* The [writer proof](WriterRefinement.lean) shows that the initial output
  remains a prefix of the final output, even across calls and loops.
  With successful writes, a byte sequence and status are a Core result
  if and only if the PE produces them with no stderr or live blocks.
  On an arbitrary write schedule the theorem applies `writeOutput` to
  the linked chunks. This describes failures outside the normal Core
  assumptions.

The depth and stream properties hold for arbitrary programs in these
two fragments. Applying the PE equivalences requires the corresponding
entry proof. The release drivers check it for each linked program.
Given two such proofs for the same decoded program, `same_prefixes`
gives identical observations on each input prefix with the same read
count. For writers, `same_schedules` establishes equality for any shared
schedule with the same linked chunks. Under successful writes,
`same_success` allows the images to use different chunks and different
schedules. These are implications in Lean. The cross-target script
separately compares the archived inputs and proofs.

For the frame counts below, the archive inventory is 652 Lean files
per target, with 68 entry files, 311 writer files and 273 diagnostic
files. Use the matching source revision to compare older archives.

### Full interpreter checks

With `--core-runner`, [`refine.sh pair-sweep`](refine.sh) first has
`makotoc emit-core` print each of the ten programs. `makotoc` proves a
package, or replays its stored proofs, before it prints Core. The script
then passes the programs and the entry report to the
[interpreter audit](pair_audit/main.mkt) as `--suite results.json CORES`.
The audit does not look at proofs. It requires well-formed Core with the
digest of the report, and checks the output, status, contract results, read
count and unread bytes of each run.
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
The [Makoto checker](pair_checks/src/main.mkt) computes the digest and
renders the Lean source directly from the PE bytes. The [driver](refine.sh)
checks the digest against the supplied report, checks local model hashes
and compiles the model. With `--core-runner` the checker compares all
65,793 exit statuses with the [reference interpreter](pair_audit/main.mkt).
`makotoc` proves the package before it prints Core for that runner, which
requires the released Core digest and checks for exactly two one-byte
reads, empty output and no failed or unknown contract checks on each input.
The saved `pair.status` contains one byte per case, ordered by two-byte
inputs in lexicographic order, then one-byte inputs in increasing order,
then empty input. The sweep is a regression test.
The kernel proofs use no premise from either evaluator's status sequence.

## Write schedules

The [Makoto schedule driver](write_sources/README.md) splits Core stdout
at the linked `fwrite` lengths, validates the response table, emits
indexed frames and joins the checked ranges. It also prepares the
diagnostic proof modules and constructs both reports. The
[process host](refine.sh) invokes Lean, its checker and the compiled
enumerator. The [archive comparison](compare_targets.sh) regenerates
the sources from stored observations. A fully regenerated proof archive
must still pass Lean replay. The emitter can combine adjacent source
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

The [comparison tests](comparison/test.sh) run offline on a POSIX host
with the [prepared driver](#portable-self-hosted-controls), jq, xxd and shasum.
They use [diagnostic_cases](diagnostic_cases/src/main.mkt) to generate
synthetic write schedules and check the 65 expected control modules for
each architecture. The same package checks all 17 I/O expectations above
and supplies six probe runs, including mismatched producer builds and
incorrect process observations. These tests use synthetic PE inputs.
The native I/O command above still needs a local Windows export.

```sh
sh formal/native/windows/comparison/test.sh
```

The [diagnostic driver](write_sources/src/controls.mkt) starts at the linked PE entry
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

The [pair proof generator](pair_sources/src/main.mkt) covers four paths for each nonfatal
read. A byte stays symbolic, and explicit EOF and errors 38 and 109 have
separate proofs. This covers 259 × 259 nonfatal event pairs. The
[normal proof](PairNonfatal.lean) applies when both allocations succeed.
A fatal error can be any other 32-bit code. The first-read failure theorem
also accepts an empty suffix.

Both [diagnostic generation](write_sources/src/controls.mkt) and
[archive comparison](compare_targets.sh) use the Makoto package to render
the terminal, stability, arrival and coverage modules. Set `KAMOTSU` as
shown above for both commands. Lean checks the generated statements and
their dependencies during generation. The archive check separately
regenerates the sources from the PE and the response tables.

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

## Observations across inputs and writes

[Source.RefinesEntry.replace_unread](SourceRefinement.lean) transfers an
entry observation to a different unread suffix when the successful reads
are supplied by the preserved prefix. The proof preserves the return
value, heap and read count. An [EOF control](CoreSourceTests.lean) shows
why supplying an extra byte at an observed end of file can change the result.

[Writer.RefinesEntry.observed_bytes](WriterRefinement.lean) relates output
to the original sequence of chunks. Each contributes a prefix in order,
possibly empty. A [failed write](CoreWriterTests.lean) can drop the end of
one chunk and still allow a later chunk to reach stdout. The entire output
is an ordered sublist. The status agrees and stderr and the live allocation
list are empty. Both results depend on the stated entry refinement.

## TLS admission

[Tls.lean](Tls.lean) characterizes active streams over finite handshake
histories. A failed wait closes the stream. In server mode, requiring
client authentication entails a present, verified peer and a configured
protocol list requires a matching selection. The [test](tls_cases/test.sh)
compiles the production admission function and checks its answers against
the Lean definition for all four roles and 64 sets of facts per role.
The terminal theorems hold after any number of ready waits. Run the unit
suite with a C compiler, `xxd`, `shasum`, pinned Lean and its `leanchecker`.

```sh
KAMOTSU="$PWD/target/makoto/bin/kamotsu" sh formal/native/windows/tls_cases/test.sh
```

On each Windows host the [probe](tls_probe.c) links the exact `tls.obj`
from the provider lock. Eight setup controls check the Windows ROOT URI,
verification flags, role selection and error propagation. The test also
changes the URI in a disposable object and requires the probe to detect it.
The [loopback tests](../../../scripts/windows-crypto/check-tls.py) check
that an environment-supplied issuer is refused and that the explicit-CA
client can still use it. They install no roots in Windows.

The probe supplies OpenSSL and scheduler responses for
every read/write prefix of length 0 through 4 followed by success, provider
failure, read/write cancellation or read/write timeout. It checks the call
order, wait direction, deadline, stream state and return code. The
[Makoto driver](tls_cases/src/probe.mkt) stages both objects and generates
the argument lists for the [MSVC launcher](../../../scripts/windows-crypto/check-tls.py).
Run it with `--architecture ARCH --trace-output FILE`. The [checker](tls_cases/src/main.mkt)
requires the edited probe to exit with status 2, empty stdout and the ROOT
URI diagnostic. It checks all 47,616 outcomes against the table checked on
the Lean host before creating the report exclusively. The bundle reader
regenerates the complete report from the adapter source, header and provider lock. Set `KAMOTSU`
to the absolute path to a compiler built from this checkout.

The [retry check](tls_cases/src/retry.mkt) compares the x64 and ARM64 blocks and
their five calls per target with the locked COFF object.
[TlsRetry](TlsRetry.lean) checks branch targets and proves the terminal
result for arbitrary finite retry histories between setup and cleanup.
[TlsMachine](TlsMachine.lean) decodes those instructions, explores both
successors of each conditional jump and checks the retry arguments and
live registers at the back edge. The resulting call trace and status
agree with the retry model for arbitrary finite response histories. This
assumes the entry register layout, the modeled effects of returning calls
and their ABI, including preservation of nonvolatile registers. The native
histories remain bounded. The surrounding setup and cleanup, network
progress and the library's certificate checks remain outside this proof.

## Proof and assumptions

1. [Receipt binding](receipt_checks/src/main.mkt) checks the strict verifier verdict, both
   domain-separated file digests, target, recipe, exact source obligation
   counts, empty assumption ledger and per-package environment. The reference
   interpreter runs with an empty PATH and evidence caching disabled. It
   must report the same Core digest, a completed run and no unknown checks.
   The [host adapter](receipt.sh) reads specifications without translating
   line endings and captures both streams from that invocation. Use
   `KAMOTSU` from this checkout. Run `sh formal/native/windows/receipt_checks/test.sh`
   at the repository root to replay the offline receipt and transcript controls.
2. [PE.lean](PE.lean) reads the complete file as a length and a little-endian
   integer. It checks the PE32+ layout, initialized sections, entry point,
   permissions, Kernel32 imports and DIR64 relocations. The separate
   [Makoto reader](pe_reader/README.md) provides early diagnostics and mutation locations.
   [Makoto](pe_cases/src/main.mkt) renders the proposed image from those
   observations. Lean checks `parsed_eq` against the original PE before
   the symbolic proofs can use it. The [loader tests](pe_reader/loader.sh)
   exercise both readers on four accepted layouts and 28 rejected inputs
   per architecture. They also check that moving the proposed entry point
   invalidates the equality.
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
   The [driver](refine.sh) replays each module with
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
