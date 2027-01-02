# Native Windows services

The Windows x86-64 and ARM64 hosts build and verify 0.2 executables with a
runtime grant in the package manifest and the corresponding capabilities
in policy. Use the [native Windows build tools](../README.md#build-from-source).
The release compiler and verifier use the same pinned LLVM installation.
The console and freestanding services recipes require no Windows SDK or C
runtime library at release time. The optional static provider has its own inputs.

The console recipes retain their original Kernel32 import list. For a
program needing the services runtime, Kamotsu selects `cc-windows-x86_64/2`
or `cc-windows-arm64/2`. These recipes measure the base recipe, compile
flags, ABI headers, runtime sources, import definitions and linker arguments.
The Ofuda records `windows-host-runtime/1`. Direct system calls from the
generated object are refused. The [PE reader](../toolchain/recipe/rc_pe.mkt)
checks the named imports separately for Kernel32, Ntdll, Advapi32, BCrypt,
Shell32 and Winsock. Windows supplies the loader, system DLLs and services.

## Behavior and limits

- Each task owns a Windows thread. A semaphore limits active workers.
  Joining, parking, sleeps, blocking file transfers and socket waits release
  the worker. A spawned task can cancel itself while another task waits
  for its result. Cancellation stays visible to later waits. Self-join is
  invalid. A join reserves the result and excludes another join or detach.
  Cancellation requests stop pending name resolution and wait
  for its completion before releasing the address buffers. Regular file
  transfers have individual completion events and explicit offsets. A
  pending transfer observes cancellation even if it arrived during submission.
  The issuer requests `CancelIoEx` for that exact operation and waits for
  completion before releasing the buffer. A driver can delay completion
  and a cancelled request can still succeed. Check the
  result before retrying a write. The initial task and all spawned
  tasks use the configured stack reservation with space for a guard page.
- File operations accept UTF-8 paths. Use an NTFS volume. The runtime rejects
  embedded NULs, UNC and device prefixes, named streams and final reparse
  points on open. Modes 0–5 require trusted parent directories. File handles are
  opaque and never reused. Private reads require the caller to own the file
  and reject grants to other identities. Creation uses a protected user DACL.
  Directory enumeration uses a handle cursor. Directory opens request
  write access for `FlushFileBuffers` and fall back to read-only enumeration
  on access, sharing or write-protection failures. `os_sync` propagates
  flush errors. New persistent files request write-through. The
  [publication audit](../formal/native/windows/FileIO.md) covers eight
  process termination points and two flush failures. Power-loss recovery
  depends on the filesystem and storage honoring the modeled barriers.
- Use `os_open` mode 6 for an existing regular file or mode 7 for an existing
  directory when every component must be free of links. Use one separator
  throughout, for example `C:/data/input` or `C:\data\input`. A leading
  slash or backslash without a drive starts at the current drive root.
  Trust the local drive mapping, including any drive aliases. The
  [component walk](../formal/native/windows/FileIO.md#opening-without-links)
  keeps each parent open until the next lookup completes. A reparse point
  returns `-40`, a non-directory in a directory position returns `-20` and
  an invalid spelling returns `-22`. This does not prevent hard links.
- Windows returns `-95` for `os_file_stat`, `os_path_stat`, `os_harden_process`,
  `os_signal_wait` and `os_unix_connect`. Do not infer POSIX ownership or
  mode bits from a Windows security descriptor.
- TCP supports IPv4 and IPv6. Listeners use `SO_EXCLUSIVEADDRUSE`. Connect
  attempts share one timeout after name resolution. Socket waits check
  deadlines, cancellation and concurrent close. Random bytes use
  `BCryptGenRandom`. TLS and crypto operations select the separate provider.
- Arguments and the immutable environment snapshot use UTF-8. Environment
  names match byte for byte. Windows drive pseudo-variables are omitted.
  In `kamotsu test --native`, the interpreter and the executable see the
  same empty arguments and environment unless `--world` supplies them.
  This keeps the case selector and Windows-provided process variables
  out of tests. Normal programs read their own process inputs.
  Time operations use the Windows system clock and monotonic tick count.

## Reproduce on each native host

Follow the [Windows build instructions](../formal/native/windows/README.md#build-the-tools-on-windows)
for Kamotsu and `makotoc`. Set `$bin` to their directory. The portable C tests
of the back end and the checks of the Windows recipe that need no Windows
tools run on macOS and Linux.

```sh
sh toolchain/check-tools.sh target/toolchain/makoto-seed cgen recipe
```

The release recipes and freestanding ABI tests require the pinned tools in
`C:/Program Files/LLVM/bin`.

Run these commands in a disposable checkout. Select `aarch64` for Windows
on ARM64. Keep the same compiler executable for each complete sequence.

```powershell
$arch = "x86_64"
$bin = "target\makoto\bin"
$env:KAMOTSU = (Resolve-Path "$bin/kamotsu.exe").Path
sh formal/native/windows/scheduler.sh --architecture $arch
python -B scripts/check-windows-services.py --kamotsu $bin/kamotsu.exe --architecture $arch --observer $bin/makotoc.exe
```

The C ABI regression is the part `windows_services` of
[the recipe checks](../toolchain/recipe/check.sh). It
builds the client twice, compares PE bytes and checks
import restrictions. On Windows it also runs the client against real files,
clocks, tasks and TCP sockets.
The same part builds a generated program with four workers, each of which
updates a shared mutex payload and a shared atomic 1,000 times, in checked and
release mode. Both totals must equal 4,000. Its C is in
`toolchain/recipe/cases/contention-checked.c` and `contention-release.c`, and
[the back end checks](../toolchain/cgen/check.sh) compare those files with what
the emitter writes. The program has not run on Windows yet. Only a Windows host
starts it.
The package gate checks `gate`, a file and process-input fixture
and `echo`. An additional unreviewed run of `host_additions` exercises
modes 6 and 7, IPv4 and IPv6 listeners, `TCP_NODELAY` and the unsupported
POSIX operations. The gate verifies the Ofuda, executes each PE, rejects changed
evidence, moves the initial build aside and compares every locked release
file. These are unreviewed S0 releases with source proof replay and a
trusted native rebuild. The separate [entry proofs](../formal/native/windows/README.md)
cover the ten console fixtures. They do not establish service implementation
correctness.

## Static TLS and cryptography

Use this path for a 0.2 package with a runtime grant and TLS or crypto host
operations. It selects `cc-windows-x86_64/3` or `cc-windows-arm64/3`.
Normal console and services programs still use their existing recipes, even
when the provider is configured.

Provision from a trusted checkout using Python 3.11 or later, Visual Studio
2022 or 2026 C++ tools for the target, a Windows SDK and the LLVM installation
described above. Use `aarch64` on Windows ARM64. The
[supplier lock](../crates/makoto-cgen/src/recipe/windows/providers.json)
pins OpenSSL 3.5.10, blst 0.3.17 and the portable Perl and jom tools by
SHA-256. The [builder](../scripts/windows-crypto/build.py) verifies each
download before extraction, including cached files. All outputs stay in the
checkout. The SDK and MSVC installation are trusted provisioning inputs.
Where available the builder prefers MSVC 14.44 and SDK 10.0.26100.0.
It prints the selected compiler and library paths before building.

```powershell
& ./scripts/windows-crypto/setup.ps1
```

The [setup script](../scripts/windows-crypto/setup.ps1) selects the OS
architecture, builds the provider, recompiles the bridge to check the bytes
and sets `MAKOTO_WINDOWS_CRYPTO` in the current session. For an existing
cache use `-Offline`. Add `-Check` to compare a complete rebuild with
the installed inputs. To exercise the provider with a Windows build of Kamotsu
in `$bin` run

```powershell
$arch = Split-Path $env:MAKOTO_WINDOWS_CRYPTO -Leaf
python -B scripts/windows-crypto/check-provider.py --architecture $arch --kamotsu $bin/kamotsu.exe
& ./formal/native/windows/provider_cases/run.ps1 -Architecture $arch
python -B scripts/windows-crypto/check-crypto.py --architecture $arch --kamotsu $bin/kamotsu.exe
python -B scripts/windows-crypto/check-tls.py --architecture $arch --kamotsu $bin/kamotsu.exe
$env:KAMOTSU = (Resolve-Path "$bin/kamotsu.exe").Path
python -B scripts/windows-crypto/check-tls.py --architecture $arch --trace-output target/tls-trace.json
```

Use `--offline --check` on the builder and `--check` on the staging command
to reproduce and compare an existing installation. Use the same absolute
checkout path, SDK and MSVC version. MSVC records object paths in archive
members. The TLS test uses a separate OpenSSL 3 CLI for temporary loopback
certificates. Pass its path with `--openssl` if automatic discovery fails.

### What the release binds

The [inventory](../scripts/windows-crypto/stage.py) names the target,
source pins, bridge and ABI sources, three objects, three provider archives,
three static CRT archives and six SDK import libraries. The compiler
regenerates `provider.lock` from a fixed file list. `plan --release
--resolve-tools` shows the inventory digest in the provider's `headers`
field and the individual file hashes in `libraries`. Review the plan and
use `--expect-plan` to pin the chosen inputs. A lock shipped with binaries
does not establish their provenance. Rebuild them from trusted inputs or
compare the plan against an independently approved digest.

Kamotsu checks each file again when copying it into a private link stage.
The [recipe](../toolchain/recipe/rc_win_provider.mkt) uses the
static CRT entry, separate names for freestanding I/O and allocation, and
an explicit link list with default libraries disabled. Winsock imports are
generated by name. The PE reader checks the extra [DLL and symbol pairs](../crates/makoto-cgen/src/recipe/windows/provider-imports.txt)
and load configuration only in this recipe. Static import checks do not
characterize every operation performed inside the CRT or Windows.

### TLS roles and trust

Both roles use TLS 1.3. `os_tls_connect` negotiates a protocol without
authenticating the peer. Use `os_tls_verified` or `os_tls_client` for peer
verification. `os_tls_verified` uses Windows ROOT through the
[OpenSSL Windows store loader](https://docs.openssl.org/3.5/man7/OSSL_STORE-winstore/).
It ignores `SSL_CERT_FILE` and `SSL_CERT_DIR` and fails verification if the
store is unavailable. Rebuild the static provider after this change.
Programs that previously selected a private CA using either variable must
pass the CA to `os_tls_client`. That operation trusts exactly the roots
passed to it and refuses an empty list with -22 (D-208).
OpenSSL performs chain validation. Additional constraints stored as Windows
certificate properties can differ from the constraints in the certificates.
`os_tls_client` never reads the environment's store. No trust roots are installed.

On the socket returned by `os_accept`, call
`os_tls_server(handle, ca_pem, cert_pem, key_pem, alpn, deadline_ms)` before
using `os_recv` or `os_send`. Provide a leaf-first certificate chain and an
unencrypted matching private key. The client must present a verified
certificate chaining to the CA bytes, which must be nonempty: an empty CA
is -22 and closes the socket (D-210). Applications must decide which
authenticated clients may access a resource. A server that requests no
client certificate calls
`os_tls_server_no_client_auth(handle, cert_pem, key_pem, alpn, deadline_ms)`
instead. A nonempty list of length-prefixed ALPN protocols requires a
match and prioritizes server order. Failure invalidates the stream. The
listener stays open. The test driver uses temporary credentials on loopback.

Trust roots, peer certificates, names and time are runtime inputs.
The socket binding rejects a handle too large
for OpenSSL's signed 32-bit descriptor. Host proofs constrain lengths,
status and write windows. The known-answer and handshake tests do not give
a cryptographic security proof, timing guarantee or assurance beyond S0.
The [crypto audit](../formal/native/windows/Crypto.md) describes the independent
vectors, ChaCha20 block proof and BLS scalar checks. The TLS fixture treats
missing credential variables as absent. Explicitly empty or oversized
credentials close the socket and return `-22`. The [handshake audit](../formal/native/windows/README.md#tls-admission)
exercises the measured object with controlled provider responses.

## Verify detached specification approvals

The [review gate](../scripts/check-windows-reviews.py) checks ten console
packages and three services packages in fresh directories. It requires
operator-controlled verifier policies named `console.toml`, `gate.toml`,
`files.toml` and `echo.toml`. Each must name trusted reviewers and allow
the package's capabilities. Only `gate` and `echo` need partial functions.
Follow the [review protocol](specification-review.md) to collect signatures.
Store them under `<review digest hex>/<public key hex>.sig` in the reviews
directory. Establish trust in the public keys independently of that directory.

```powershell
python -B scripts/check-windows-reviews.py --policies $env:MAKOTO_VERIFIER_POLICIES --reviews $env:MAKOTO_REVIEWS
```

Each build and verification must meet the review threshold for the regenerated
subject, including the linked `lines` interface for `echo`. The gate compares
the lock and every release file after a cold locked build. It also audits the
`echo` send loop against its verified Core digest. It does not install keys,
sign on behalf of the operator or alter the inputs to the machine audit.

### Prepare an offline review

The [Makoto packet checker](../formal/native/windows/receipt_checks/src/packet.mkt) collects
the exact review subjects and sealed specifications for all 15 packages,
including the linked interface of `echo`. Start with fresh local exports.
Use the [provider setup](#static-tls-and-cryptography) first and set `$bin` to the
directory of the Windows tools. Run from the checkout with that directory on the path.

```powershell
$arch = Split-Path $env:MAKOTO_WINDOWS_CRYPTO -Leaf
python -B scripts/check-windows-reviews.py --kamotsu $bin/kamotsu.exe --observer $bin/makotoc.exe --policies scripts/windows-reviews/policies --approvals scripts/windows-reviews/signatures.json --export target/windows-reviewed
python -B scripts/windows-crypto/check-crypto.py --architecture $arch --kamotsu $bin/kamotsu.exe --export target/windows-provider
python -B scripts/windows-crypto/check-tls.py --architecture $arch --kamotsu $bin/kamotsu.exe --export target/windows-provider
$env:KAMOTSU = (Resolve-Path "$bin/kamotsu.exe").Path
python -B scripts/windows-crypto/check-tls.py --architecture $arch --trace-output target/windows-provider/tls-trace.json
sh formal/native/windows/release_bundle.sh packet $arch --reviewed target/windows-reviewed --provider target/windows-provider --export target/windows-review-packet
```

The [release adapter](../formal/native/windows/release_bundle.sh) checks the
ZIP archives and supplies only the verified subjects and Ofuda to Makoto.
The checker reads the checkout specifications, reconstructs the sealed
interfaces and writes a fresh directory. The portable comparison runs with
`sh formal/native/windows/receipt_checks/test.sh`.

Check the package and specification digests in `index.json` against an
independently generated packet. Review each specification and its exact
`subject.json` using the [review protocol](specification-review.md).
Keep keys, policies and signatures outside the packet. With the operator
variables below set, repeat the last command using
`--check target/windows-review-packet` in place of `--export`. This checks
the complete inventory, bytes and approval thresholds locally. Production
still requires native verification and authenticated producer manifests.

### CI and release archives

CI runs both architectures with [console and services signatures](../scripts/windows-reviews/signatures.json),
[provider signatures](../scripts/windows-reviews/provider-signatures.json) and
[fixture policies](../scripts/windows-reviews/policies). Codex AI reviewed all
15 specifications as a contributor. For a delegated review the repository
variable `MAKOTO_WINDOWS_DELEGATED_REVIEW` pins a SHA-256 digest of both
signature collections, including reviewer keys and subject digests, and all
six policy files. [The review checker](../formal/native/windows/approval.sh)
rebuilds and compares this value with jq before the native builds, when no
compiler exists yet. Qualification compares it again with the Makoto policy
reader.
The pin must come from the approved review packet outside the candidate
checkout. A change to the scope requires a fresh review.

Production mode rejects both fixture keys. A delegated review cannot meet
that threshold. The [policy reader](../formal/native/windows/review_policy/src/main.mkt)
uses `toml_v1` to select trusted keys and enforce each threshold. The host
verifies each selected signature independently. The [delivery checker](../formal/native/windows/release_gate/src/delivery.mkt)
compares the subject, lock, executable, certificate and every witness
with the archived bytes before recording the operator approval.
Select `production` on a manual master run to require independent reviews.
Setting either public repository variable below also enables the gate on
master. A missing variable or insufficient signatures fails the run.

* `MAKOTO_WINDOWS_POLICIES` is a JSON object mapping `console`, `gate`, `files`,
  `echo`, `tls` and `crypto` to complete verifier policy TOML strings. Each
  policy must name distinct trusted public keys and require at least one review.
* `MAKOTO_WINDOWS_SIGNATURES` maps each lowercase hexadecimal review digest
  to an object mapping lowercase Ed25519 public key hex to signature hex.
  Only public data belongs here. Keep private keys outside CI.

The native workflow publishes four separately attested manifests per
architecture on master. The original `windows-inputs` contains the ten
unreviewed console refinement inputs. `windows-reader` contains the
separate variable-read regression. `windows-reviewed` contains the 13
console and services releases. `windows-provider` contains the TLS and crypto
releases with measured provider locks, plus the handshake trace. Each ZIP
includes the binary, Ofuda, witnesses, lock, verification result, review
subject and detached fixture approval. In production mode both release
groups must also reproduce every file under the independent policy. The
attested `operator.json` identifies the reviewed subjects, policy hashes,
thresholds and signers. Consumers recheck the signatures from operator inputs.

The [Windows ZIP exporter](../formal/native/windows/bundle_zip/README.md)
uses Makoto's `std::zip_writer` and `libraries/flate2`. Each new export
orders the files by member name and preserves their exact bytes. Keep
earlier archives intact for verification. A different DEFLATE encoder can
change the signed archive digest even when all extracted files match.
The [native ZIP reader](../formal/native/windows/bundle_reader/README.md)
and the independent ZIP reader must agree on the ordered member names,
uncompressed lengths and SHA-256 digests.

After the service tests, machine proofs and target comparison pass, a job
without a checkout signs `windows-qualification.json`. Version 3 binds the eight
producer manifest hashes, source claims and review mode to all eight proof
report hashes, their theorem inventories and the sealed specification digests
for the ten console programs. The `regressions.escape` entry requires equal
Core and ordered source obligations and a checked reader archive from both
targets. Its `reviewed` field is always false. It contributes no goals to
the 847 reviewed obligations. Verify older version 2 reports with their
matching checkout. To verify a report, check out its expected commit
with LF line endings, authenticate `gh` and supply the expected run, attempt
and full Git object ID. The shell hosts need jq 1.7 or later, OpenSSL 3,
unzip and xxd on PATH. Use a fresh directory. For a delegated run set
`$pin` to the digest from the approval packet. Leave it empty when the
run has no delegation. Set `$bin` as above. To require production also append `"--operator-env"`
to `$review` and supply the two operator variables.

```powershell
$env:KAMOTSU = (Resolve-Path "$bin/kamotsu.exe").Path
$review = @()
if ($pin) { $review += @("--delegated-review", $pin) }
$root = "target/$run-$attempt"
foreach ($arch in "x86_64", "aarch64") {
    foreach ($group in "inputs", "reader", "reviewed", "provider") {
        gh run download $run --repo soramitsu/makoto --name "windows-$group-$arch-$attempt" --dir "$root/$group/$arch"
        if ($LASTEXITCODE) { throw "Download failed" }
    }
    foreach ($suffix in "", "-writes", "-diagnostics") {
        gh run download $run --repo soramitsu/makoto --name "windows-proofs-$arch$suffix-$attempt-attested" --dir "$root/proofs"
        if ($LASTEXITCODE) { throw "Proof download failed" }
    }
}
gh run download $run --repo soramitsu/makoto --name "windows-qualification-$attempt" --dir "$root/final"
if ($LASTEXITCODE) { throw "Qualification download failed" }
sh formal/native/windows/compare_targets.sh --qualify --inputs $root --proofs "$root/proofs" --run-id $run --attempt $attempt --commit $commit --verify "$root/final/windows-qualification.json" @review
if ($LASTEXITCODE) { throw "Release verification failed" }
```

The archive checker authenticates the manifest and checks the exact
inventory, signature quorum, byte digests, target, lock and verdict. It
requires identical review subjects, Core and ordered source obligations
across both targets. The ten console PEs and Ofuda must also match the
inputs to the machine proofs byte for byte. Verification rechecks the proof
sources, generated statements, Core bytes and sealed interfaces against the
checkout and the authenticated exports. It relies on the workflow's Lean
and `leanchecker` runs for proof checking. The S0 release stage remains in
force for all fifteen releases. To replay a source proof
run `kamotsu verify` with the matching compiler, policy and source closure.

### Paired source replay and S1 scope

After checking the release archives, `windows-compare` regenerates the
15 Core inputs and runs the [Makoto receipt checker](../formal/native/s1_contracts/README.md#paired-windows-builds)
on both targets before uploading the qualification. It checks the target
and build identities, profiles, obligation order and file contents.
Use the same `reviewed` and `provider` directories for the separate Lean
replay. Supply a trusted task-levels tree built from the same checkout.

The [source implication](../formal/lean/audit/S1/HostMixedShutdownWindowsSource.lean)
derives certification from the generated claims for accepted Core.
[The paired reader](../formal/lean/audit/S1/HostMixedShutdownWindowsQualified.lean)
supplies the premises for the x64 and ARM64 archives. The replay of
[run 238](https://github.com/soramitsu/makoto/actions/runs/52585055779)
checked 847 pairs of witnesses. Fourteen packages admit every driver.
Echo uses the reference service at task 10. Its [scheduler theorem](../formal/lean/audit/S1/HostMixedShutdownWorkerRoundMaximal.lean)
covers admitted decisions in the model, including the choice to report
a failed lock callback. It establishes neither fairness nor termination.

[The replacement criterion](../formal/lean/audit/S1/HostTypedMixedReplacement.lean)
reduces certification of another Echo driver to fault freedom and
progress at reachable running pools after each admissible handoff.
[The entry theorem](../formal/lean/audit/S1/HostTypedMixedMaximal.lean)
also admits a different funded policy for each request. Neither result
requires a scheduler choice for the other fourteen packages.

[The Windows worker proof](../formal/lean/audit/S1/WindowsWorkerTable.lean)
models registry updates under `tasks_lock`. A join reserves the result
before waiting, even if the worker already finished. For each successfully
launched worker removed from the modeled registry, the proof counts one
finish and one consumption of the handle. It accounts for the value
assigned to copying or disposal. Actual copying and callbacks depend
on the buffer, size and supplied drop function. The model
assumes source ownership, atomic registry changes and successful
waits for collection. [The list proof](../formal/lean/audit/S1/WindowsWorkerRegistry.lean)
also covers rollback when thread creation fails. The implementation
of the lock, pointer accesses and callbacks remains open.

[The reservation proof](../formal/lean/audit/S1/WindowsWorkerWait.lean)
rules out a second recipient across an arbitrary sequence of task
list changes. [The delivery proof](../formal/lean/audit/S1/WindowsWorkerDelivery.lean)
starts from a checked Core worker return and a corresponding Windows
reservation. Every list trace that postpones collection retains the
result while the cooperative joiner is buffered. At first delivery
the model can assign the exact value to the joiner for copying and
permanently remove the row. The proof cannot predict when a thread
will wake.

[The ID proof](../formal/lean/audit/S1/WindowsWorkerNames.lean)
derives the mapping from the Windows task history. A failed thread
creation can leave a gap. Later starts cannot reuse it. In the
[retry example](../formal/lean/audit/S1/WindowsWorkerPair.lean),
the first attempt fails and cooperative handle 2 then names Windows
worker 3. The [join and detach rules](../formal/lean/audit/S1/WindowsWorkerJoin.lean)
cover both a running worker and one that has already finished.
[The combined theorem](../formal/lean/audit/S1/WindowsWorkerMatched.lean)
uses an earlier Core pool and a later worker return. Given matching
counters and the caller and worker IDs, a permitted spawn followed
by a blocking join produces the required reservation in the model.
That argument leaves the intervening instructions unspecified.

[The typed replay](../formal/lean/audit/S1/WindowsWorkerEntry.lean)
checks those instructions for an entry with one caller and one
worker. It follows the decoded spawn, the option match and the
blocking join. Both Core cursors return the same result. The Windows
list model copies the worker's value to that caller and permanently
removes the worker. [The two-outcome check](../formal/lean/audit/S1/WindowsWorkerOutcomes.lean)
also takes the empty-handle branch from the same spawn. The caller's
postconditions must hold for both results on the supplied input.
A failed allocation leaves the next Windows ID at 2. Failed thread
creation after assigning ID 2 advances it to 3. The check requires
both paths to fit their budgets.

[The registry proof](../formal/lean/audit/S1/WindowsWorkerFamily.lean)
separates any finite group of workers from the other operations
on the Windows list. If the worker finishes first, the caller
can still reserve the completed result. If the caller reserves
first, the worker publishes to the waiting caller. In either order
the [history checker](../formal/lean/audit/S1/WindowsWorkerConcurrent.lean)
checks the copy against the worker return from the decoded program.
It rejects changing both publication and copy to a different value.
This permits arbitrary ordering of independent list operations.

[Schedule exploration](../formal/lean/audit/S1/WindowsScheduleUniversal.lean)
checks every cooperative seed for fixed per-task inputs. Each switch
considers every ready thread. If none can run, the scheduler uses
the earliest deadline or reports deadlock. Any deadlock, fault,
missing input or unfinished path rejects the entire check.

For [one caller that yields before joining](../formal/lean/audit/S1/WindowsScheduleCombined.lean),
typed execution supplies both input streams. The caller can run
again immediately or the worker can finish first. The caller's
original postconditions must hold in either order and on launch
failure. This covers one invocation within the checked bounds.

[Repeated launches](../formal/lean/audit/S1/WindowsOracleUniversal.lean)
can take a different allocation decision at every spawn. The checker
tries both decisions, including a positive decision at the live task
limit. The caller follows the handle it receives. A retry after a
refusal can still receive ID 2. For supplied operands, a successful
check covers every starting allocation index and cooperative seed.
[Exact observations](../formal/lean/audit/S1/WindowsOracleExact.lean)
also require a concrete seed reproducing each reported observation.
The remaining work includes deriving the operands for arbitrary
bodies, other allocation operations, native memory and OS wakeups.

The [typed invocation check](../formal/lean/audit/S1/WindowsInvocationSound.lean)
derives the tapes for an immediate spawn with a yielding success arm,
a consuming join and a refusal arm. A single allocation bit selects
the branch for any scheduler seed. Both cursors agree on the return,
tick count and handle history. The [return generator](../formal/lean/audit/S1/WindowsInvocationTerms.lean)
uses each original caller clause on the arguments, final store and
result of each branch. Changing the recovery code can still produce
a full list of goals. A false goal then prevents acceptance.

This covers the supplied invocation. In the extended Codec fixture
the ordinary plan still lists entry 13 as pending. All six other
bodies and the specifications, lemmas and examples retain their
original indices. The two invocation rows per return do not discharge
the entry for arbitrary inputs or change the released Codec packet.

The [finite call rule](../formal/lean/audit/S1/WindowsDomainContract.lean)
checks this task shape across a complete product of unit, Boolean
and integer arguments. It requires empty entry preconditions, no
recognized byte reader and enough budget for every call. A cap below
the product size fails before enumeration. The [replay check](../formal/lean/audit/S1/WindowsDomainCertificate.lean)
compares each argument tuple and both ordered lists of obligations.
One transcript suffices for every input stream. The extended Codec
entry passed at all 65,536 U16 values. This separate rule leaves the
ordinary plan and the classification of the released packages unchanged.

The [entry check](../formal/lean/audit/S1/HostScheduleWindows.lean)
reads the entry from that same Core and requires a body for every
spawn target and lock callback. The [scheduler proof](../formal/lean/audit/S1/HostFuelWindows.lean)
bounds the cooperative interpreter's first terminal answer by
`8 * steps + 3` for every seed. It replays the live prefix with
two task decisions per answer, reproduces exits and Core faults,
and diagnoses refusals and deadlocks. Later answers leave the
entire terminal state unchanged. The task projection hides cell
contents and completed results. The service proof uses a separate
reference schedule. Correspondence with the Windows runtime remains
open.

[The timed replay](../formal/lean/audit/S1/HostTypedClockPrefixWindows.lean)
uses the same pair of releases. It distinguishes a service
handoff from an ordinary return or a resource refusal. For an
ordinary call it records the host replies and allocation choices.
The singleton scheduler replays the compatible prefix on both
cursors. A conflicting sleep reports the first incompatible
wake code or deadline. Echo's handoff uses the reference
drivers and has its own proof obligations.

[The packet check](../formal/lean/audit/S1/HostTypedBindingsPosition.lean)
recomputes the Core digest, the ordered release base and each
certificate address. It requires a single toolchain build per
target across the 15 packages. [The release reader](../formal/lean/audit/S1/HostTypedRelease.lean)
checks the supplied Makoto prelude and regenerates the definition
and goal text for the supported fragment. Signatures and reviewer
policy are checked separately.

[Entry safety](../formal/lean/audit/S1/HostTypedReleaseMain.lean)
starts at the entry named by Core. All 15 packages start without a
caller contract. Thirteen require a return with sufficient resources.
Gate and Echo allow continued service. Echo uses the reference
scheduler. This does not establish safe execution for every host
implementation or every Core program.

[The joint check](../formal/lean/audit/S1/HostTypedProgramRelease.lean)
recovers the same source obligations on both targets. It also checks
Echo's parent and worker frames and the variables and quantifier
domains of 847 published and five internal claims. Thirteen Ledger
claims use sequence variables. Their separate proof uses actual
lists, including the empty list. It avoids the empty type domain
in the original binder interpretation.

[The execution proof](../formal/lean/audit/S1/HostTypedStrict.lean)
uses the same interpretation for the callable bodies as for the
generated claims. Five Echo clauses use conversions.
[The field check](../formal/lean/audit/S1/HostTypedStatsTable.lean)
reads both actual statistics in the constructor, callback and
recorder. Every live worker has access to the published mutex and
atomic counter while the task pool is running.

[The scheduler](../formal/lean/audit/S1/HostTypedStreamLimit.lean)
receives an arbitrary stream of answers. At fixed depth either each
finite step clock runs out or the scheduler has a final state with
an exact minimum step budget. This includes rejection, faults and
deadlock. [The two budget limits](../formal/lean/audit/S1/HostTypedHeightTransfer.lean)
apply simultaneously on both scheduler cursors, without a fairness
assumption. A refused spawn disposes of its captured clone and keeps
the parent's two cells. The exit check accounts for the two drops
before the successful return.

[The paired audit](../formal/lean/audit/S1/HostTypedIndexed.lean)
also checks contract types and guarded sequence reads on all 74
executable bodies. It checks the positions of two reads in entry
conditions and 61 in return conditions. This counts reads directly
in the clauses. [The definition check](../formal/lean/audit/S1/HostTypedReadProgram.lean)
covers all 16 specification definitions and 18 calls in those
clauses. The ordered input check works even for an admissible
argument list that fails a precondition. Each ordinary clause of
a successful call with valid inputs evaluates uniquely to true.

[The recursive check](../formal/lean/audit/S1/HostTypedSingleRecursive.lean)
uses all 33 declared argument types. It tracks four calls into
three recursive bodies, preserving the carriers and proving descent
at each active edge. The paired reader also establishes
[independent source replay](../formal/lean/audit/S1/HostTypedSinglePair.lean)
for each architecture. The two archives are still compared for
release qualification.

[The Echo launch](../formal/lean/audit/S1/HostTypedDetachWindows.lean)
covers the two initial allocations and the first checked reply.
At sufficient depth, a single budget of 66 steps lets the parent
detach the granted worker or reach the socket close after refusal.
Any smaller step allowance faults on the same scheduler stream.
This result starts the replay at tick 57 after both allocations.

### Checking the Windows contracts from Core alone

The [source checker](../formal/lean/audit/S1/WindowsSourceVerified.lean)
takes only the program bytes. With the checked Lean modules from this
checkout and the fifteen JSON files from staging, run

```sh
sh formal/lean/audit/S1/windows_receipts.sh --core-only \
  --work /tmp/windows-core --inputs /tmp/windows-stage/inputs --checked "$levels"
```

Use a new work directory. The check needs neither architecture's
archives nor the Ukehi transcript. It tests the generated packet
against proved rules, including the array recipes and the fixed octet
instance. Package names only select which proof to attempt. The
[arithmetic fallback](../formal/lean/audit/S1/DataArithmeticMethod.lean)
proves every transfer claim directly. The combined check covers 847
public and five internal claims.

[Translation](../formal/lean/audit/S1/WindowsSourceGoals.lean) reads
the Core bytes, checks the supported fragment and justifies the five
local call laws from their definitions. The [soundness theorem](../formal/lean/audit/S1/WindowsSourceSound.lean)
takes validity of just the public claims. It covers admissible calls
within the checked bounds to all 73 ordinary bodies, including 72
postconditions on 30 bodies. For Echo it covers service safety from
handoff with a slice of at least 19 and either an exit path or a weakly
fair continuation. A separate replay accounts for held and reclaimed
results at live cooperative cuts. The [paired check](../formal/lean/audit/S1/WindowsSourceQualified.lean)
uses the witnesses and target identities from both releases. Each
release proves the same implication for the same decoded program.
Every [witness position](../formal/lean/audit/S1/WindowsSourcePositions.lean)
on either target maps to the corresponding regenerated public claim.

The [entry check](../formal/lean/audit/S1/WindowsSourceExecutionChecks.lean)
uses the original bytes in both modes. It admits 71 bodies in direct
call tables and reports the three omissions in Echo. Slots 7 and 14
are ordinary calls in the service proof. Slot 10 uses the scheduler.
The direct tables cover 42 ordinary and 29 host bodies. For each
accepted call the two cursors agree on the recorded steps, return or
limit with the same initial stock. These results concern the Lean
models. The direct validator permits named language faults.

The [launch check](../formal/lean/audit/S1/WindowsLaunchCheck.lean)
covers 13 total ordinary entry points and 19 tests. Within each program,
fixing the starting allocation index and call input gives a common
sufficient depth and step bound for those launches. Every larger
budget with sufficient fuel returns, for any host tape and allocation
oracle. Tests return unit.

The [launch replay theorem](../formal/lean/audit/S1/WindowsLaunchReplay.lean)
connects these results to the same decoded program and the witness
positions on both architectures. For total launches it retains the
typed host history and checks how the two cursors handle clock replies.
Fourteen programs pass the timer scan. There the typed answers alone
determine a single schedule for each successful HostReserve call,
including a returning Gate retry. The [fuel bound](../formal/lean/audit/S1/WindowsLaunchThreshold.lean)
counts answers. A run may consume more answers than ticks.

Files requires a separate check. Its [observed run](../formal/lean/audit/S1/WindowsLaunchObservedRuns.lean)
agrees on the result, elapsed ticks and consumption of the supplied
answers. Replaying its original clock statuses uses the [clock rule](../formal/lean/audit/S1/HostTypedClockMixed.lean).

The [timed launch proof](../formal/lean/audit/S1/WindowsLaunchClockPublic.lean)
also derives the full schedule for Files when the recorded sleep
statuses and deadlines are compatible with the scheduler. The
[checker](../formal/lean/audit/S1/WindowsLaunchClockCheck.lean)
reconstructs the clock readings from the host history. An incompatible
sleep makes both clock replays fail even when the typed host call
returns. Five Files cases matched the original result, clock, elapsed
ticks and reply log on both cursors.
Echo's service entry still uses the service proof.

The [combined source check](../formal/lean/audit/S1/WindowsAllLaunches.lean)
also requires a retry proof for partial ordinary entries. Gate returns
with sufficient budget exactly when the host supplies a usable byte.
Repeating errors or zero bytes can exhaust every finite budget. Echo's
scheduled entry starts from the decoded program, including calls that
return or reach a limit before publication. After handoff the service
proof gives safety and either a reachable exit or a weakly fair
continuation for rounds with a slice of at least 19.

A separate [task proof](../formal/lean/audit/S1/WindowsPrefixCertificate.lean)
covers a single immediate spawn, a yield and join on success and a
returning fallback on refusal. It selects every admissible scalar
call satisfying defined entry preconditions and checks all input
prefixes of a fixed width. [The general statement for this task
shape](../formal/lean/audit/S1/WindowsPrefixUniversal.lean) uses the
original call premises and derives a sufficient width from the
execution budgets. A worker and a resumed parent share the same stream. The [probe](../formal/lean/audit/S1/WindowsPrefixProbe.lean)
uses constructed Core and includes EOF followed by another byte.
This proof does not cover arbitrary task bodies or blocking I/O.

[The repeated yield rule](../formal/lean/audit/S1/WindowsPausesGoals.lean)
also accepts a direct join and any finite sequence of consecutive
task yields before joining. It checks every instruction and the
original return clauses. The [adaptive table](../formal/lean/audit/S1/WindowsPausesReplay.lean)
extends a prefix only if the worker and resumed caller together, or
the fallback alone, need another byte. EOF is an input choice at
every position. A [constructed example](../formal/lean/audit/S1/WindowsPausesProbe.lean)
needed 513 leaves to cover a second read after EOF. It rejected
a false promise on that path and incomplete schedule witnesses.
The rule still requires an immediate single spawn, a handle switch
and terminating continuations with sufficient budgets.

[The pre-spawn rule](../formal/lean/audit/S1/WindowsPreludeUniversal.lean)
also allows the caller to run ordinary instructions before the fork.
Both launch outcomes inherit the resulting store and input position.
The number of steps before spawn can depend on the input. A
[regression](../formal/lean/audit/S1/WindowsPreludeProbe.lean) checked
a read, branch and mutable update, including the original argument
in the return clauses. This rule still requires a single spawn and
a checked handle switch. Its universal input proof uses a conservative
fuel bound. The adaptive table above applies to the immediate spawn.

The [S1 milestone](../kotowari/08-roadmap.md) requires the implication
for general rules-v2 Core. The [assurance ledger](assurance-ledger.md)
tracks the remaining allocation, task and host semantics under S1-04,
the generator under S1-06 and the conditional verifier and call results
under S1-07 and S1-10. A successful paired replay alone leaves the
Windows release classification at S0.
