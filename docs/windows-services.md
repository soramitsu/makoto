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
generated object are refused. The [PE reader](../crates/makoto-cgen/src/recipe/pe.rs)
checks the named imports separately for Kernel32, Advapi32, BCrypt, Shell32
and Winsock. Windows supplies the loader, system DLLs and services.

## Behavior and limits

- Each task owns a Windows thread. A semaphore limits active workers.
  Joining, parking, sleeps, blocking file transfers and socket waits release
  the worker. Cancellation requests stop pending name resolution and wait
  for its completion before releasing the address buffers. For synchronous
  file I/O the runtime requests [cancellation on the issuing thread](https://learn.microsoft.com/en-us/windows/win32/api/ioapiset/nf-ioapiset-cancelsynchronousio).
  Completion may win the race. A driver can delay cancellation. Check the
  result before retrying a write. The initial task and all spawned
  tasks use the configured stack reservation with space for a guard page.
- File operations accept UTF-8 paths. Use an NTFS volume. The runtime rejects
  embedded NULs, UNC and device prefixes, named streams and final reparse
  points on open. Callers must trust parent directories. File handles are
  opaque and never reused. Private reads require the caller to own the file
  and reject grants to other identities. Creation uses a protected user DACL.
  Directory enumeration uses a handle cursor. Directory opens request
  write access for `FlushFileBuffers` and fall back to read-only enumeration
  on access, sharing or write-protection failures. `os_sync` propagates
  flush errors. A successful flush does not prove crash durability.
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

Run these commands in a disposable checkout. Select `aarch64` for Windows
on ARM64. Keep the same compiler executable for each complete sequence.

```powershell
$arch = "x86_64"
cargo build --release --locked -p kamotsu -p makotoc
cargo build --release --locked -p kamotsu --example echo_core
cargo test --release --locked -p makoto-cgen --lib windows_services -- --include-ignored
python -B scripts/check-windows-services.py --kamotsu target/release/kamotsu.exe --architecture $arch --observer target/release/examples/echo_core.exe
```

The C ABI regression builds the client twice, compares PE bytes, checks
import restrictions and runs it against real files, clocks, tasks and TCP
sockets. The package gate checks `gate`, a file and process-input fixture
and `echo`. It verifies the Ofuda, executes each PE, rejects changed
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
the installed inputs. To exercise the resulting compiler and provider run

```powershell
$arch = Split-Path $env:MAKOTO_WINDOWS_CRYPTO -Leaf
python -B scripts/windows-crypto/check-provider.py --architecture $arch --kamotsu target/release/kamotsu.exe
python -B scripts/windows-crypto/check-crypto.py --architecture $arch --kamotsu target/release/kamotsu.exe
python -B scripts/windows-crypto/check-tls.py --architecture $arch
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
The [recipe](../crates/makoto-cgen/src/recipe/windows/provider.rs) uses the
static CRT entry, separate names for freestanding I/O and allocation, and
an explicit link list with default libraries disabled. Winsock imports are
generated by name. The PE reader checks the extra [DLL and symbol pairs](../crates/makoto-cgen/src/recipe/windows/provider-imports.txt)
and load configuration only in this recipe. Static import checks do not
characterize every operation performed inside the CRT or Windows.

### TLS roles and trust

Both roles use TLS 1.3. `os_tls_connect` negotiates a protocol without
authenticating the peer. Use `os_tls_verified` or `os_tls_client` for peer
verification. Provide an approved PEM trust store via `SSL_CERT_FILE` or
`SSL_CERT_DIR`, or pass roots to `os_tls_client`. To opt into the Windows
ROOT store set `$env:SSL_CERT_FILE = "org.openssl.winstore:"` for the process.
This uses the [OpenSSL Windows store loader](https://docs.openssl.org/3.5/man7/OSSL_STORE-winstore/).
OpenSSL performs chain validation. Additional constraints stored as Windows
certificate properties can differ from the constraints in the certificates.
Explicit PEM roots on a call override the environment. No trust roots are installed.

On the socket returned by `os_accept`, call
`os_tls_server(handle, ca_pem, cert_pem, key_pem, alpn, deadline_ms)` before
using `os_recv` or `os_send`. Provide a leaf-first certificate chain and an
unencrypted matching private key. Nonempty CA bytes require a verified
client certificate chaining to those roots. Applications must decide which
authenticated clients may access a resource. An empty CA requests no client
certificate. A nonempty list of length-prefixed ALPN protocols requires a
match and prioritizes server order. Failure invalidates the stream. The
listener stays open. The test driver uses temporary credentials on loopback.

Trust roots, peer certificates, names and time are runtime inputs.
The socket binding rejects a handle too large
for OpenSSL's signed 32-bit descriptor. Host proofs constrain lengths,
status and write windows. The known-answer and handshake tests do not give
a cryptographic security proof, timing guarantee or assurance beyond S0.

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

### CI and release archives

CI runs the gate on both architectures with the [detached signatures](../scripts/windows-reviews/signatures.json)
and [fixture policies](../scripts/windows-reviews/policies) for the 13 specifications
reviewed by Codex AI, a contributor. These are fixture approvals. Configure
independent operator approval on master with two public repository variables.
Setting either enables the additional gate and requires both.

* `MAKOTO_WINDOWS_POLICIES` is a JSON object mapping `console`, `gate`, `files`
  and `echo` to complete verifier policy TOML strings. Each policy must
  name trusted public keys and require at least one review.
* `MAKOTO_WINDOWS_SIGNATURES` maps each lowercase hexadecimal review digest
  to an object mapping lowercase Ed25519 public key hex to signature hex.
  Only public data belongs here. Keep private keys outside CI.

The native workflow publishes three separately attested manifests per
architecture on master. The original `windows-inputs` contains the ten
unreviewed console refinement inputs. `windows-reviewed` contains the 13
approved releases. `windows-provider` contains TLS and crypto test releases
with explicit unreviewed status and measured provider locks. Each ZIP includes
the binary, Ofuda, evidence files, lock and verification result. Verify the
expected run, attempt and full Git object ID before using the contents.

```powershell
foreach ($group in "reviewed", "provider") {
    $dir = "target/$run/$group-$arch-$attempt"
    gh run download $run --repo soramitsu/makoto --name "windows-$group-$arch-$attempt" --dir $dir
    if ($LASTEXITCODE) { throw "Download failed" }
    python -B formal/native/windows/release_bundle.py $arch $group --inputs $dir --run-id $run --attempt $attempt --commit $commit
    if ($LASTEXITCODE) { throw "Release verification failed" }
}
```

The archive checker authenticates the manifest and checks the exact
inventory, byte digests, target and verdict. To replay a source proof
run `kamotsu verify` with the matching compiler, policy and source closure.
