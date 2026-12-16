# Native Windows services

The Windows x86-64 and ARM64 hosts build and verify 0.2 executables with a
runtime grant in the package manifest and the corresponding capabilities
in policy. Use the [native Windows build tools](../README.md#build-from-source).
The release compiler and verifier use the same pinned LLVM installation.
Neither the Windows SDK nor a C runtime library is a release input.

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
  the worker. Cancellation is cooperative. It does not interrupt an in-flight
  synchronous disk request or DNS lookup. The initial task and all spawned
  tasks use the configured stack reservation with space for a guard page.
- File operations accept UTF-8 paths. Use an NTFS volume. The runtime rejects
  embedded NULs, UNC and device prefixes, named streams and final reparse
  points on open. Callers must trust parent directories. File handles are
  opaque and never reused. Private reads require the caller to own the file
  and reject grants to other identities. Creation uses a protected user DACL.
  Directory enumeration uses a handle cursor. `os_sync` reports an error
  when Windows cannot flush a handle, including read-only directory handles.
  Do not rely on directory durability.
- TCP supports IPv4 and IPv6. Listeners use `SO_EXCLUSIVEADDRUSE`. Connect
  attempts share one timeout after name resolution. Socket waits check
  deadlines, cancellation and concurrent close. Windows does not provide
  the external TLS and cryptographic libraries for these recipes. Programs
  requiring them are rejected. Random bytes use `BCryptGenRandom`.
- Arguments and the immutable environment snapshot use UTF-8. Environment
  names match byte for byte. Windows drive pseudo-variables are omitted.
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
