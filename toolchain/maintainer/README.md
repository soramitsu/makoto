# Library source locks and compatibility fixtures

Run from the repository root after building the bootstrap. The integrated
check uses `target/toolchain/makoto-package`, `target/toolchain/makoto-seed`
and a C compiler. Set `BIN` to select another bootstrap directory. Use
an immutable source checkout, a trusted export catalog, and an unused
output path outside the inputs.

## Current library sources

Set `LIBRARY_REPOS` to a directory of local Git clones containing
the revisions in [sources.toml](../../libraries/sources.toml).
Use a trusted, immutable checkout. The [staging script](current-sources.sh)
verifies all 76 Git trees with the Makoto package driver before
resolving consumers. It adds the same local library and standard
roots as the export check and includes the nested Kasumi padding
package. It also tests refusal of the missing external locale package.

The current X25519 manifest requests Makoto 0.1 and imports a 0.2
dependency. A strict run refuses that edge. Use `--local-x25519` to
check both original refusals and test a language version change in the
private copy. The staging script checks the original and changed trees,
then checks separate closure locks for X25519 and its P2P consumer.
Use `external` instead of `--local-locale` to omit the locale fixture.
With both options, each tree has 113 primary locks. Compilation and
runtime tests are separate gates.

```sh
export BIN=$PWD/target/toolchain SANITIZE=1 GIT_NO_LAZY_FETCH=1
work=$(mktemp -d)
sh toolchain/maintainer/current-sources.sh "$LIBRARY_REPOS" "$work/current" current --local-locale --local-x25519
sh toolchain/maintainer/current-sources.sh "$LIBRARY_REPOS" "$work/dev" --ports --local-locale --local-x25519
sh toolchain/maintainer/current-libraries-test.sh "$work/current"
sh toolchain/maintainer/current-libraries-test.sh "$work/dev" --ports
sh toolchain/maintainer/kasumi-package-test.sh "$BIN/makoto-seed" "$BIN/makoto-checked" "$BIN/makoto-package" "$work/current/makoto/libraries"
sh toolchain/maintainer/websocket-test.sh "$BIN/makoto-seed" "$BIN/makoto-checked" "$BIN/makoto-package" "$work/current/makoto/libraries" libraries/patches current
```

The [Kasumi client](kasumi-package-test.sh) runs offline against the
current source closure. It checks 43 modules, 43 specification files
and seven proof files, runs 22 tests and checks 1,031 proposals. A
separate executable exercises the public client API in both modes.
Set `OPENSSL_PREFIX` when OpenSSL is outside the compiler search path.

The second tree adds the 34 development patches selected in
[ports.toml](../../libraries/patches/ports.toml). The package driver
checks every revision and patch digest before the script applies the
first patch. Patches affect only disposable copies. In each directory
`resolved.tsv` records a lock for every resolved root. The
[library tests](current-libraries-test.sh) compare locked builds
with the standalone compiler and run both modes. The proposal counts
cover the example forms selected by the bootstrap. WebSocket runs
on the current tree use the original files.

To check every declared example, append `--all-examples` after
`current` or `--ports`. The [Makoto reader](standard-closure.mkt)
counts declarations in the locked source, including dependencies.
The checked compiler must emit exactly that many proposals. The
host build also rejects any unsupported example. A compiler that
can only run a subset fails this check even when all unit tests pass.

```sh
SANITIZE=1 sh toolchain/maintainer/current-libraries-test.sh "$work/current" current --all-examples
SANITIZE=1 sh toolchain/maintainer/current-libraries-test.sh "$work/dev" --ports --all-examples
```

For the complete standalone kit, run the [ordered example check](../../libraries/standalone/examples-test.sh)
from the repository root. Set `BIN` to the directory containing the
seed compiler, checked compiler and package driver. Set `out` to the
kit build directory. Append a root name such as `ivm` to restrict the
translation to that root. The verifier still checks the full kit.

```sh
sh libraries/standalone/examples-test.sh --self-test
sh libraries/standalone/examples-test.sh "$out/verify-libraries" "$out/makoto-libraries"
```

The [Makoto reader](../../libraries/standalone/proposals.mkt) compares
every emitted admission or rejection check with the source in order.
This exercises translation only. Keep the sanitizer tests above and
the separate source proof replays.

## Compare source goal identities

The [archive reader](archive-goals/README.md) calculates the ordered goal
hashes of a reference statement archive in Makoto. Supply pairs of archive
and expected report paths to `archive-goals/test.sh` to check a corpus
with one locked build. Keep an independent export and expected reports
when testing a new implementation.

## Prepare the 76 exports

If you already have a directory of unmodified Git exports at the exact
revisions in [export-sources.toml](../../libraries/export-sources.toml),
set `CATALOG` to it. Each library has its own directory, for example
`$CATALOG/zeroize/Kamotsu.toml`. To prepare a fresh directory from local
Git repositories containing those commits, use the existing maintainer
exporter. It reads the committed trees even if the checkouts have edits.

```sh
export CATALOG="$(mktemp -d)" LIBRARY_REPOS="${LIBRARY_REPOS:-$PWD/libraries}"
GIT_NO_LAZY_FETCH=1 python3.12 -B - <<'PY'
from pathlib import Path
from libraries import checkout
import os
repos = Path(os.environ["LIBRARY_REPOS"]).resolve()
dest = Path(os.environ["CATALOG"]).resolve()
for name, pin in checkout.load_export_sources(Path("libraries").resolve()).items():
    checkout.export_package(repos, dest, name, pin, None)
PY
```

Keep `CATALOG` separate from the output directory. The source lock check
itself is offline and uses the Makoto package driver. It also reads the
33 local libraries, four standard packages and the nested
`libraries/kasumi_client/layout/aa_kc_pad` from this repository.

```sh
work=target/toolchain/library-locks
sh toolchain/maintainer/library-locks.sh "$CATALOG" "$work"
```

## Read the results

The script verifies the original Git exports, then copies the local
manifests and source directories into the same sibling layout. It places
the four standard packages under `original/makoto/std`. This reproduces
the original source inventory with every directory under the new root.
The [expected identities](library-locks.tsv) list the origin, package
name, local tree hash, fixture name and expected source lock digest.
A dash uses the existing Git export pin. The script refuses changed
sources, changed locks and unexpected results.

| Input | Source locks | Read from |
| --- | ---: | --- |
| Original inventory | 106 of 113 | `original/makoto` |
| Copied 0.2 clients | 5 | `wipe` |
| Complete Kasumi layout | 1 | `padding` |
| Independent locale implementation | 1 | `language/makoto/libraries` |

`results.tsv` preserves the seven original refusals and identifies the
separate copy used for each successful fixture. Each accepted source
stream must match both the saved lock and a fresh resolution of the
same directory. Paths in the last column are relative to `$work`.
For example, inspect the language fixture with

```sh
target/toolchain/makoto-package locked \
    "$work/language/makoto/libraries/serde_urlencoded" \
    "$work/locks/serde_urlencoded.lock" > "$work/checked.input"
cmp "$work/checked.input" "$work/language/alternative.input"
```

These results measure source resolution. Only the two demos below are
compiled and executed. The script does not run generators, change
production dependencies, update export pins or prove the libraries.

## Why the fixtures differ

* **Zeroize.** The original 0.1 `zeroize::bytes` requires `io`. The
  [wipe fixture](zeroize.sh) first confirms refusal without that grant,
  then uses the identical implementation under a separate 0.2 interface
  that promises zero status and a cleared buffer. It exercises the wipe
  and changes four paths inside copies of `aes_gcm`, `jsonwebtoken`,
  `p256` and `pem`. `kagemusha` reaches that path through `p256`.
  The 0.1 clients `iroha_config` and `iroha_p2p` keep the original
  dependency.
* **Kasumi.** The original inventory kept only `Kamotsu.toml` and `src`
  for local packages. The layout fixture restores the complete
  `kasumi_client/layout/aa_kc_pad/` directory, including its own
  `Kamotsu.toml`, `src/kc_pad.mkt` and `src/kc_pad.spec.mkt`.
* **Language negotiation.** The `serde_urlencoded` manifest expects
  `../../../niue-payments/niue-makoto/locale` relative to its package.
  The external package is absent from the catalog. The [independent
  implementation](locale/) implements only the interface exercised by
  `ue_language`. It has its own identity. Its rules come from the local
  `ue_language.spec.mkt` and the reference models in
  `libraries/serde_urlencoded/conformance/compare.py`. The
  [language fixture](locale-test.sh) first checks refusal without that
  sibling. It copies the implementation inside the isolated directory and
  runs 17 checks with the original consumer and language parser.

To repeat a demo separately, use the assembled catalog and a fresh
output directory.

```sh
assembled=$work/original/makoto/libraries
sh toolchain/maintainer/zeroize.sh "$assembled" "$work/wipe-again" --consumers
sh toolchain/maintainer/locale-test.sh "$assembled" "$work/language-again"
```

## UTF-8 allocation boundaries and CRC kernels

After bootstrapping, run `sh toolchain/maintainer/kernel-test.sh`.
An optional first argument selects the seed executable. The
[Makoto test driver](../../crates/makoto-cgen/tests/kernel_tests.mkt)
selects host and portable implementations and the inputs to Clang.
It runs each of the three tests with optimization and again with
AddressSanitizer and UndefinedBehaviorSanitizer.

The
[Makoto generator](../../crates/makoto-cgen/tests/utf8_kernel.mkt) produces
95 suffix cases from 19 complete and malformed sequences. The
[native fixture](../../crates/makoto-cgen/tests/differential/utf8_kernel.c)
places each applicable suffix at the end of a live allocation for lengths
0 through 144 at 16 offsets. The independent bitwise references for
[CRC-16](../../crates/makoto-cgen/tests/differential/crc16_kernel.c) and
[CRC-64](../../crates/makoto-cgen/tests/differential/crc64_kernel.c)
check table entries, alignment, dispatch boundaries and copy semantics.

The POSIX job compares the generated [cases](../../crates/makoto-cgen/tests/differential/utf8_cases.h)
and [build options](../../crates/makoto-cgen/tests/differential/kernel_tests.txt)
byte for byte. Windows CI uses those snapshots with `--windows x86_64` or
`--windows aarch64` and traps undefined behavior. The pinned Windows
Clang distribution lacks AddressSanitizer. On Windows x64 the runner
asks Clang whether the host supports PCLMUL before enabling it for the
native CRC tests. These checks need no external library catalog.

## Additional library checks

Run these in the repository checkout using the original catalog. The
bootstrap tools and C compiler must be available. All four suites use
Makoto drivers and can run with `PATH=/usr/bin:/bin`. Set `BIN` to
the bootstrap output directory if using a separate build tree.

```sh
sh toolchain/maintainer/chrono.sh
sh toolchain/maintainer/codecs.sh "$CATALOG"
sh toolchain/maintainer/hashes.sh "$CATALOG"
sh toolchain/maintainer/pbkdf2.sh "$CATALOG" "$(mktemp -d)/fixture"
```

The [chrono suite](chrono.sh) compares 146,132 records with a pinned
reference digest and checks the original tests and 163 contract
examples. The [codec suite](codecs.sh) compares two encodings, byte
acceptance and checksums against a separate Makoto implementation.
The package driver locks the original explicit dependency declarations.
An independent pass with `input.sh` frames the same modules and compares
the resulting bytes before running all eight tests in both modes.
The [hash suite](hashes.sh) compares the Makoto implementations against
88 pinned records. These are behavioral tests.

The [PBKDF2 experiment](pbkdf2/README.md) supplies two missing APIs in
a separate directory and pins the resulting compatibility sources. Its
ten tests and 303 output records do not establish a build of the original
dependency graph or close the outstanding source proofs.

### Tokio module tests

Use the pinned exports and the checked and ordinary compilers from one
bootstrap. Each test takes the original module and its wait dependency
from the catalog, runs its examples and tests, and exercises additional
clients. These checks cover individual modules. The complete package
also imports scheduling and network facilities outside this subset.

```sh
for module in oneshot semaphore joinset mpsc flight
do
    SANITIZE=1 sh "toolchain/tokio-$module-test.sh" \
        "$BIN/makoto-seed" "$BIN/makoto-checked" "$CATALOG"
done
```

### Reqwest pool

[The pool test](reqwest-pool-test.sh) assembles the original record
declarations, byte allocator, slot constructors, counters, drain and
statistics functions into a small module. The client checks the empty
pool, a failed reservation and shared cell allocation, per-origin
limits, checkout and eviction. It monitors unfreed allocations on exit.
The full HTTP client also needs the remaining transport dependencies.

```sh
SANITIZE=1 sh toolchain/maintainer/reqwest-pool-test.sh \
    "$BIN/makoto-seed" "$BIN/makoto-checked" "$CATALOG"
```

### Local transport tests

The listener, stream and TLS fixtures use loopback sockets. TLS
programs link against OpenSSL 3 or newer. Set `OPENSSL_PREFIX` to an
installation with `include`, `lib` and `bin` directories, or make
`pkg-config` and `openssl` available on the path. The catalog sweep
uses the same prefix when it links a TLS program.

The [TLS peer test](tls-test.sh) uses Python and ephemeral certificates
to exercise client and server verification, mutual authentication,
ALPN and certificate extraction. The [compatibility test](tls-legacy-test.sh)
checks the two verified 0.1 client operations available through `io`.
The listener and TLS server require `net`. The unverified client
primitive remains unsupported.

```sh
for test in socket-listener socket-client tls tls-legacy
do
    SANITIZE=1 STD_ROOT="$PWD/std" sh "toolchain/maintainer/$test-test.sh" \
        "$BIN/makoto-seed" "$BIN/makoto-checked"
done
```

### Locked Tokio and Iroha packages

The [Tokio test](tokio-test.sh) runs all nine linked modules. The
[Iroha test](iroha-test.sh) needs OpenSSL and runs all 86 modules.
It denies networking to the test executables where `sandbox-exec` is
available. Both check the original test count and checked examples
after resolving against a temporary lock. Set `CATALOG` to the
directory containing the pinned exports.

```sh
export SANITIZE=1
for suite in tokio iroha
do
    sh "toolchain/maintainer/$suite-test.sh" \
        "$BIN/makoto-seed" "$BIN/makoto-checked" "$BIN/makoto-package" "$CATALOG"
done
sh toolchain/maintainer/linear-upgrade-test.sh "$BIN/makoto-seed" "$BIN/makoto-checked"
sh toolchain/enum-record-test.sh "$BIN/makoto-seed" "$BIN/makoto-checked"
```


### Owned jobs and shared configuration

The [job vector test](../job-vector-test.sh) tracks heap ownership
through vector growth, replacement, movement into a mutex and cleanup.
The [Tonic queue test](tonic-queue-test.sh) extracts the original
records, twelve private pool helpers and their status and call
dependencies from the pinned sources. It exercises reservation,
duplicate waiters, a rejected submission, worker pickup, completion,
collection, cancellation and shutdown. This test excludes the transport
code. The [Reqwest test](reqwest-test.sh) uses the complete locked
package, including TLS. Use the OpenSSL configuration above.

```sh
export SANITIZE=1
sh toolchain/job-vector-test.sh "$BIN/makoto-seed" "$BIN/makoto-checked"
sh toolchain/maintainer/tonic-queue-test.sh "$BIN/makoto-seed" "$BIN/makoto-checked" "$CATALOG"
sh toolchain/maintainer/reqwest-test.sh "$BIN/makoto-seed" "$BIN/makoto-checked" "$BIN/makoto-package" "$CATALOG"
for suite in linear-flow immutable-shared retained record-transfer
do
    sh "toolchain/maintainer/$suite-test.sh" "$BIN/makoto-seed" "$BIN/makoto-checked"
done
```

### Message buffers and server state

The [message test](../message-test.sh) checks both the success and
early-return paths when a function takes a byte vector and updates a
reply. It also replaces an entire record behind an exclusive parameter.
The [range test](../vector-range-test.sh) writes through an exclusive
slice of a vector field. It checks that spare capacity cannot be read
or written through that slice.

The [server client](actix-server-test.sh) links six pinned modules,
including the server counters and admission semaphore. Its inputs come
from the catalog. It exercises local handles and makes no remote
connection. This check covers a subset of Actix Web. Use the same
OpenSSL configuration as the transport tests.

```sh
export SANITIZE=1
for suite in message vector-range maintainer/atomic maintainer/linear-field
do
    sh "toolchain/$suite-test.sh" "$BIN/makoto-seed" "$BIN/makoto-checked"
done
sh toolchain/maintainer/actix-server-test.sh "$BIN/makoto-seed" "$BIN/makoto-checked" "$CATALOG"
```

### Tonic workers and Actix transport

The [Tonic test](tonic-test.sh) uses the locked source stream of the
exported package. It checks the test names, output and number of
compiled examples for all 21 modules. It then replaces the empty
entry point in a temporary copy. A client starts one worker, clones
the pool and closes it through the clone before submitting a request.
The host monitor waits for the detached thread to finish and checks
the allocation count. This exercises pool startup and shutdown
without a remote endpoint.

The [Actix transport client](actix-transport-test.sh) adds socket
types and a retained server to the server tests. The [full Actix
test](actix-package-test.sh) checks 26 locked modules, binary output
from 17 offline tests and 482 checked proposals. A separate client
exercises connection state and HTTP parsing. Use the same OpenSSL
settings as the [local transport tests](#local-transport-tests).

```sh
export SANITIZE=1
sh toolchain/maintainer/tonic-test.sh "$BIN/makoto-seed" "$BIN/makoto-checked" "$BIN/makoto-package" "$CATALOG"
sh toolchain/maintainer/actix-transport-test.sh "$BIN/makoto-seed" "$BIN/makoto-checked" "$CATALOG"
sh toolchain/maintainer/actix-package-test.sh "$BIN/makoto-seed" "$BIN/makoto-checked" "$BIN/makoto-package" "$CATALOG"
sh toolchain/maintainer/disjoint-transport-test.sh "$BIN/makoto-seed" "$BIN/makoto-checked" "$CATALOG"
for suite in optional-choice linear-choice linear-rewrap linear-payload retained-option detached-task linear-token linear-handover disjoint-outcome
do
    sh "toolchain/maintainer/$suite-test.sh" "$BIN/makoto-seed" "$BIN/makoto-checked"
done
```

### WebSocket transport

The catalog pairs WebSocket with a Base64 export that lacks
`decoded_len` and a Getrandom manifest that declares `io`. The
[fixture](websocket-test.sh) first checks the original source lock.
It applies the repository's Getrandom service patch in a temporary
tree, adds [the length query](websocket/length.mkt) and reuses the
validity and size definitions from the Base64 release patch.
Its second source lock covers these changes. The original decoder
remains available for comparison on all 256 final bytes in five
positions or profiles and four additional inputs.

The 28 modules include the original WebSocket, HTTP/1 and Tokio sources.
The checked examples include 23 vacant transport cases. The separate
[enum tests](../linear-enum-test.sh) exercise two distinct active
payloads. Use the [transport setup](#local-transport-tests) for OpenSSL.

```sh
export SANITIZE=1
sh toolchain/linear-enum-test.sh "$BIN/makoto-seed" "$BIN/makoto-checked"
sh toolchain/maintainer/websocket-test.sh "$BIN/makoto-seed" "$BIN/makoto-checked" "$BIN/makoto-package" "$CATALOG"
```
