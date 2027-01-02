# 誠 Makoto

Makoto is an **AI-first systems programming language**. Its design favors explicit types,
contracts, invariants and termination measures even when writing them by hand is demanding.
AI agents can write and revise the code and proofs. Humans can review what the contracts
promise. The compiler checks the result.

Makoto requires **memory safety and formal correctness against the program's
specification** to compile. The compiler checks
ownership, initialization and loans, generates obligations for bounds, arithmetic,
termination and declared contracts, and independently replays evidence against those
obligations. An open obligation stops ordinary checking, building and execution.

**The compiler can use those proofs to make ordinary loops faster.** For example, a
precondition can prove a shift count is in range for every element of an array.
Once arithmetic safety is established, the native backend checks which elements each
iteration reads and writes. On macOS it can split a large, independent map across cores.
A shift count supplied at runtime can qualify in an ordinary build when it stays
constant throughout the loop. For a 64-bit word, the compiler proves the count is
below 64 and the emitted code checks it once before dispatch. Removing that bound
from the mixing example stops ordinary compilation. Ordinary builds of this kind need
a compiler built from this source. The `0.1.0-proof-compiler.4` download parallelizes
a runtime shift count only with `--release`.
A loop that reads an earlier iteration’s result keeps its sequential order. In a
[checked map](examples/parallel-map/src/map.spec.mkt), the compiler proves that each output word
equals its input plus 16. Removing one increment leaves that contract unproved and
stops code generation.

On an M4 Max, the compiler automatically parallelized a 65,535-word mixing loop.
With a scalar seed, median time fell from 278 µs on one thread to 131 µs (2.12×).
With two input slices, it fell from 289 µs to 147 µs (1.96×). Each measurement used
121 samples and the same kernel in both modes. Both runs used `--prove-result`,
which adds a contract specifying four rounds of 64-bit arithmetic for every output.
Ordinary Core and C emission checked all 34 obligations for the scalar seed and all
39 for the paired inputs. Changing the last shift from 31 to 30 fails compilation.
An independent audit also proved that every output lane in the emitted C callback
computes the specified result, including the scalar tail.
[Loop, contract and benchmark](examples/norito/benchmark/README.md#single-core-and-automatic-parallel-execution)

Proof search is untrusted. A release adds an *Ofuda*, which lets a third party independently
recheck the source proofs and reproduce the artifact.

```
pub fn binary_search(data: &[u32], target: u32) -> Option<usize>
    requires sorted(data)
    ensures match result {
        Some(k) => k < data.len() && data[k] == target,
        None => forall |i in 0..data.len()| data[i] != target,
    };
```

This contract permits *any* matching index. For three equal values,
`example binary_search([2, 2, 2], 2) admits Some(0);` can pass when the
implementation returns `Some(1)`. In this checkout, `kamotsu test` reports
both values. Use `forbids` for excluded outcomes and an assertion in a
`#[test]` for an exact execution result.

## Review a change to a contract

```sh
kamotsu --package approved review
kamotsu --package candidate check --expect-review "$APPROVED_REVIEW"
kamotsu compat --from approved --to candidate
```

Save the digest from the reviewed checkout as `APPROVED_REVIEW` outside the
candidate's control. A coordinated change to a transfer and its contract can
leave all 28 obligations green while rejecting transfers of the full balance.
The pin catches the edit and compatibility shows a concrete counterexample.
[Review signatures and repair measurements](docs/specification-review.md)
covers the release and independent verification steps, plus a runnable
[two-edit regression](scripts/check-contracts.py).

The bootstrap is at **stage S0**. The compiler trusts the front end, the
translation from Core to proof obligations, the embedded checker and its
interpreter, and the native toolchain. [Source proof audits](docs/native-proof-soundness.md)
and [ARM64 qualification](docs/arm64-qualification-inventory.md) identify the
specific statements and binaries checked independently.

## Rebuilding a compiler in Makoto

The [experimental toolchain](toolchain/README.md) contains a self-compiling
Makoto compiler, a local package driver and a source verifier for a subset of the language.
From a clean checkout, `sh toolchain/bootstrap.sh --snapshot` rebuilds the compiler
and package driver without Rust, compares successive generations,
regenerates and proves the pinned statements for the compiler, package
driver, two statement checkers and witness audit. It also tests the
arithmetic kernel, individual library modules and the complete
`ipaddr`, `language_tags` and `http1` packages. A C11 compiler and POSIX
host provide the native target. Use `sh toolchain/kit.sh` to package
and retest a standalone bootstrap.

The [compiler and verification results](docs/native-proof-tasks.md#binary-source-verification-and-standard-modules-on-2026-12-27)
separate source statements established by Makoto from stored witnesses
it can replay. The [library build report](docs/native-proof-tasks.md#library-checks-with-the-expanded-standard-library-on-2026-12-27)
lists the remaining failures in package locking and compilation.

With the [pinned catalog](docs/native-proof-tasks.md#library-packages-on-2026-12-26)
available locally, the Makoto driver can verify the 76 exported source
trees offline. The command checks file names, modes and contents against
the catalog, independently of whether the compiler supports each package.

```sh
target/toolchain/makoto-package verify-catalog "$CATALOG" libraries/export-sources.toml
```

The starting snapshot is generated C. To regenerate it independently,
`sh toolchain/bootstrap.sh --from-kamotsu` uses installed Kamotsu. The seed accepts a
subset of the language. The [source proof example](toolchain/README.md#verify-a-locked-source-package)
builds and verifies all seven unchanged acceptance packages, including
`ledger`, using the bootstrap tools and the system C toolchain. The separate
[source audit](toolchain/README.md) also replays direct, congruence, bounds and
division-free integer relations witnesses for the five frozen programs. It requires authenticated release pins. Keep using Kamotsu for full library packages,
production source proofs, releases and verification. See the [measured coverage](docs/native-proof-tasks.md#makoto-bootstrap-compiler).

## Trying the 0.2 services profile

The [services profile](kotowari/09-services.md) is in development. The
[retail fee schedule](examples/0.2/fees/src/fees.spec.mkt) uses private fields,
struct invariants and exact wide products. Its 151 proof obligations include
additivity of scheduled fees over split payments, per-charge waivers and
monotone tier selection. In the [split-payment regression](examples/0.2/fees/src/main.mkt),
the scheduled fee is 9 either way. The customer pays 7 in one charge and 3 in
two charges.

The [split example](examples/0.2/split/src/split.spec.mkt) merges two sorted
halves in place. It proves that the result is sorted and keeps the count of
each value. All 394 obligations replay.

All seven [services examples](examples/0.2/DEFINITION-OF-DONE.md) have
passed local release verification on Apple ARM64. They cover 4,220
source obligations with no open goals or assumptions. Specification
review is still required for publication. The [echo server](examples/0.2/echo)
explicitly permits its server loop to run indefinitely.

For a 0.2 release, Kamotsu reports what it checked against the program's
specification at stage S0. The trusted base includes the monomorphiser,
closure conversion, drop elaboration, Ukehi rules 2, intrinsic contracts
and the runtime components named in the Ofuda. The result depends on
those components and the recorded environment assumptions. For a partial
entry point such as `echo`'s `main::main`, the message “partially correct:
termination not proved” means the postcondition applies if the call returns.

The [key-value store](examples/0.2/kvstore) illustrates what those
checks mean. Two keys can land in the same bucket. When one value
changes, the table returns its previous value and preserves the other
key. The store saves the old value for undo. If allocation fails, the
contents and undo history must both stay unchanged.
A read returns an error only if a reservation failed. The demo checks
the bytes it reads and stops on the first failure. Its [regression tests](examples/0.2/kvstore/README.md#check-the-failure-paths)
exercise all 28 allocation attempts.

Native replay covered [all 2,031 store obligations](docs/native-proof-tasks.md#lookup-and-undo-in-the-linked-store),
including termination of the recursive undo history. The standalone
[collection](std/collections) and [string](std/text) libraries have
1,617 and 206 obligations respectively. Their totals overlap with
the store's.

Makoto 0.2 also includes [`std::uint`](std/uint/README.md) for unsigned
256-bit arithmetic. Import it with `use std::uint;`. The `uint::U256`
record supports checked and wrapping arithmetic, division and remainder,
logical shifts and 32-byte encodings in both byte orders. `uint::mul_div`
and `uint::mul_div_u256` divide the full product before narrowing.

For integers without a fixed width, use the built-in types `BigInt` and
`BigUint` with the ordinary operators. They hold every value exactly in
the interpreter, in native code and in constants, and a contract on them
is a statement about all integers. [`std::bigint`](std/bigint/README.md)
adds powers and conversion to and from decimal text.

The other services include [router](examples/0.2/router),
[amount](examples/0.2/amount) and [sorted](examples/0.2/sorted).
Linux ARM64 and x86-64 both reproduced the `fees` and `split` releases.
The Linux ARM64 run also checked `echo` with two overlapping TCP connections.

The [0.2 library exports](libraries/README.md#exporting-a-services-library)
cover `zeroize`, `getrandom`, `tempfile`, `iroha_observer_store`, `tungstenite`,
`toml` and `iroha_config_base`. The [configuration reader](libraries/studies/configuration/)
needs only file access. The TOML parser is pure. The random word functions now return `Result` so a caller can handle the OS
error code. Use `test --native --world FILE` to compare the interpreter
and checked native code on the same random bytes and clock readings.

The [settlement example](examples/0.2/settlement/src/main.mkt) checks the maximum
unsigned 64-bit price and quantity. To try the compiler from this checkout, run

```sh
sh toolchain/package.sh
mkdir -p target/makoto
tar -xzf target/packages/makoto-*.tar.gz -C target/makoto
target/makoto/bin/kamotsu --package examples/0.2/fees check
target/makoto/bin/kamotsu --package examples/0.2/split test
target/makoto/bin/kamotsu --package examples/0.2/router test
target/makoto/bin/kamotsu --package examples/0.2/echo check
target/makoto/bin/kamotsu --package examples/0.2/amount test
target/makoto/bin/kamotsu --package examples/0.2/sorted check
target/makoto/bin/kamotsu --package examples/0.2/kvstore test
target/makoto/bin/kamotsu --package examples/0.2/settlement test
```

[Qualification results](docs/native-proof-tasks.md#services-profile-02) list the
verified releases and audit limits. The [NiuePay benchmark](crates/makoto-cgen/benchmarks/reconciliation/README.md)
compares the fee aggregation kernel with optimized Rust on identical receipt columns.
The [payment variant](crates/makoto-cgen/benchmarks/reconciliation/payment.md)
proved 1,162 source obligations. On an Apple M1 Ultra, it beat the original
Rust reference in 81 of 120 million-row trials, with median paired speedup
1.126×. It led on all seven receipt distributions against that reference.
Giving Rust the same payment shortcut narrowed the lead to four of seven
in both runs.

The [opt-in grouped backend](crates/makoto-cgen/benchmarks/reconciliation/blocked.md)
uses handwritten ARM64 NEON for prepared columns. It passed 36/36 blocks
in each of four 120-pair studies against the optimized safe Rust columns
implementation. The median order-balanced speedup across blocks was
1.957× elapsed and 1.880× CPU. The [machine checks](formal/native/reconciliation/grouped-arm64.md)
apply to the pinned benchmark. These results cover one kernel on one
machine. A separate
[overflow comparison](crates/makoto-cgen/benchmarks/settlement/README.md)
checks the consequences of performing a payment multiplication before widening.

## Install Makoto

For [native Windows](#native-windows), use the PowerShell installer below.
On macOS, Linux or WSL, install the pinned distribution from the repository root.

```sh
sh site/makoto-lang.org/install.sh --from-dir site/makoto-lang.org/dist/v0.1.0-proof-compiler.4
```

Open a new terminal and run your first program.

```sh
kamotsu new hello
cd hello
kamotsu run
```

It prints `hello, world`. The installer checks both binaries against a false contract
before activating them. Creating, checking and running this program needs no Lean or C
toolchain.
For supported processors, shell setup and certified native builds, see the
[installation guide](https://makoto-lang.org/install/).

### Native Windows

Sign in to GitHub and open a successful [Package Makoto toolchain](https://github.com/soramitsu/makoto/actions/workflows/package-toolchain.yml)
run on `master`. Choose a commit you trust. Download `makoto-x86_64-pc-windows-msvc`
for x64 or `makoto-aarch64-pc-windows-msvc` for ARM64. These are CI builds.
The pinned website release above predates native Windows packages.

Extract the GitHub artifact once, leaving its inner ZIP intact. In PowerShell,
open the extracted directory and use the two SHA-256 values from that run’s
Windows job summary. Use the ZIP digest for your architecture, distinct from
GitHub’s outer artifact digest.

```powershell
$expected = Read-Host 'install.ps1 SHA-256 from the job summary'
if ((Get-FileHash -LiteralPath .\install.ps1 -Algorithm SHA256).Hash -eq $expected) {
    .\install.ps1 -FromDir . -Sha256 (Read-Host 'Windows ZIP SHA-256 from the job summary')
} else { throw 'Installer digest mismatch' }
kamotsu new hello
Set-Location hello
kamotsu run
```

The installer checks both tools with valid and false contracts before activating
them under `$env:LOCALAPPDATA\Makoto`. It adds the printed `bin` directory to
this session’s PATH. Add that directory to your user PATH to keep using it
in new terminals. Use `-Prefix` to choose another directory. For a ZIP hosted
at a direct HTTPS URL, replace `-FromDir .` with `-Uri <URL>` and retain the
independently obtained digest. Windows needs [LLVM](#trying-it) to build or
verify native executables. Checking and running the starter uses the embedded
checker and interpreter.

## What is here

This repository is the **0.1 bootstrap**: the language specification and a working toolchain
for sequential, total programs with owned arrays, borrowed slices and optional bounded,
call-scoped scratch storage. The compiler verifies the complete linked
program, including local Makoto source libraries. A library release packages the linked
Core and its evidence. A binary release also records the reproducible native executable.

| Path | Contents |
| --- | --- |
| [`libraries/`](libraries/README.md) | Importable Makoto libraries for Iroha and its Rust dependencies, with checked builds and independent comparison tests. |
| [`kotowari/`](kotowari/README.md) | 理 — the normative specification: charter and trust model, language, specification and proof constructs, Makoto Core, verification rules, toolchain, the 0.1 scope, roadmap, decision log |
| [`toolchain/`](toolchain/README.md) | The toolchain, in Makoto: the compiler of the bootstrap, the parser and **Misogi** formatter, the front end with **Shimenawa** ownership and effects, Makoto Core and its validator, the reference interpreter, **Ukehi** (proof obligations and their encoding in the logic), the native proof checker, **Saniwa** (kernel replay of proof evidence), the C and Metal back ends, **Ofuda** certificates and policy, **Harae** lints, **Kamotsu** (the build tool) and `makotoc` |
| `formal/lean/` | The trusted logic prelude and the untrusted proof library and automation (Lean 4.30, core only) |
| `formal/saniwa/` | The evidence exporter and the kernel replay driver |
| [`examples/`](examples/) | The seven acceptance packages, a verified parallel map and a Norito binary that decodes a frame. |
| [Learning functions](docs/learn.md) | Use `kamotsu learn` to benchmark and verify [integer models](examples/learn-general/README.md), [eight-hop graph networks](examples/learn-deep-graph/README.md), [node and edge features](examples/learn-features/README.md), [vector hidden states](examples/learn-hidden/README.md), [per-node outputs](examples/learn-outputs/README.md), [variable-length graph results](examples/learn-variable-graph/README.md), [stack-safe tree folds](examples/learn-fold/README.md), [vector tree folds](examples/learn-hidden-fold/README.md), [tree outputs](examples/learn-tree-outputs/README.md), [learned output lengths](docs/learn.md#learn-how-many-rows-to-return), [sequence generation](docs/learn.md#generate-a-sequence), [long graph and tree sequences](docs/learn.md#generate-longer-sequences), [learned stopping conditions](docs/learn.md#learn-when-to-stop), [custom predicates](docs/learn.md#learn-or-supply-a-stopping-predicate), [learned stopping functions](docs/learn.md#learn-a-stopping-function), [unseen states](docs/learn.md#learn-a-stop-rule-for-unseen-states), [loop fusion](examples/learn-fusion/README.md), [nested fusion](examples/learn-nested-fusion/README.md), [dependent fusion](examples/learn-dependent-fusion/README.md), [loop-carried dependencies](examples/learn-prefix-fusion/README.md), [verified graph and tree optimizations](docs/learn.md#verify-optimized-models-in-makoto), [loop invariant discovery](docs/learn.md#discover-a-loop-invariant), [multivariate polynomials](docs/learn.md#learn-multivariate-polynomial-invariants), [coupled polynomial invariants](docs/learn.md#learn-two-coupled-loop-states), [boxed-tree allocation](examples/learn-stack-reuse/README.md), [stack-safe traversal, allocation and cleanup](docs/learn.md#choose-a-stack-safe-traversal), [independent tree pruning schedules](docs/learn.md#compare-separate-boxed-tree-visitors), [allocation retries](examples/learn-allocations/README.md), [equivalence proofs](docs/learn.md#prove-equivalence-to-a-teacher), [sequence models](examples/learn-shapes/README.md) and [scalar and lookup functions](examples/learn/README.md). |
| [Minimizing a function](examples/learn-minimize/README.md) | Find a low-cost input with `kamotsu learn --minimize`. See the [literature review and benchmarks](docs/learn-minimize.md) for full-width integer search and stopping criteria. |
| [Learning a starting point](examples/learn-warm-start/README.md) | Use `kamotsu learn --warm-start` to seed an existing search loop and time how quickly it reaches each input's threshold. |
| [Metal backend and tuner](docs/metal.md) | Emit a checked function as Metal, rank launch settings on a Mac and test the fastest candidate against reference output. |
| `docs/` | The founding outline and the design-review rounds that shaped the specification |

<a id="trying-it"></a>

## Build from source

Building the compiler requires a C11 compiler and POSIX utilities. The repository carries
the compiler of the bootstrap as [generated C](toolchain/README.md), and that compiler builds
everything else from Makoto source. Native executable builds and verification use the
C-to-Clang recipe for the build host.

| Host | Native tools | Executable |
| --- | --- | --- |
| Apple silicon macOS | Xcode | ARM64 Mach-O |
| ARM64 or x86-64 Linux | Debian-style Clang, LLD and musl. On Ubuntu install `clang lld musl-dev libclang-rt-dev`. | Static musl ELF |
| ARM64 or x86-64 Windows | Install LLVM with `clang.exe` and `lld-link.exe` under `C:\Program Files\LLVM\bin`. | PE32+ console `.exe` |

The toolchain itself builds on macOS and Linux. It has no working Windows build of
Kamotsu yet.

On Windows, use an NTFS volume for pinned source exports that contain executable Git files.
Kamotsu preserves their executable mode in a named stream and checks it on reload.
The [Windows services recipes](docs/windows-services.md) also support 0.2 tasks,
files, TCP, time, random bytes, arguments and environment snapshots on both hosts.
The optional [static Windows provider](docs/windows-services.md#static-tls-and-cryptography)
adds TLS 1.3 clients, TLS servers and cryptographic operations on both architectures.

```sh
sh toolchain/package.sh --output target/packages
sh site/makoto-lang.org/install.sh --from-dir target/packages
```

On Linux set `CC=musl-gcc`, because the programs are static. The script writes an archive
with both commands and the programs that Kamotsu starts. Two builds of one source with the
same C compiler give the same bytes. `--source` adds an archive of everything that the build
read, and the script in it builds the same archives again.

The examples and libraries that link other packages need the independent
[Kamotsu library repositories](libraries/README.md). Fetch them once with Git and
Python 3.11 or newer. After that everything works locally.

```sh
python3 libraries/checkout.py
```

This source build uses the embedded checker by default for projects with no proof profile or lock.
New projects also select it in `Kamotsu.toml`. The starter checks and runs without Lean or elan.
Release and independent verification each require a trusted specification
signature by default. See [how to sign a specification](docs/specification-review.md).
The starter has only a private entry point. Use `--unreviewed` for a local
rehearsal on macOS or Linux. This flag works only if every policy permits
zero reviews. All proof, example, policy and artifact checks still run.

```sh
kamotsu new hello
cd hello
kamotsu check
kamotsu run
kamotsu build --release --unreviewed
kamotsu verify --unreviewed target/release/hello.ofuda target/release/hello
```

On Windows, Kamotsu prints the generation directory after the build. The
`target/release` file contains its digest. Create the starter, run its executable and
independently verify it from PowerShell.

```powershell
kamotsu new hello
Set-Location hello
kamotsu build --release --unreviewed
$generation = Join-Path 'target/releases' (Get-Content 'target/release')
& "$generation/hello.exe"
kamotsu verify --unreviewed "$generation/hello.ofuda" "$generation/hello.exe"
kamotsu build --release --unreviewed --locked
```

For an existing example such as `examples/transfer`, run the following in a working copy
of the package. The first successful release selects native proofs in its lock.

```sh
kamotsu build --release --unreviewed --native-proofs
kamotsu build --release --unreviewed --locked
kamotsu verify --unreviewed target/release/transfer.ofuda target/release/transfer
```

`kamotsu proof-coverage --report coverage.json` measures native replay without updating
the lock. `kamotsu explain <obligation-id>` shows a single claim and its premises.
Makoto replayed all 2,747 obligations on signed Norito `5d44e692`, all 2,804 on `00df9543`, and all 317 in the seven acceptance packages. A separate Lean release proved each of the same 5,868 propositions with an empty assumption ledger. Normal native builds and verification use the embedded checker.
The [native proof task list](docs/native-proof-tasks.md) records the pins, release checks and commands to reproduce them.

To check packages, inspect obligations and verify releases from Codex, [connect the local Makoto MCP server](docs/makoto-mcp.md).

To inspect the Iroha source libraries, run these commands from the repository root.
The plan shows the packages and declarations that the compiler will use. The second
command traces every path from Iroha to its selected SHA-2 library. Both work offline
before the package's proofs are complete.

```sh
kamotsu --package libraries/iroha plan --release
kamotsu --package libraries/iroha why sha2 --all-paths
```

To build several independent roots, list their directories in `Kamotsu.workspace.toml`.
Each member keeps its own package lock, policy and published artifacts.

```toml
[workspace]
members = ["service", "client"]
```

```sh
kamotsu plan --workspace --release
kamotsu build --workspace --release --policy verifier.toml --reviews approvals
kamotsu --package service why --rebuild replay
```

Native builds share proof witnesses between checkouts. Every hit is replayed against the
regenerated goal. The release still reproduces its artifact and publishes an evidence
bundle that can be verified independently.

To compile Norito from reviewed Git revisions, create a separate package directory.
With the three pinned library checkouts beside the catalog, this sequence runs offline.

```sh
mkdir norito-pinned
kamotsu --package norito-pinned fetch --catalog libraries/sources.toml --root norito
kamotsu --package norito-pinned plan --release
kamotsu --package norito-pinned bundle export norito.sources
kamotsu bundle verify norito.sources
```

The last command works after moving the bundle. Supply `--expect-source-lock DIGEST`
to check it against the source lock you reviewed. A pinned release ships the same
source bundle beside its Ofuda and evidence. [Package management and verification](docs/design/kamotsu-package-management.md)

A pinned package can declare `codec = { registry = "example", version = "^1.2" }` in
`[dependencies]`. Resolve the root with `fetch --index FILE --root NAME --expect-index DIGEST`.
The source lock records the chosen versions. `why codec --all-paths` shows which
manifests constrained that choice. [Registry commands and index format](kotowari/05-toolchain.md#registry-version-ranges)

Packages with generated source can pin a Wasm tool and declare exactly which files it reads and writes. The catalog revision of `iroha_pasta` ships its generator. Run `kamotsu --package libraries/iroha_pasta generate --check` to check that both the Vesta implementation and its contract match the Pallas sources. [Verify Vesta from a fresh checkout](libraries/generators/iroha_pasta/README.md)

Ordinary compilation tries the embedded checker first. A package configured for
the Lean-backed profile can fall back to its proof scripts and pinned Lean 4.30.0
toolchain. To build its formal libraries, run `(cd formal/lean && lake build)`.
`kamotsu prove --lean-proofs` selects that profile for a separate proof-production run.
The Lean producer's default timeout is 120 seconds per step and can be set with
`SANIWA_PRODUCER_SECONDS` from 1 through 1800.

## A first lesson in Makoto 0.2

Use `use pantry::{paw, MILK};` to bring two names into a lesson together.
A [constant function](kotowari/01-language.md#821-constant-functions) can read
a byte string or fill an array while the compiler builds the program.

Run `kamotsu test --classroom` for [Pip's hints](docs/classroom.md) beside
the original errors. If an eligible test assertion stays open under
`makoto-linear/4`, Kamotsu explains how to opt in to replay under
`makoto-linear/5`. Run `kamotsu build --explain-performance` to
[see the compiler's decisions](docs/performance.md) for each function.

## Unit tests and line coverage

**Makoto packages.** From the directory containing `Kamotsu.toml`, run `kamotsu test`
to prove the package and execute its `#[test]` functions and spec examples. Add
`--coverage` to print the fraction of executable lines reached and write a
Codecov-compatible LCOV report to `target/coverage/lcov.info`. From a source checkout,
this command runs the shipped parallel-map suite.

```sh
kamotsu --package examples/parallel-map test --coverage
```

Use `--coverage-report FILE` to choose the LCOV destination relative to the current
directory. For examples of writing tests, see the [transfer test functions](examples/transfer/src/main.mkt)
and [input/output examples](examples/transfer/src/bank.spec.mkt).

Each line where an executable Core statement starts in the root package
gets a hit (1) or a miss (0), including lines in uncalled functions. Tests and
examples contribute to one report. Proofs and spec declarations have no executable
line entries. A completed suite with a failing test still writes its report and
returns a failing exit status. With `--native`, Kamotsu also checks native execution
against the interpreter and reports the interpreter’s line coverage. Source paths are relative to the
working directory when it contains the package, otherwise to the package itself.

The parallel-map suite reaches 25 of its 28 executable lines. The three others are
the 65,535-word entry point, which the tests do not call. Its release build runs it
and exits with status 0.

```sh
kamotsu --package examples/parallel-map test --coverage-report target/parallel-map.info
kamotsu --package examples/parallel-map build --release --unreviewed
examples/parallel-map/target/release/parallel-map
```

**The toolchain itself.** Rebuild the compiler of the bootstrap, then run the
checks of each component from the repository root. They compile the component from
its Makoto source, run its `#[test]` functions and compare it with stored results,
with a second model or with refused inputs.

```sh
sh toolchain/bootstrap.sh --snapshot
sh toolchain/check-tools.sh target/toolchain/makoto-seed
sh toolchain/check-tools.sh target/toolchain/makoto-seed syntax front cgen
```

The names after the compiler select parts. The first lines of
[`check-tools.sh`](toolchain/check-tools.sh) list them. `JOBS` sets how many run at
once. A part that this host cannot run completely says so.

Two more scripts test the finished `kamotsu` and `makotoc` on whole packages and
compare every command with a recorded transcript. The first command builds both
programs. Leave it out if `target/makoto` has them already.

```sh
sh toolchain/driver/build.sh target/toolchain/makoto-seed target/makoto
sh toolchain/commands/check.sh --program target/makoto/bin/kamotsu
sh toolchain/package-tests/check.sh --program target/makoto/bin/kamotsu
```

Both take part names too, such as `execute` or `service-packages`. The second one
uses the pinned libraries, Lean, OpenSSL and the native build tools where a part
needs them. It names each part that did not run and then exits with status 3.
On Ubuntu 24.04 install the native release tools before the C back end checks.

```sh
sudo apt-get install clang lld musl-dev libclang-rt-dev musl-tools
```

CI runs the same scripts. No line coverage of the toolchain is measured.

## Compiler assurance and release verification

Successful compilation guarantees the program meets its explicit specification under
Makoto's source semantics, relative to the trusted base. At **assurance stage S0**, that base
includes the front end, the obligation generator, the goal translation and the proof
checker. Running generated native code also relies on the trusted C back end, the system
C compiler and the execution environment. Contract authors are responsible for expressing
the intended behavior. [Kotowari charter](kotowari/00-charter.md)

`kamotsu verify` independently regenerates the goals from source, replays the recorded
evidence and reproduces the artifact byte for byte. Each Ofuda names the trusted components
and execution assumptions for that release.

## Status

With Lean hidden, the packaged compiler proved all 2,804 obligations in the corrected
local Norito library and all 2,814 in the executable example. The executable decoded
a 51-byte frame. These checks use the ordinary `kamotsu check` and `kamotsu build`
commands. [Compiler checks and exact source revisions](docs/native-proof-tasks.md)

The table records the Lean profile’s proof automation and hand-written scripts for the seven
acceptance packages. The [native proof task list](docs/native-proof-tasks.md) tracks releases
and mutation tests with the embedded checker.

| Package | What is proved | Obligations | By the automation | By hand-written scripts |
| --- | --- | ---: | ---: | ---: |
| `transfer` | exact debit and credit, conservation, no change on failure | 28 | 28 | 0 |
| `search` | binary search: found index matches, `None` excludes every index, terminates | 53 | 53 | 0 |
| `fill` | in-place range fill with its frame | 54 | 54 | 0 |
| `mask` | bit-mask toggle against a pure model, involution | 11 | 11 | 0 |
| `codec` | little-endian `u16` codec against pure models, both round trips | 52 | 50 | 2 |
| `divrem` | truncating quotient and remainder laws, the two exceptional cases | 42 | 38 | 4 |
| `ledger` | two-slot transfer in a slice; `sum` conserved, by induction | 77 | 73 | 4 |

The soundness regression fixtures of [`kotowari/06-bootstrap.md`](kotowari/06-bootstrap.md)
§4 — small programs that an unsound toolchain would certify — are each refused (or, where
marked, accepted) end to end.

General-purpose heap allocation, generics and traits, enums with payloads, first-class
references, user-managed threads, certified native library ABIs, a hosted package registry, AI proof providers and verified code
generation are future work. The toolchain rejects programs
that use them rather than accepting them with weaker checking. Known limits of the bootstrap
are listed in chapter 06 §6.

## Norito interoperability

The [Norito package](examples/norito/README.md) implements the uncompressed Iroha binary
wire format in Makoto. Its comparison tool exchanges typed frames with an independent
Makoto reference across the fixed, compact and dense layouts. It also checks the archived
results of the comparison with the Rust crate of Iroha.

The native backend selects hardware instructions for recognized CRC64 and
UTF-8 loops in ordinary Makoto source. It can combine a payload copy and
checksum into one pass, hoist slice bounds checks, reuse validation of
immutable inputs across calls, and schedule large, independent pointwise
loops over one or more input slices on multiple macOS cores.

The archived Lean-backed release replayed all 2,747 source obligations for its recorded
compiler and dependency revisions. The [current coverage report](docs/native-proof-tasks.md)
tracks replay against the goals generated by this compiler. Native code generation remains trusted.

[Source verification](examples/norito/README.md#verification) · [Compiler coverage](toolchain/cgen/README.md) · [Prevalidated strings](examples/norito/benchmark/typed.md) · [Rust comparisons](examples/norito/benchmark/README.md)

## Relationship to Kotodama and Iroha

Makoto is the general-purpose systems language; Kotodama remains the smart-contract
language. The design follows the practice established by Kotodama's verification work
(specifications in source, untrusted search, a small kernel, deterministic limits, no flag
that bypasses a proof) and is meant to share its infrastructure;
[`kotowari/07-kotodama.md`](kotowari/07-kotodama.md) records the correspondence.

## Licence

Apache-2.0.
