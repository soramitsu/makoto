# 誠 Makoto

Makoto is an **AI-first systems programming language**. Its design favors explicit types,
contracts, invariants and termination measures even when writing them by hand is demanding.
AI agents can write and revise the code and proofs. Humans can review what the contracts
promise. The compiler checks the result.

Rust makes memory safety a requirement of compilation. Makoto requires **memory safety and
formal correctness against the program's specification** to compile. The compiler checks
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

## Install Makoto

The compiler-enforced distribution is available from this checkout. On macOS or Linux,
run the following from the repository root. On Windows, this shell installer runs in WSL.
For native Windows executables, use the Windows build instructions below.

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
before activating them. Creating, checking and running this program needs no Rust, Lean
or C toolchain.
For supported processors, shell setup and certified native builds, see the
[installation guide](https://makoto-lang.org/install/).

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
| `crates/` | The toolchain, in Rust: `makoto-syntax` (parser, **Misogi** formatter), `makoto-front` (type and mode checking, **Shimenawa** ownership and effects, lowering), `makoto-core` and `makoto-validate` (the single typed IR), `makoto-interp` (reference interpreter), `ukehi` (**Ukehi** — proof obligations and their encoding in the logic), `saniwa` (**Saniwa** — kernel replay of proof evidence), `makoto-cgen` (C back end), `ofuda` (**Ofuda** certificates, policy), `harae` (**Harae** lints), `kamotsu` (**Kamotsu** — the build tool), `makotoc` |
| `formal/lean/` | The trusted logic prelude and the untrusted proof library and automation (Lean 4.30, core only) |
| `formal/saniwa/` | The evidence exporter and the kernel replay driver |
| [`examples/`](examples/) | The seven acceptance packages, a verified parallel map and a Norito binary that decodes a frame. |
| `docs/` | The founding outline and the design-review rounds that shaped the specification |

<a id="trying-it"></a>

## Build from source

Building the compiler requires stable Rust 1.94 or later. Native executable builds and
verification use the C-to-Clang recipe for the build host.

| Host | Native tools | Executable |
| --- | --- | --- |
| Apple silicon macOS | Xcode | ARM64 Mach-O |
| ARM64 or x86-64 Linux | Debian-style Clang, LLD and musl. On Ubuntu install `clang lld musl-dev libclang-rt-dev`. | Static musl ELF |
| ARM64 or x86-64 Windows | Rust's native MSVC toolchain to build Kamotsu. Install LLVM with `clang.exe` and `lld-link.exe` under `C:\Program Files\LLVM\bin`. | PE32+ console `.exe` |

On Windows, use an NTFS volume for pinned source exports that contain executable Git files.
Kamotsu preserves their executable mode in a named stream and checks it on reload.

Fetch the independent [Kamotsu library repositories](libraries/README.md) once with Git and Python 3.11 or newer. After the dependencies are available, the compiler works locally.

```bash
python3 libraries/checkout.py
cargo build --workspace
```

This source build uses the embedded checker by default for projects with no proof profile or lock.
New projects also select it in `Kamotsu.toml`. The starter checks and runs without Lean or elan.
On macOS and Linux, build and verify the starter with these commands.

```sh
kamotsu new hello
cd hello
kamotsu check
kamotsu run
kamotsu build --release
kamotsu verify target/release/hello.ofuda target/release/hello
```

On Windows, Kamotsu prints the generation directory after the build. The
`target/release` file contains its digest. Create the starter, run its executable and
independently verify it from PowerShell.

```powershell
kamotsu new hello
Set-Location hello
kamotsu build --release
$generation = Join-Path 'target/releases' (Get-Content 'target/release')
& "$generation/hello.exe"
kamotsu verify "$generation/hello.ofuda" "$generation/hello.exe"
kamotsu build --release --locked
```

For an existing example such as `examples/transfer`, run the following in a working copy
of the package. The first successful release selects native proofs in its lock.

```sh
kamotsu build --release --native-proofs
kamotsu build --release --locked
kamotsu verify target/release/transfer.ofuda target/release/transfer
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
kamotsu build --workspace --release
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

## Unit tests and line coverage

**Makoto packages.** From the directory containing `Kamotsu.toml`, run `kamotsu test`
to prove the package and execute its `#[test]` functions and spec examples. Add
`--coverage` to print the fraction of executable lines reached and write a
Codecov-compatible LCOV report to `target/coverage/lcov.info`. From a source checkout,
this command runs the shipped parallel-map suite.

```sh
cargo run --locked -p kamotsu -- --package examples/parallel-map test --coverage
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

The parallel-map regression exports two reports from the repository root.

```sh
KAMOTSU_PARALLEL_MAP_COVERAGE_DIR="$PWD/target" cargo test --locked -p kamotsu --lib parallel_map_full_entry_coverage
```

`target/parallel-map.info` records the checked unit tests and spec examples (25/28
executable lines). `target/parallel-map-full.info` also records the 65,535-word
entry point (28/28 lines). The regression replays the source proofs, executes the
full entry with runtime contract reevaluation disabled, and checks its exit status.

**Rust compiler workspace.** Run `cargo unit` from this repository to test the
libraries and binaries. Source selection tests use Git with local repositories.
The C backend tests use the host compiler listed under
[Build from source](#build-from-source). For coverage, install the Rust LLVM tools and
`cargo-llvm-cov` once for the active toolchain.

```sh
rustup component add llvm-tools-preview
cargo install --locked cargo-llvm-cov --version 0.6.21
cargo coverage
```

`cargo coverage` prints Rust unit-test coverage per file and for the workspace.
`cargo codecov` runs the same tests and writes LCOV to `target/rust-unit.info`.
After a coverage run, `cargo llvm-cov report --lcov --output-path target/rust-unit.info`
exports the existing measurements without rerunning the tests.
With the pinned libraries from the source-build instructions and the host’s native build
tools installed, run `cargo coverage --tests --release` to include the workspace
integration suites. Add `--fail-under-lines PERCENT` to enforce a line-coverage floor.
CI publishes the Rust and sample Makoto reports together in the `line-coverage` artifact.
The Ubuntu coverage job reports the workspace total and requires Rust unit tests to
cover more than 90% of lines. It divides the sum of the LCOV hit counts (`LH`) by
the sum of the line counts (`LF`) in `rust-unit.info`.

To reproduce the CI measurement on Ubuntu 24.04, install the native release
tools and enable the Linux recipe tests.

```sh
sudo apt-get install clang lld musl-dev libclang-rt-dev
cargo codecov --features linux-recipe-tests
```

Use `cargo coverage --features linux-recipe-tests` for a terminal summary.
Without this feature, the Linux tests that need the release toolchain are marked
as ignored. Coverage varies by host and installed tools.

[More report formats](https://github.com/taiki-e/cargo-llvm-cov#usage)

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
wire format in Makoto. Its comparison tool exchanges typed frames with the Rust crate
in an Iroha checkout across the fixed, compact and dense layouts.

The native backend selects hardware instructions for recognized CRC64 and
UTF-8 loops in ordinary Makoto source. It can combine a payload copy and
checksum into one pass, hoist slice bounds checks, reuse validation of
immutable inputs across calls, and schedule large, independent pointwise
loops over one or more input slices on multiple macOS cores.

The archived Lean-backed release replayed all 2,747 source obligations for its recorded
compiler and dependency revisions. The [current coverage report](docs/native-proof-tasks.md)
tracks replay against the goals generated by this compiler. Native code generation remains trusted.

[Source verification](examples/norito/README.md#verification) · [Compiler coverage](crates/makoto-cgen/NOTES.md) · [Prevalidated strings](examples/norito/benchmark/typed.md) · [Rust comparisons](examples/norito/benchmark/README.md)

## Relationship to Kotodama and Iroha

Makoto is the general-purpose systems language; Kotodama remains the smart-contract
language. The design follows the practice established by Kotodama's verification work
(specifications in source, untrusted search, a small kernel, deterministic limits, no flag
that bypasses a proof) and is meant to share its infrastructure;
[`kotowari/07-kotodama.md`](kotowari/07-kotodama.md) records the correspondence.

## Licence

Apache-2.0.
