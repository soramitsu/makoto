# 誠 Makoto

*Truth, by construction.* — a proof-first systems programming language.

Rust made memory safety a requirement of compilation. Makoto makes **proven conformance to an
explicit specification a requirement of release**: `kamotsu build --release` produces an
executable only if every proof obligation of the program — memory safety, arithmetic safety,
termination and its declared contracts — has been accepted by an independent proof kernel,
and it emits a certificate (an *Ofuda*) from which a third party can re-check exactly what
was proved and exactly which executable was built.

Proof *search* (tactics, and eventually AI) is untrusted; proof *checking* is deterministic
and done by a small kernel.

```
pub fn binary_search(data: &[u32], target: u32) -> Option<usize>
    requires sorted(data)
    ensures match result {
        Some(k) => k < data.len() && data[k] == target,
        None => forall |i in 0..data.len()| data[i] != target,
    };
```

## Install Makoto

On macOS or Linux, paste this command into a terminal. On Windows, use a Linux terminal in WSL.

```sh
curl --proto '=https' -fsSL https://makoto-lang.org/install.sh | sh
```

Open a new terminal and run your first program.

```sh
kamotsu new hello
cd hello
kamotsu run
```

It prints `hello, world`. The installer includes Kamotsu and the Makoto compiler.
Creating, checking and running this program needs no Rust, Lean or C toolchain.
For supported processors, shell setup and certified native builds, see the
[installation guide](https://makoto-lang.org/install/).

## What is here

This repository is the **0.1 bootstrap**: the language specification and a working toolchain
for sequential, total, allocation-free programs. Both checked and certified builds can link
local Makoto source libraries. A library release certifies the complete linked Core program.
A binary release also reproduces the native executable.

| Path | Contents |
| --- | --- |
| [`libraries/`](libraries/README.md) | Importable Makoto libraries for Iroha and its Rust dependencies, with checked builds and independent comparison tests. |
| [`kotowari/`](kotowari/README.md) | 理 — the normative specification: charter and trust model, language, specification and proof constructs, Makoto Core, verification rules, toolchain, the 0.1 scope, roadmap, decision log |
| `crates/` | The toolchain, in Rust: `makoto-syntax` (parser, **Misogi** formatter), `makoto-front` (type and mode checking, **Shimenawa** ownership and effects, lowering), `makoto-core` and `makoto-validate` (the single typed IR), `makoto-interp` (reference interpreter), `ukehi` (**Ukehi** — proof obligations and their encoding in the logic), `saniwa` (**Saniwa** — kernel replay of proof evidence), `makoto-cgen` (C back end), `ofuda` (**Ofuda** certificates, policy), `harae` (**Harae** lints), `kamotsu` (**Kamotsu** — the build tool), `makotoc` |
| `formal/lean/` | The trusted logic prelude and the untrusted proof library and automation (Lean 4.30, core only) |
| `formal/saniwa/` | The evidence exporter and the kernel replay driver |
| `examples/` | The seven acceptance packages |
| `docs/` | The founding outline and the design-review rounds that shaped the specification |

<a id="trying-it"></a>

## Build from source

Requirements: stable Rust (1.94 or later), Lean 4.30.0 (via `elan`), and the system C
compiler on arm64 macOS. Fetch the independent [Kamotsu library repositories](libraries/README.md) once with Git and Python 3.11 or newer. After the dependencies are available, the compiler works locally.

```bash
python3 libraries/checkout.py
cargo build --workspace
```

```bash
cd formal/lean && lake build
```

Then, in an example package such as `examples/transfer`, with `target/debug` on your `PATH`:

```bash
kamotsu check
```

```bash
kamotsu test --native
```

```bash
kamotsu build --release
```

```bash
kamotsu verify target/release/transfer.ofuda target/release/transfer
```

`kamotsu explain <obligation-id>` shows one obligation in source terms and in the logic;
`kamotsu prove` reports what is open; `makotoc emit-core --pretty` and `makotoc emit-c` show
the intermediate forms.

If proof production times out with `W0012`, retry on a quieter host or set a longer deadline,
for example `SANIWA_PRODUCER_SECONDS=900 kamotsu build --release`. The default is 120 seconds
per producer step. The host accepts whole seconds from 1 through 1800. Independent replay
and the kernel checks stay the same.

## What a release means — and what it does not

A release accepted by `kamotsu verify` establishes, with no assumptions beyond the
verifier's own machine: the kernel accepted proof terms at exactly the goals the verifier
regenerated from the sources, none missing and none extra, and a rebuild reproduced the
artifact byte for byte.

That this implies the program meets its specification rests on a stated trusted base. The
bootstrap is **assurance stage S0**: the front end, the obligation generator and the C back
end (with the system C compiler) are trusted and unverified; only the proofs themselves are
kernel-checked. Every Ofuda says so. Makoto proves conformance to specifications; it cannot
establish that a specification says what its authors meant. See
[`kotowari/00-charter.md`](kotowari/00-charter.md).

## Status

All seven acceptance packages release and verify offline under the built-in strict policy,
and each deliberate mutation of them is refused for the reason the specification states.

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

Not in 0.1: heap allocation, generics and traits, enums with payloads, first-class
references, user-managed threads, native library ABIs and a registry, AI proof providers, verified code
generation. The specification marks each as future work, and the toolchain rejects programs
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

Independent verification replayed all 2,747 source obligations for the pinned
Norito package and its dependencies. Native code generation remains trusted.

[Source verification](examples/norito/README.md#verification) · [Compiler coverage](crates/makoto-cgen/NOTES.md) · [Prevalidated strings](examples/norito/benchmark/typed.md) · [Rust comparisons](examples/norito/benchmark/README.md)

## Relationship to Kotodama and Iroha

Makoto is the general-purpose systems language; Kotodama remains the smart-contract
language. The design follows the practice established by Kotodama's verification work
(specifications in source, untrusted search, a small kernel, deterministic limits, no flag
that bypasses a proof) and is meant to share its infrastructure;
[`kotowari/07-kotodama.md`](kotowari/07-kotodama.md) records the correspondence.

## Licence

Apache-2.0.
