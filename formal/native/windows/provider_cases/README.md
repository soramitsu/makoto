# Windows provider checks

Build Kamotsu from this checkout. The native program derives test inputs,
reads authenticated source spans, checks the Lean schedules and examines
the scalar predicate in an already verified PE image. The launchers run
outside tools in fresh directories.

## Audit host

Put the [pinned Lean](../../../lean/lean-toolchain), `leanchecker`, `xxd`
and a C11 compiler named `cc` on the tool path. From the repository root run

```sh
export KAMOTSU="$PWD/target/makoto/bin/kamotsu"
sh formal/native/windows/provider_cases/test.sh
```

The [test](test.sh) builds an isolated package unless given a path to a
prebuilt executable. It checks two small PE fixtures and their mutations,
then compiles three independent Lean models, compares the exact axiom
reports and replays the compiled modules with `leanchecker`.

* [Scalar](src/scalar.mkt) finds a single copy of the reviewed procedure
  and a direct call or jump passing the order from read-only data. The
  fixture images isolate the relevant sections. The release caller still
  relies on Kamotsu's full image verification. The arithmetic comparison
  uses byte ordering independently of the assembly flag models.
* [Argon2](src/argon.mkt) generates 36 permutations and 144 cost cases.
  The input words include SHAKE256 outputs for 32 one-byte seeds. A cyclic
  row shift supplies the specification independently of the provider's
  in-place updates.
* [ChaCha20](src/windows.mkt) compiles the host length guard, consumes
  exactly 233 signed return values, checks successful lengths and compares
  each admission with Lean. The 24 stream blocks come from the pinned
  [reference vectors](../../../../scripts/windows-crypto/vectors.json).

Set `MAKOTO_OPENSSL` to an absolute path to the cached source archive
to include the [OpenSSL comparisons](src/source.mkt). This also needs
`jq`, `shasum` and `tar`. The script verifies the compressed bytes against
[providers.json](../../../../crates/makoto-cgen/src/recipe/windows/providers.json)
before extracting two files. Makoto checks each file digest before using
its contents. The host C probe adapts the entry and exit to the local OS.

## Native Windows

Use PowerShell 7.4 or newer for byte-preserving redirection. After
[provisioning the providers](../../../../scripts/windows-crypto/setup.ps1),
run the following on the matching host with `x86_64` or `aarch64`.

```powershell
& ./formal/native/windows/provider_cases/run.ps1 -Architecture x86_64
```

The launcher checks the native architecture, builds the probe with Clang
and LLD and runs it. Pass `-Clang`, `-Kamotsu` or `-Archive` for alternative
tool and cache locations. On an audit host, use `-SourceOnly` instead of
`-Architecture` with the local Kamotsu and archive paths to verify the
sources and generate the C program without running a Windows executable.

These comparisons cover the selected routines and boundary cases. They
do not establish correspondence for the rest of the linked provider.
