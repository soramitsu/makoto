# TLS and cryptography on macOS and Linux

A 0.2 program that links a TLS operation or an OpenSSL-backed cryptographic operation needs
OpenSSL. This guide covers the static provider that releases link. The rules are in
[chapter 05 §11.6](../kotowari/05-toolchain.md), *Unix static provider*.

| Host | Checked build (`build`, `test --native`) | Release and `verify` |
| --- | --- | --- |
| macOS, Apple ARM64 | OpenSSL of Homebrew, `/opt/homebrew/opt/openssl@3` | provider, `cc-macos-arm64/3` |
| Linux, x86-64 and ARM64 | provider | provider, `cc-linux-x86_64-musl/3`, `cc-linux-arm64-musl/3` |

A program links every module of its dependencies. One that depends on `libraries/tokio`
links the TLS operations of its socket module, also when it calls none of them. A program
without such an operation keeps the `/2` recipe and never reads `MAKOTO_UNIX_CRYPTO`.

**No provider is qualified yet.** The compiler's list,
[`unix-providers-qualified.txt`](../crates/makoto-cgen/src/recipe/unix-providers-qualified.txt),
is empty, so every release above is refused with `C0712`. The steps below end that state for
one target.

## Build a provider

Each host builds for itself. macOS needs Xcode at `/Applications/Xcode.app`. Linux needs the
release tools of the [`/2` recipe](../README.md#build-from-source) (Clang, LLD and the musl
headers and libraries), with `perl`, `make`, `ar` and `ranlib` in `/usr/bin`. The script
needs Python 3.12.

The source archive is the one [pinned for Windows](../crates/makoto-cgen/src/recipe/windows/providers.json).
The script checks its SHA-256 and never downloads. Put the archive on the host first.

```sh
export MAKOTO_OPENSSL_ARCHIVE=/absolute/path/openssl-3.5.10.tar.gz
python3 -B scripts/unix-crypto/build.py
```

It builds twice, in two directories, and installs `target/unix-crypto/<target>` only when
every file is equal. The configure options are in
[one list](../crates/makoto-cgen/src/recipe/unix-provider-options.txt) that the compiler and
the script share. `--check` builds once more and compares with the installed directory.

## Qualify it

1. macOS only: measure the libSystem functions a provider adds. The command prints them and
   fails until [`macos-provider-imports.txt`](../crates/makoto-cgen/src/recipe/macos-provider-imports.txt)
   holds exactly those names, one per line and sorted. Look at each name before entering it.
   A function that loads code, starts a process or switches contexts means that the
   configure options are wrong. The part `provider` of the same script refuses such names.

   ```sh
   export MAKOTO_UNIX_CRYPTO=$PWD/target/unix-crypto/arm64-apple-macos
   sh toolchain/recipe/check.sh target/toolchain/makoto-seed provider_measure
   ```

   It links every function of the runtime except BLS signing, then releases one program twice
   with the provider and compares the bytes. A program of its own does this and takes your
   provider for a qualified one. `kamotsu` reads only its own list. Where Homebrew's OpenSSL is
   installed, the command first checks itself with its headers and archives of empty functions.
   Without `MAKOTO_UNIX_CRYPTO` it says that no provider was measured.

2. A second person repeats the build from the same source archive with the same tools and
   compares the last line that `build.py` prints: the target and the digest of `provider.lock`.
3. Enter that line in `unix-providers-qualified.txt`.
4. Build the compiler again. Both files are part of its identity, so this comes before a
   freeze and before the proofs of a release.

## Check it

```sh
python3 -B scripts/unix-crypto/check-provider.py --kamotsu target/makoto/bin/kamotsu
python3 -B scripts/unix-crypto/check-tls.py --kamotsu target/makoto/bin/kamotsu --release
```

The first refuses an absent, changed and relocked provider and an obsolete approval, then
releases a program, reproduces it with `--locked` and verifies it. The second runs that program
as TLS client and server on 127.0.0.1 with certificates made for the run. Before step 3,
`check-provider.py --unqualified` checks that no release links the provider.

On Linux, the same command links the provider with the real tools before it is qualified. It
releases one static program twice and compares the bytes:

```sh
export MAKOTO_UNIX_CRYPTO=$PWD/target/unix-crypto/aarch64-unknown-linux-musl
sh toolchain/recipe/check.sh target/toolchain/makoto-seed provider_measure
```

## What the checks prove

- `provider.lock` binds the target, the source pin, the configure options and every file.
  Anyone can write a correct lock over any archive. It is no evidence of origin.
- The compiler's list binds one lock. A release links only those bytes. That they came from
  the pinned source rests on who made the entry and on anyone who repeats the build.
- `plan --release --resolve-tools` prints the lock digest (`provider_lock`), and the Ofuda
  lists it as `unix-static-crypto/1`. A verifier measures its own provider.
- OpenSSL itself is trusted, like the compiler and the runtime. The release stays at S0.

An installed OpenSSL cannot become a provider. Homebrew's is built for the macOS version it
was installed on and has a dynamic loader, configuration files and contexts compiled in, so
the recipe's linker settings and import list refuse it, and the compiler does not name it.

## Runtime behaviour

The roles, ALPN rules and status codes are those of the host operations in chapter 01 §8.11.
`os_tls_verified` trusts exactly `/etc/ssl/cert.pem`. macOS ships that file. Debian and Ubuntu
do not, and without it the operation trusts nothing. `os_tls_client` trusts exactly the roots
it is given, and `os_tls_server` never reads a store. No environment variable changes this.
