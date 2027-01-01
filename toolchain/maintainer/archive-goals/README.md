# Compare source statement identities

This maintainer tool reads a binary statement archive and writes one
`ID sha256:DIGEST` line per statement in source order. It uses the Makoto
standard library to encode JSON and calculate SHA-256. It consumes no
witnesses, selectors or digests from the verifier under test.

Build from the repository root with a frozen pair of Makoto executables.
Use the output of the [current bootstrap](../../README.md) for `BIN`.
An older driver missing `std::byte_map` cannot resolve the reader.
Set `archive` to the reference export before the comparison.

```sh
export BIN=$PWD/target/toolchain
pkg=toolchain/maintainer/archive-goals
sh "$pkg/test.sh"
"$BIN/makoto-package" lock "$pkg" > archive-goals.lock
"$BIN/makoto-package" build-locked "$pkg" archive-goals.lock > archive-goals.c
cc -std=c11 -O2 archive-goals.c -o archive-goals
./archive-goals "$archive" > actual.ids
cmp expected.ids actual.ids
```

Run `sh "$pkg/test.sh" --canonical` to compare the JSON writer used by
the reader against the reviewed Lean alphabet. Both Makoto compilers
must reproduce the table for all 1,112,064 Unicode scalar values,
refuse malformed UTF-8 and detect changes to escapes and validation.
This tests the writer linked by the package driver. The separate audit
of the historical writer still applies to historical releases.

The test also accepts any number of archive and reference-file pairs
after the script name. Keep the independently exported definitions,
statements and expected hashes when qualifying a new reader.

## Input and interpretation

The first NUL-terminated UTF-8 field contains the definitions. Each
following pair contains an identifier and the exact statement, both
NUL-terminated. The reader accepts up to 192 MiB. It rejects duplicate
identifiers, control bytes and leading or trailing spaces in identifiers,
malformed UTF-8, empty keys and statements, and incomplete records.
Spaces inside trait names are significant. The reader buffers the
report until the entire archive has been read. A definitions-only archive
produces an empty report.

This implementation uses the rules-1 prelude and domain separators for
the current statement archive. Requalify it against reference outputs
before using it with another schema. A matching report establishes the
ordered identifiers and goal hashes. Source regeneration and evidence
replay are separate release checks.
