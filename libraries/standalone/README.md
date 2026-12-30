# Standalone Makoto library sources

This local build contains 109 library roots, four standard library
packages, the Makoto locale port and four nested packages. Each line of
`roots.tsv` has a package directory and a lock file separated by a tab.
The paths are relative to the extracted `makoto-libraries` directory.

Use a separately built Makoto toolchain. For example, from this directory
with `BIN` pointing to the installed tools and `WORK` to a scratch directory, run

```sh
"$BIN/makoto-package" locked libraries/serde_urlencoded locks/serde_urlencoded > /dev/null
"$BIN/makoto-package" build-locked libraries/serde_urlencoded locks/serde_urlencoded > "$WORK/serde_urlencoded.c"
```

The sources use the local locale implementation in place of the missing
Niue checkout. The X25519 client requests Makoto 0.2 so that it can
import its 0.2 dependency. Compare `original-x25519.toml` with
`libraries/x25519_dalek/Kamotsu.toml` to see the one-line change.
The development patches are already applied. The files
`revisions.txt` and `patches.txt` record their provenance. The original
exports retain the independent conformance programs and maintenance
generators. The package driver checks the original hash of the
`iroha_pasta` generator's Wasm file without executing it. The kit
includes existing proof files as source material.
A source lock authenticates compiler input. A successful lock check
alone does not establish proof replay, release approval or correctness
of the generated code.

The standalone compiler targets a C11 host. Some libraries require
OpenSSL or BLST when linked. Keep the accompanying licenses and notices
with the corresponding sources.
