# PBKDF2 compatibility fixture

The checkout's `libraries/pbkdf2` expects a module named `hmac_sha512`.
The exported HMAC revision provides only `hmac`. The older HMAC patch
also assumes a SHA-512 API absent from the exported SHA-2 revision.
This exercise keeps the original dependency graph and its refusal visible.
It creates a second, explicitly different graph under the chosen output path.

From the repository root with built self-hosted tools, set `CATALOG` to
the directory of pinned library exports and choose a fresh output path.

```sh
sh toolchain/maintainer/pbkdf2.sh "$CATALOG" target/toolchain/pbkdf2-sample
```

Set `BIN` to the directory containing `makoto-package`, `makoto-seed` and
`makoto-checked` to test another build. The fixture also needs a C11
compiler, selected by `CC`. It runs offline.

* `original/` contains the unmodified HMAC and SHA-2 exports and copies
  of the PBKDF2 library and its lengths driver. The script checks source
  pins and requires the original locked compiler input to fail at
  `hmac_sha512::new`.
* `compatibility/` adds an independently implemented HMAC-SHA512 module
  in Makoto and exposes the existing SHA-512 finalizer for a full
  SHA-512 context. The two `sha512` files here are append-only fragments.
  Both PBKDF2 sources stay unchanged. The old lock must reject this graph.
  The library and lengths driver each have a separate pinned lock.
* Each compiler runs all ten tests, including RFC 4231 cases 2 and 6
  and an incremental update. Both run the original lengths driver. Each
  `results/lines` file must match the pinned single-file tree digest
  and the other compiler's output byte for byte.

The 303-line pin covers 301 combinations of password, salt, output length
and iterations plus two BIP-39 inputs at 2,048 iterations. It was computed
from the independent `expected()` in
`libraries/pbkdf2/conformance/lengths.py` at revision `924fb0a69`, with a
newline after each record, including empty records. The script requires no Python or Rust.

These checks establish executable test results on the alternative
dependency graph. The original catalog stays unchanged. Native source
proofs remain open for assertions in the HMAC known-answer tests, so this
exercise makes no release or source-verification claim.
