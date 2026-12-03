# Codec and checksum conformance

This Makoto application imports the local `hex`, `base64` and `adler2` libraries
through its Kamotsu manifest. Its independent Rust test oracle pins the versions
used by Iroha in a separate Cargo workspace. Both encode the sequence of all
256 octets and determine which octets are accepted as hex digits or as the
first and final sextets in each base64 profile. They also compute one-shot,
continued and arbitrary-seed Adler-32 checksums.

Run the comparison from the Makoto repository root.

```sh
cargo build -p kamotsu
python3 libraries/conformance/codecs/compare.py
```

The comparison requires Python 3.10+ and the three locked Rust crates in the
local Cargo cache. Use `cargo fetch --locked --manifest-path libraries/conformance/codecs/Cargo.toml`
to populate an empty cache. On machines outside the current arm64 macOS native
target, select `--backend interpreter`.

The individual libraries also contain tests for empty inputs, exact or
undersized buffers, invalid digits, padding, nonzero trailing bits, published
checksum vectors, and resuming from a partial checksum. The consumer runs
these as one suite.

```sh
target/debug/kamotsu --package libraries/conformance/codecs test --native
```

These checks exercise the bounded source APIs and checked executables. The
hex API accepts exactly sized output, and on invalid input preserves successfully
decoded preceding pairs. Base64 accepts a larger destination, returns the number
of bytes written, and preserves the entire output on error. Source releases with
kernel-verified proofs and throughput qualification require separate evidence.
