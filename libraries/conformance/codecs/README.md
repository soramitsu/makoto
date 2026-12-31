# Codec and checksum conformance

The [consumer](src/main.mkt) imports the local `hex`, `base64` and `adler2`
libraries. The [independent Makoto reference](../../../toolchain/maintainer/codecs.mkt)
uses none of those libraries. Both encode all 256 octets, determine which
octets are legal hex digits and initial or final Base64 sextets, and compute
one-shot, continued and arbitrary-seed Adler-32 checksums.

Run from the repository root with the three library sources present,
Python 3.9 or later, a C11 compiler and a [self-hosted Makoto
compiler](../../../toolchain/README.md#start-without-rust).

```sh
python3 libraries/conformance/codecs/compare.py
```

The launcher uses `target/toolchain/makoto-seed` or `--seed PATH`. It checks
the full six-record reference against the SHA-256 of the original output,
then runs the linked tests and compares each record from the local consumer.
The historical reference used hex 0.4.3, base64 0.23.1 and adler2 2.0.1.
Its 6,026 bytes matched the Makoto reference exactly. No crate cache is needed.

The individual libraries also contain tests for empty inputs, exact or
undersized buffers, invalid digits, padding, nonzero trailing bits, published
checksum vectors, and resuming from a partial checksum.

The local comparison frames the three modules directly. For package
resolution, lock verification and both compiler modes, use the separate
[pinned export suite](../../../toolchain/maintainer/codecs.sh) with a prepared
[library catalog](../../../toolchain/maintainer/README.md).

```sh
sh toolchain/maintainer/codecs.sh "$CATALOG"
```

For a legacy comparison, `--kamotsu PATH` also checks an installed interpreter
and native builder. Select just one using `--backend interpreter` or
`--backend native`. The
hex API accepts exactly sized output, and on invalid input preserves successfully
decoded preceding pairs. Base64 accepts a larger destination, returns the number
of bytes written, and preserves the entire output on error. Source releases with
kernel-verified proofs and throughput qualification require separate evidence.
