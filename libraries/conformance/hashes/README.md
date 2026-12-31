# Hash and permutation comparisons

Run `python3 libraries/conformance/hashes/compare.py` from the repository root
after [bootstrapping Makoto](../../../toolchain/README.md#start-without-rust).
The launcher uses `target/toolchain/makoto-seed` or `--seed PATH`, a C11
compiler and the local `sha2`, `sha3`, `blake2` and `keccak` source packages.

The [four Makoto drivers](../../../toolchain/maintainer/hashes) construct their
inputs independently of the [expected records](reference.txt). The launcher
checks the reference digest and case counts, then compares every output byte
and permutation lane. The fixture preserves the complete output of the
original independent executable built with sha2 0.11.1, sha3 0.12.0,
shake 0.1.0, keccak 0.2.2 and blake2 0.11.0. Keep the reference independent
when extending coverage. Never regenerate it from the code under test.

| Records | Inputs and observations |
| ---: | --- |
| 10 | SHA-224 and SHA-256 at 55, 56, 63, 64 and 65 bytes |
| 20 | SHA-384, SHA-512, SHA-512/224 and SHA-512/256 at 111, 112, 127, 128 and 129 bytes |
| 15 | SHA3-224, SHA3-256, SHA3-384, SHA3-512 and Keccak-256 one byte below, at and one byte above each absorption rate |
| 6 | SHAKE128 and SHAKE256 at those three rate boundaries. Makoto reads 135, 33 and 185 bytes successively. The reference read all 353 bytes in one call. |
| 12 | BLAKE2b with 1, 16, 32 and 64 output bytes for messages of 127, 128 and 129 bytes |
| 25 | Keccak-p[1600] with every round count from 0 through 24 on a nonuniform 25-lane state |

For the separate locked export test with both compiler modes, run
`sh toolchain/maintainer/hashes.sh "$CATALOG"` against a prepared
[library catalog](../../../toolchain/maintainer/README.md). Supply
`--kamotsu PATH` to the Python launcher for an additional legacy comparison.
Use `--backend interpreter` or `--backend native` to select one legacy path.
Each temporary package handles one algorithm family to stay within the
interpreter's step limit. These are functional checks. Release certification
requires separate proof evidence.
