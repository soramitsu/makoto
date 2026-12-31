# Hash and permutation comparisons

Run from the repository root after [bootstrapping
Makoto](../../../toolchain/README.md#start-without-rust). A run needs a C11
compiler and the `sha2`, `sha3`, `blake2` and `keccak` source packages.

```sh
sh libraries/conformance/hashes/compare.sh
```

The [script](compare.sh) reads the packages from `libraries/`, or from a
directory given as its argument. `BIN` selects the Makoto tools. The default
is `target/toolchain`. Set `SANITIZE=1` to add AddressSanitizer and
UndefinedBehaviorSanitizer.

The [four Makoto drivers](../../../toolchain/maintainer/hashes) construct their
inputs independently of the [expected records](reference.txt). The script
checks the reference digest and case counts. It then compares every output byte
and permutation lane from the plain build and from the build with contracts
checked. The fixture preserves the complete output of the original independent
executable built with sha2 0.11.1, sha3 0.12.0, shake 0.1.0, keccak 0.2.2 and
blake2 0.11.0. Keep the reference independent when extending coverage. Never
regenerate it from the code under test.

| Records | Inputs and observations |
| ---: | --- |
| 10 | SHA-224 and SHA-256 at 55, 56, 63, 64 and 65 bytes |
| 20 | SHA-384, SHA-512, SHA-512/224 and SHA-512/256 at 111, 112, 127, 128 and 129 bytes |
| 15 | SHA3-224, SHA3-256, SHA3-384, SHA3-512 and Keccak-256 one byte below, at and one byte above each absorption rate |
| 6 | SHAKE128 and SHAKE256 at those three rate boundaries. Makoto reads 135, 33 and 185 bytes successively. The reference read all 353 bytes in one call. |
| 12 | BLAKE2b with 1, 16, 32 and 64 output bytes for messages of 127, 128 and 129 bytes |
| 25 | Keccak-p[1600] with every round count from 0 through 24 on a nonuniform 25-lane state |

For the separate locked export test, run
`sh toolchain/maintainer/hashes.sh "$CATALOG"` against a prepared
[library catalog](../../../toolchain/maintainer/README.md). These are functional
checks. Release certification requires separate proof evidence.
