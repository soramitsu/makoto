# Hash and permutation comparisons

Run `python3 libraries/conformance/hashes/compare.py` from the Makoto checkout
with `target/debug/kamotsu` built. Supply `--kamotsu PATH` to select a compiler
or `--backend interpreter` or `--backend native` to run one path. Cargo needs
the locked Rust crates in its offline cache.

The Rust oracle and generated Makoto programs construct their own inputs.
The comparison checks every digest byte and every permutation lane. Kamotsu
loads the actual source libraries by relative path. Each temporary consumer
uses one algorithm family to keep interpreter execution within its step limit.

| Records | Inputs and observations |
| ---: | --- |
| 10 | SHA-224 and SHA-256 at 55, 56, 63, 64 and 65 bytes |
| 20 | SHA-384, SHA-512, SHA-512/224 and SHA-512/256 at 111, 112, 127, 128 and 129 bytes |
| 15 | SHA3-224, SHA3-256, SHA3-384, SHA3-512 and Keccak-256 one byte below, at and one byte above each absorption rate |
| 6 | SHAKE128 and SHAKE256 at those three rate boundaries. Makoto reads 135, 33 and 185 bytes successively and Rust reads all 353 bytes in one call |
| 12 | BLAKE2b with 1, 16, 32 and 64 output bytes for messages of 127, 128 and 129 bytes |
| 25 | Keccak-p[1600] with every round count from 0 through 24 on a nonuniform 25-lane state |

The 88 records exercise the reference interpreter and checked native builds.
Release certification requires separate proof evidence. RustCrypto publishes
SHAKE separately from SHA-3 in these versions. The [oracle manifest](Cargo.toml)
pins all five crates.
