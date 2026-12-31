# Independent source checks

Run from the root of the checkout or offline kit.

~~~sh
sh toolchain/source-library-test.sh target/toolchain/makoto-derive
~~~

These 0.1 packages retain their original manifests, implementations
and specifications. The SHA-2 and SIMD UTF-8 entries use the existing
copies in ../norito-pinned. A standalone package and a linked package
can share obligations. Counts are per invocation.

| Library | Source revision | Origin under libraries | Statements |
| --- | --- | --- | ---: |
| [aead](https://github.com/soramitsu/makoto-aead/tree/7457ead623ea496b84b69acb745371968850a9f5) | 7457ead623ea496b84b69acb745371968850a9f5 | sources.toml | 54 |
| [crc32fast](https://github.com/soramitsu/makoto-crc32fast/tree/cc1b6f6d453a686f4d93ee8f123af20f86b653b2) | cc1b6f6d453a686f4d93ee8f123af20f86b653b2 | sources.toml | 103 |
| [unicode_ident](https://github.com/soramitsu/makoto-unicode-ident/tree/16958b9a71aede9985e374762008242a7e54804b) | 16958b9a71aede9985e374762008242a7e54804b | sources.toml | 50 |
| [simdutf8](https://github.com/soramitsu/makoto-simdutf8/tree/09845600b07faa44e04d6ef9d793fef046bf02f1) | 09845600b07faa44e04d6ef9d793fef046bf02f1 | sources.toml | 305 |
| [ctr](https://github.com/soramitsu/makoto-ctr/tree/e9f08f91e8daf2f7a8013453940a14cda73d9758) | e9f08f91e8daf2f7a8013453940a14cda73d9758 | export-sources.toml | 26 |
| [sha2](https://github.com/soramitsu/makoto-sha2/tree/234a3df94e6e5c6847dd31d8932a5b32ef29827a) | 234a3df94e6e5c6847dd31d8932a5b32ef29827a | export-sources.toml | 655 |

The package tool verifies and makes Ed25519 signatures with
[ed25519](ed25519), [ed25519_dalek](ed25519_dalek),
[curve25519_dalek](curve25519_dalek) and the SHA-2 copy in
../norito-pinned, so that a checkout builds without the library
repositories. The two dalek packages are the revisions
[26f27cb](https://github.com/soramitsu/makoto-ed25519-dalek/tree/26f27cbdab0b2ca5b78eae3665583af07295a1e0) and
[d25ceed](https://github.com/soramitsu/makoto-curve25519-dalek/tree/d25ceed13a938848ddbde5884249312abff654f8)
of export-sources.toml. The checks on this page do not count their
statements.

Each pin binds the package driver source log, the ordered statement
archive, the number of claims and the coverage profile. The 1,193
entries were matched by ID and goal digest, in order, against
production proof-coverage results from compiler build
e53cf154db22e38254af40c986c029eedf80682b4d760ba641a38fe8c42b8b6b.
The kit checks the propositions directly from the corresponding
sources under archive-coverage-v151. It does not consult the production
reports or include native receipts in these checks.
