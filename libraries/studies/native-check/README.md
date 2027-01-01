# Native checker experiments for Makoto 0.1

Commit `8a5d4c6` pinned 14 experiments on local branches in separate
library repositories. The [study manifest](sources.toml) records those
commit IDs in comments. Each patch reconstructs that tree from a
[public library commit](../../export-sources.toml). The patches for Base64,
hex, HMAC and POLYVAL leave out the comparison programs that needed Cargo,
together with their instructions. Their digests cover the reduced trees.
The library modules and conformance records are unchanged.

With Python 3.11 or newer, run these commands from the Makoto root.
The HKDF example exports HMAC and SHA-2 alongside it.

```sh
python3 -B libraries/checkout.py
work=$(mktemp -d)
python3 -B libraries/studies/native-check/export.py hkdf "$work/trial"
target/makoto/bin/kamotsu --package "$work/trial/hkdf" check
```

Use `export.py --help` to list the available packages. The exporter checks
the upstream source, patch and resulting source digests before publishing
the directory. It applies only these trial patches, including for dependencies.
Use the [catalog commands](../../README.md) for current release candidates.

## Recorded results

The conformance programs of four trials print records of their results. This
script builds them with a [bootstrapped toolchain](../../../toolchain/README.md#start-without-rust),
turns every contract into a runtime check and compares the records. Three
programs define `print_bytes`, a name that the toolchain now has built in. The
script renames that function in a private copy.

```sh
sh libraries/studies/native-check/compare.sh
```

It needs no Rust. The expected SHA-256 digests have these sources.

| Trial | Records | Source of the expected results |
| --- | ---: | --- |
| Base64 | 9,674 | Python's `base64` module, with canonical padding and zero unused bits required |
| Hex | 264 | The answers recorded from Rust `hex` 0.4.3 |
| HMAC | 174 | Python's `hmac` and `hashlib`, checked on RFC 4231 case 1 |
| POLYVAL | 385 | The recorded output of RustCrypto `polyval` 0.7.3 for the first 384. The last follows from the integer polynomial calculation in [`field_reference.mkt`](../host-callers/diagnostics/field_reference.mkt), which also reproduces those 384. |

The earlier comparisons with Rust `base64` 0.22.1 and RustCrypto `hmac` 0.12.1
ran every record. Their output was not kept, so this script does not repeat them.
