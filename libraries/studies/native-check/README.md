# Native checker experiments for Makoto 0.1

Commit `8a5d4c6` pinned 14 experiments on local branches in separate
library repositories. The [study manifest](sources.toml) records those
commit IDs in comments and keeps their original source digests. Each patch
reconstructs that exact tree from a [public library commit](../../export-sources.toml).

With Python 3.11 or newer, run these commands from the Makoto root.
The HKDF example exports HMAC and SHA-2 alongside it.

```sh
python3 -B libraries/checkout.py
work=$(mktemp -d)
python3 -B libraries/studies/native-check/export.py hkdf "$work/trial"
target/release/kamotsu --package "$work/trial/hkdf" check
```

Use `export.py --help` to list the available packages. The exporter checks
the upstream source, patch and resulting source digests before publishing
the directory. It applies only these trial patches, including for dependencies.
Use the [catalog commands](../../README.md) for current release candidates.
