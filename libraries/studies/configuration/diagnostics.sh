#!/usr/bin/env bash
# Keep the two libraries and their transitive Rust artifacts together.
set -euo pipefail
cd "$(dirname "$0")/../../.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
"${PYTHON:-python3}" -B libraries/checkout.py --export-services iroha_config_base "$work/sources"
cargo build --locked --offline --lib -p kamotsu -p makoto-interp --target-dir "$work/target"
lib="$work/target/debug"
rustc --edition=2021 -Dwarnings -L "dependency=$lib/deps" \
    --extern "kamotsu=$lib/libkamotsu.rlib" --extern "makoto_interp=$lib/libmakoto_interp.rlib" \
    libraries/studies/configuration/diagnostics.rs -o "$work/diagnostics"
HOME="$work" ELAN_HOME="$work/absent" PATH=/usr/bin:/bin:/usr/sbin:/sbin \
    RUST_MIN_STACK=16777216 "$work/diagnostics" "$work/sources"
