#!/bin/sh
# Recreate the service and provider fixture layout, excluding build outputs.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
root=$(CDPATH='' cd -- "$here/../../.." && pwd)
gate=$root/crates/kamotsu/tests/fixtures/services_gate
dest=$1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$dest"
tar -cf "$tmp/services" --exclude target --exclude .git -C "$gate" gate -C "$root/examples/0.2" echo net
tar -xf "$tmp/services" -C "$dest"
tar -cf "$tmp/providers" --exclude target --exclude Kamotsu.lock -C "$root/scripts/windows-crypto" crypto tls
tar -xf "$tmp/providers" -C "$dest"
mkdir -p "$dest/files/src"
"$S1_COMPARISON" manifest "$gate/gate/Kamotsu.toml" >"$dest/files/Kamotsu.toml"
cp "$here/files.policy.in" "$dest/files/Kotowari.toml"
cp "$here/files.spec.mkt.in" "$dest/files/src/main.spec.mkt"
"$S1_COMPARISON" files "$gate/files.mkt" "$here/files.main.in" >"$dest/files/src/main.mkt"
