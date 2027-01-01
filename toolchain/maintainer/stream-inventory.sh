#!/bin/sh
# Build a reader for unselected identity exports. Keep the source package
# next to the executable for independent coverage and release checks.
set -eu
if [ "$#" != 2 ]; then
    echo "usage: $0 MAKOTO_SEED NEW_OUTPUT_DIRECTORY" >&2
    exit 2
fi
seed=$(command -v "$1")
out=$2
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd)
mkdir -p "$(dirname "$out")"
mkdir "$out"
pkg=$out/package
mkdir "$pkg" "$pkg/src"
cp "$here/maintainer/stream-inventory.mkt" "$pkg/src/main.mkt"
for name in files digest; do
    cp "$here/tools/$name.mkt" "$here/tools/$name.spec.mkt" "$pkg/src/"
done
cat > "$pkg/Kamotsu.toml" <<'END'
[package]
name = "stream_inventory"
version = "0.1.0"
edition = "2027"

[toolchain]
makoto = "0.2.0"
proof_profile = "makoto-linear/4"

[capabilities]
io = true
env = true
fs = true
alloc = true
END
cat > "$pkg/Kotowari.toml" <<'END'
[capabilities]
allow = ["io", "env", "fs", "alloc"]

[policy]
allow_partial = false
END
sh "$here/input.sh" "$pkg/src" files digest > "$out/input"
"$seed" < "$out/input" > "$out/inventory.c"
set -- -std=c11 -O2 -Werror=return-type -Werror=incompatible-pointer-types
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
fi
"${CC:-cc}" "$@" "$out/inventory.c" -o "$out/stream-inventory"
sh "$here/maintainer/stream-inventory-test.sh" "$out/stream-inventory"
