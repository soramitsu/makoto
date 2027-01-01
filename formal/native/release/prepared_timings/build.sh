#!/bin/sh
# Build the same reader for standalone controls and archived receipts.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
root=$(CDPATH='' cd "$here/../../../.." && pwd)
tmp=${1:?expected a fresh working directory}
shift
if [ "$#" -eq 0 ]; then
    if [ -n "${KAMOTSU:-}" ]; then
        set -- --kamotsu "$KAMOTSU"
    else
        set -- --seed "$root/target/toolchain/makoto-seed"
    fi
fi
if [ "$#" -eq 2 ] && [ "$1" = --seed ]; then
    sh "$root/toolchain/maintainer/reference-input.sh" "$here/src/main.mkt" "$tmp/src" \
        binary64 bytes csv decimal float_parse fs json json_text sha256 -- > "$tmp/input"
    "$2" < "$tmp/input" > "$tmp/check.c"
    "${CC:-cc}" -std=c11 -O2 -fwrapv -fno-strict-aliasing "$tmp/check.c" -o "$tmp/check"
elif [ "$#" -eq 2 ] && [ "$1" = --kamotsu ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "$2" --package "$tmp" build
    cp "$tmp/target/debug/prepared_timings" "$tmp/check"
else
    echo "expected [--seed PATH | --kamotsu PATH]" >&2
    exit 2
fi
