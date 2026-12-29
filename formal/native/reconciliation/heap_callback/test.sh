#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/heap_callback
else
    bin=$1
fi
fixtures=$here/../heap_monitor/fixtures
epoch=$here/fixtures/epoch.json
gzip -dc "$fixtures/first.wire.gz" >"$dir/heap.bin"
gzip -dc "$fixtures/first.epoch.gz" >"$dir/epoch.bin"
fail() {
    rc=0
    "$bin" source "$dir" "$epoch" "$dir/data" >"$dir/out" 2>"$dir/error" || rc=$?
    test "$rc" = 1
    test ! -s "$dir/out"
    test ! -e "$dir/data"
    test "$(cat "$dir/error")" = "$1"
}
fail 'invalid GMP callback'
cp "$here/fixtures/call.bin" "$dir/gmp.bin"
fail 'different GMP trace size'
dd if=/dev/zero bs=144 count=1 >>"$dir/gmp.bin" 2>/dev/null
fail 'different loaded GMP helper'
cp "$dir/gmp.bin" "$dir/invalid"
for offset in 0 8 16 24 32 40 48 56 64 72 80 88; do
    cp "$dir/invalid" "$dir/gmp.bin"
    dd if=/dev/zero of="$dir/gmp.bin" bs=1 seek="$offset" count=8 conv=notrunc 2>/dev/null
    case $offset in
        0|8|16|64|72) fail 'different GMP callback site' ;;
        *) fail 'different GMP register allocations' ;;
    esac
done
cp "$dir/epoch.bin" "$dir/saved"
: >"$dir/epoch.bin"
fail 'different epoch inputs'
mv "$dir/saved" "$dir/epoch.bin"
hash() {
    if command -v sha256sum >/dev/null; then
        digest=$(sha256sum <"$1")
    else
        digest=$(shasum -a 256 <"$1")
    fi
    test "${digest%% *}" = "$2"
}
# A matching local arm64 library supplies the instruction bytes. Read
# the helper as data only. The test never links or loads this file.
if [ -n "${MAKOTO_GMP_IMAGE:-}" ]; then
    cp "$here/fixtures/call.bin" "$dir/gmp.bin"
    dd if="$MAKOTO_GMP_IMAGE" bs=1 skip=$((0x129f4)) count=144 >>"$dir/gmp.bin" 2>/dev/null
    "$bin" source "$dir" "$epoch" "$dir/data" >"$dir/base"
    "$bin" mutations "$dir" "$epoch" "$dir/changed" >"$dir/result"
    cmp "$dir/data" "$dir/changed"
    hash "$dir/data" 86ea1248e5b64af2c5be2bba1b36a859afc22ff1267e716d05c146d81b7f8826
    hash "$dir/base" 10c9c596688d3df240ff56294831f8622ff836c3574833ba696abd998ec52c42
    hash "$dir/result" 65f1080f8f4955cf800e49e0461f55b701a95cbda376f6af09e03875801ecd5d
fi
echo 'Checked callback site, allocator words and epoch binding.'
