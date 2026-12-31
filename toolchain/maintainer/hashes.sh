#!/bin/sh
# Reproduce all 88 published hash and permutation cases, directly in
# Makoto. No Cargo registry, interpreter or oracle executable is needed.
set -eu
export LC_ALL=C
if [ "$#" != 1 ]; then
    echo "usage: $0 EXPORTED_LIBRARIES" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
catalog=$(CDPATH='' cd "$1" && pwd -P)
helpers=$here/../../libraries/conformance/hashes
bin=${BIN:-"$here/../../target/toolchain"}
pkg=$bin/makoto-package
work=$(mktemp -d "${TMPDIR:-/tmp}/makoto-hashes.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

copy_export() {
    [ ! -L "$catalog/$1" ]
    cp -R "$catalog/$1" "$work/$1"
    "$pkg" verify-tree "$work/$1" "$2" > /dev/null
}
copy_export sha2 b4153ac4bc63ea96350cb928f7e7995b7d7ea1d9438fb9adbf838050c026564a
copy_export keccak d7a80d96153319c560faee6b0a625ebbd3d6c90f71cf7cd09d47d8fcd7a1af22
copy_export sha3 833feea6d2cd99c550d1c5cba977ba9546a632b7f94e33793649a240593a02f2
copy_export blake2 445046c02db18a3a6204981fdde05119fd985d7baf1d923a14aa0383a9c5016e
mkdir "$work/seed" "$work/checked"

run_family() {
    name=$1
    dest=$work/cases_$name
    mkdir -p "$dest/src"
    cat > "$dest/Kamotsu.toml" <<MKT
[package]
name = "vectors_$name"
version = "0.1.0"
edition = "2027"
[toolchain]
makoto = "0.1.0"
[capabilities]
io = true
[dependencies]
$name = { path = "../$name" }
MKT
    cp "$here/hashes/$name.mkt" "$dest/src/main.mkt"
    helper=bytes
    if [ "$name" = keccak ]; then helper=permutation; fi
    cp "$helpers/$helper.mkt" "$dest/src/output.mkt"
    if [ "$name" = sha3 ]; then cp "$helpers/sponge.mkt" "$dest/src/"; fi
    "$pkg" freeze "$dest" "$work/$name.lock"
    [ "$(cat "$work/$name.lock")" = "makoto-seed/1 sha256:$2" ]
    "$pkg" locked "$dest" "$work/$name.lock" > "$work/$name.input"
    for mode in seed checked; do
        exe=$work/$mode-$name
        "$bin/makoto-$mode" < "$work/$name.input" > "$exe.c"
        "${CC:-cc}" -std=c11 -O2 -Werror=return-type -DMAKOTO_TEST "$exe.c" -o "$exe-tests"
        "$exe-tests" </dev/null
        "${CC:-cc}" -std=c11 -O2 -Werror=return-type "$exe.c" -o "$exe"
        "$exe" </dev/null > "$work/$mode/$name"
        [ "$(wc -l < "$work/$mode/$name")" -eq "$3" ]
    done
    cmp "$work/seed/$name" "$work/checked/$name"
}
run_family sha2 b29e642194e38e25c7af62a1b86d72b062b02ae2a8b428b8bc363af89c1e06d3 30
run_family sha3 1a7a39655d84a89b34ded235319367aaa6d8115dd27fcc8f860abdaf4b223c2d 21
run_family blake2 5c68d4eb5431d338a3de5d4d7820b44cf46f80fb0a766900c707ef812ce6ac06 12
run_family keccak b935624f64e9f1f3da739fa335a11c6a432a62f5f696392f849c4e60ae065a19 25
for mode in seed checked; do
    "$pkg" verify-tree "$work/$mode" 944d68bbcf0b553905ba4b343285f7452ff2614bf344438f20352d01008ac8ce > /dev/null
    echo "$mode matched 30 SHA-2, 21 SHA-3/Keccak/SHAKE, 12 BLAKE2b and 25 Keccak-p[1600] records"
done
