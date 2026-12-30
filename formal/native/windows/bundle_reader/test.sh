#!/bin/sh
# A fixed independent ZIP with nonalphabetic directory order, stored
# bytes, multiblock DEFLATE, a UTF-8 name and a deflated empty file.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
repo=$(CDPATH='' cd -- "$here/../../../.." && pwd -P)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
case $# in
    0)
        pkg=$tmp/formal/native/windows/bundle_reader
        lib=$tmp/libraries/flate2
        mkdir -p "$pkg" "$lib"
        cp -R "$repo/libraries/flate2/src" "$repo/libraries/flate2/Kamotsu.toml" "$lib/"
        cp -R "$here/src" "$here/Kamotsu.toml" "$pkg/"
        "${KAMOTSU:-kamotsu}" --package "$pkg" build >&2
        bin=$pkg/target/debug/bundle_reader ;;
    1) case $1 in /*) bin=$1 ;; *) bin=$PWD/$1 ;; esac ;;
    *) echo "usage: $0 [CHECKER]" >&2; exit 2 ;;
esac
cd "$tmp"
refuse() {
    rc=0
    "$bin" "$@" >partial 2>error || rc=$?
    test "$rc" = 1
    test ! -s partial
    grep -Fq 'invalid or duplicated Windows ZIP members' error
}
change() {
    printf '%s' "$2" | dd of=edited.zip bs=1 seek="$1" conv=notrunc 2>/dev/null
}
xxd -r -p "$here/fixture.hex" >original.zip
unzip -tqq original.zip
"$bin" original.zip >result
jq -e --slurpfile reference "$here/fixture.json" '.==$reference[0]' result >/dev/null
unzip -p original.zip alfa >raw
test "$(wc -c <raw)" -eq 131088
test "$(shasum -a 256 raw | cut -c1-64)" = "$(jq -r '.[1][2]' result)"
refuse
refuse original.zip extra
refuse missing
head -c 669 original.zip >edited.zip
refuse edited.zip
cp original.zip edited.zip
printf x >>edited.zip
refuse edited.zip
# Damage the two headers, the two payload types and the final directory.
for at in 0 6 8 14 18 22 30 34 74 92 401 441 443 489 542 648; do
    cp original.zip edited.zip
    change "$at" X
    refuse edited.zip
done
# Keep the local and central names in agreement so the reader must
# actually detect a repeated key or a non-relative member.
for name in zeta ../x /abc a//b 'a\bc' C:/x; do
    cp original.zip edited.zip
    change 70 "$name"
    change 539 "$name"
    refuse edited.zip
done
echo 'Checked ZIP directory order, both methods, UTF-8 and malformed releases.'
