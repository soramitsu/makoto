#!/bin/sh
# Build only in a fresh private directory. No installed paths are updated.
set -eu
seed=${1:?expected a Makoto seed}
out=${2:?expected a new directory}
mode=${3:-compile}
case $mode in sources|compile|check) ;; *) exit 2 ;; esac
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
host=$here/../..
mkdir -m 700 "$out"
cp -R "$host/src" "$out/src"
frame() {
    sh "$host/input.sh" "$out/src" compiler statements expr storage scan modules symbols tokens number emit lex
}
sha256() {
    if command -v sha256sum >/dev/null 2>&1; then
        digest=$(sha256sum < "$1")
    else
        digest=$(shasum -a 256 < "$1")
    fi
    printf '%s\n' "${digest%% *}"
}
frame > "$out/input"
if ! grep -Fxq "input $(sha256 "$out/input")" "$host/seed.qualification"; then
    echo 'Expected the qualified compiler sources.' >&2
    exit 1
fi
(cd "$out/src" && patch -s -f -F 0 -p1 < "$here/compiler.patch")
frame > "$out/variant"
if [ "$(sha256 "$out/variant")" != f1ec8ea7d598458964dab1f4be0ec4169d83a0a451f5f6ed2f078a125c8c4340 ]; then
    echo 'Unexpected development compiler input.' >&2
    exit 1
fi
[ "$mode" != sources ] || exit 0

build() {
    "$seed" < "$1" > "$out/$2.c"
    "${CC:-cc}" -std=c11 -Werror=return-type "$3" "$out/$2.c" -o "$out/$2"
}
build "$out/variant" compiler -O2
if [ "$mode" = check ]; then
    build "$out/input" baseline -O2
    sed 's/::compile;/::compile_checked;/;s/return compile(/return compile_checked(/' \
        "$out/variant" > "$out/checked.input"
    build "$out/checked.input" checked -O0
    sh "$here/test.sh" "$out"
fi
