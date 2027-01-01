#!/bin/sh
# Develop the compiler in a private copy without replacing the qualified
# source, installed tools, bootstrap snapshot or verification inputs.
set -eu
seed=${1:?expected seed}
out=${2:?expected new work directory}
mode=${3:-compile}
case $mode in sources|compile|check) ;; *) exit 2 ;; esac
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
host=$here/../..
mkdir -m 700 "$out"
mkdir "$out/src"
cp "$host/src/"*.mkt "$out/src/"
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
    echo 'Signed byte vector changes require the pinned compiler sources.' >&2
    exit 1
fi
(cd "$out/src" && patch -s -f -F 0 -p1 < "$here/compiler.patch")
# A new qualified revision may still accept a patch at a shifted line.
# Review and check the resulting compiler before using it even for layout.
frame > "$out/compiler.input"
if [ "$(sha256 "$out/compiler.input")" != 8e4037226e2daa5e314e7dfce338fb7d489a06cbe8bb24b5be96aa8c7888b44c ]; then
    echo 'Unexpected development compiler source after patching.' >&2
    exit 1
fi
[ "$mode" != sources ] || exit 0

build() {
    "$seed" < "$out/$1.input" > "$out/$1.c"
    "${CC:-cc}" -std=c11 "$2" -fwrapv -fno-strict-aliasing -Werror=return-type \
        -Werror=incompatible-pointer-types "$out/$1.c" -o "$out/$1"
}
build compiler -O2
if [ "$mode" = check ]; then
    sed 's/::compile;/::compile_checked;/;s/return compile(/return compile_checked(/' \
        "$out/compiler.input" > "$out/checked.input"
    build checked -O0
    sh "$here/test.sh" "$out/compiler" "$out/checked"
fi
