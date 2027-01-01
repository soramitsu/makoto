#!/bin/sh
# Apply the Makoto change to a private copy of the qualified compiler.
set -eu
seed=${1:?expected seed}
out=${2:?expected new work directory}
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
frame > "$out/compiler.input"
if [ "$(sha256 "$out/compiler.input")" != 7b106b019c352d19c117aa6447f03977f2e541f08d8af4d57e8c47a662941293 ]; then
    echo 'Unexpected record import compiler source after patching.' >&2
    exit 1
fi
[ "$mode" != sources ] || exit 0

build() {
    "$seed" < "$out/$1.input" > "$out/$1.c"
    "${CC:-cc}" -std=c11 "$2" -Werror=return-type "$out/$1.c" -o "$out/$1"
}
build compiler -O2
if [ "$mode" = check ]; then
    sed 's/::compile;/::compile_checked;/;s/return compile(/return compile_checked(/' \
        "$out/compiler.input" > "$out/checked.input"
    build checked -O0
    sh "$here/test.sh" "$seed" "$out"
fi
