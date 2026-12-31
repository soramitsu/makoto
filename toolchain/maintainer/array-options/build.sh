#!/bin/sh
# Apply the experiment only to a new, private compiler source tree.
set -eu
seed=${1:?expected seed}
out=${2:?expected new directory}
mode=${3-compile}
[ "$#" -le 3 ] || exit 2
case $mode in compile|check) ;; *) exit 2 ;; esac
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
host=$here/../..
mkdir -m 700 "$out"
cp -R "$host/src" "$out/src"

frame() {
    sh "$host/input.sh" "$out/src" compiler statements expr storage scan modules symbols tokens number emit lex
}
verify() {
    if command -v sha256sum >/dev/null 2>&1; then
        digest=$(sha256sum < "$out/$1")
    else
        digest=$(shasum -a 256 < "$out/$1")
    fi
    if [ "${digest%% *}" != "$2" ]; then
        echo "Unexpected array option compiler source in $1" >&2
        exit 1
    fi
}
baseline=d91738fb0ba49b08de7515c5c9962455c01385f0b92de7d8a6e5d2ea266fc8e2
frame > "$out/input"
verify input "$baseline"
if ! grep -Fxq "input $baseline" "$host/seed.qualification"; then
    echo 'Array option changes require the pinned compiler sources.' >&2
    exit 1
fi
(cd "$out/src" && patch -s -f -F 0 -p1 < "$here/compiler.patch")
frame > "$out/compiler.input"
verify compiler.input 3d1a8f9a8316da1948dea801680effe729122b918197fc455fb75fc709658d32
sed 's/::compile;/::compile_checked;/;s/return compile(/return compile_checked(/' \
    "$out/compiler.input" > "$out/checked.input"
verify checked.input 62d46755f3af9ed42fbef992ef234534e661a314a82d7a03c666a98065e9ce0c

build() {
    "$seed" < "$out/$1.input" > "$out/$1.c"
    "${CC:-cc}" -std=c11 -O1 -fwrapv -fno-strict-aliasing -Werror=return-type \
        -Werror=incompatible-pointer-types "$out/$1.c" -o "$out/$1"
    if [ ! -s "$out/$1" ] || [ ! -x "$out/$1" ]; then
        echo "Expected an executable at $out/$1" >&2
        exit 1
    fi
}
build compiler
build checked
if [ "$mode" = check ]; then
    sh "$here/test.sh" "$out/compiler" "$out/checked"
fi
