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
mkdir "$out/src"
cp "$host/src/"*.mkt "$out/src/"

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
baseline=336c185751fbc22148ed249f066a03c4efb17d30d2986a733584d7339afaccdc
frame > "$out/input"
verify input "$baseline"
if ! grep -Fxq "input $baseline" "$host/seed.qualification"; then
    echo 'Array option changes require the pinned compiler sources.' >&2
    exit 1
fi
(cd "$out/src" && patch -s -f -F 0 -p1 < "$here/compiler.patch")
frame > "$out/compiler.input"
verify compiler.input 0044cefa737f62b876a82cbf3972021d4ebbf52969a338e142c987e9937d7b47
sed 's/::compile;/::compile_checked;/;s/return compile(/return compile_checked(/' \
    "$out/compiler.input" > "$out/checked.input"
verify checked.input 9edb9850e0719b1c2cab59509e0995391dae422dd0303abb6b7eca2354b184a7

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
