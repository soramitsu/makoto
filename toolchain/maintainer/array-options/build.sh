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
baseline=9180b61b35824b90002e2599a86a02edf9a39f8dc5ba7708709a9218ef1c2a54
frame > "$out/input"
verify input "$baseline"
if ! grep -Fxq "input $baseline" "$host/seed.qualification"; then
    echo 'Array option changes require the pinned compiler sources.' >&2
    exit 1
fi
(cd "$out/src" && patch -s -f -F 0 -p1 < "$here/compiler.patch")
frame > "$out/compiler.input"
verify compiler.input 3a3d940966d2972db52f8881d343016557239469bad4a6cf6932936a14a9ea65
sed 's/::compile;/::compile_checked;/;s/return compile(/return compile_checked(/' \
    "$out/compiler.input" > "$out/checked.input"
verify checked.input 16db6f97561b7a8f06d17cb6b03650b29572876f5a18e58df79c4d648cddfc1d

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
