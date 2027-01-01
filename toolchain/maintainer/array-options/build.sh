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
baseline=297a8a21704a8e1591d2d9aa111ac4c23e1fd89e791e334254cb50c2cac3c2d2
frame > "$out/input"
verify input "$baseline"
if ! grep -Fxq "input $baseline" "$host/seed.qualification"; then
    echo 'Array option changes require the pinned compiler sources.' >&2
    exit 1
fi
(cd "$out/src" && patch -s -f -F 0 -p1 < "$here/compiler.patch")
frame > "$out/compiler.input"
verify compiler.input a989057c6f0b6730ec0b57aca4c213e75b89304879c4d2e80c41b0d636887623
sed 's/::compile;/::compile_checked;/;s/return compile(/return compile_checked(/' \
    "$out/compiler.input" > "$out/checked.input"
verify checked.input d50d8f515363eed28b2f0e6bee042cf9f34048d28d0c9465afa90f8ba10a9979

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
