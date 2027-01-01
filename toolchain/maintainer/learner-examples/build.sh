#!/bin/sh
# Compile one isolated reader for Learn. Never combine the two patches.
# build.sh SEED NEW_DIRECTORY [compile|check] [examples|constants]
set -eu
seed=${1:?expected seed}
out=${2:?expected new directory}
mode=${3:-compile}
[ "$#" -le 4 ] || exit 2
case $mode in compile|check) ;; *) exit 2 ;; esac
case ${4:-examples} in
    examples)
        change=compiler.patch tests=test.sh
        original=ad777206356f22e14b1b9809fdb4c1b2a3c014126a7b2918f9e79c64dd798dc1
        checked=6a79f2a44fd3ebbb857033235e92c40b7551213b701f82f92445c79bf8d90b27 ;;
    constants)
        change=constants.patch tests=constants-test.sh
        original=72e8791829b4d1b1435b5330e9a5d535527af3c0d27910b4733fa7e96de6f30b
        checked=e209bceacc94a1c965574dc5dfbeb14779ff2598d78568cb4590e852f7c4cf24 ;;
    *) exit 2 ;;
esac
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
host=$here/../..
mkdir -m 700 "$out"
mkdir "$out/src"
cp "$host/src/"*.mkt "$out/src/"
frame() {
    sh "$host/input.sh" "$out/src" compiler statements expr storage scan modules symbols tokens number emit lex
}
verify() {
    if command -v sha256sum >/dev/null 2>&1; then digest=$(sha256sum < "$out/$1")
    else digest=$(shasum -a 256 < "$out/$1")
    fi
    if [ "${digest%% *}" != "$2" ]; then
        echo "Unexpected learner example compiler source in $1" >&2
        exit 1
    fi
}
baseline=9180b61b35824b90002e2599a86a02edf9a39f8dc5ba7708709a9218ef1c2a54
frame > "$out/input"
verify input "$baseline"
grep -Fxq "input $baseline" "$host/seed.qualification"
(cd "$out/src" && patch -s -f -F 0 -p1 < "$here/$change")
frame > "$out/compiler.input"
verify compiler.input "$original"
sed 's/::compile;/::compile_checked;/;s/return compile(/return compile_checked(/' \
    "$out/compiler.input" > "$out/checked.input"
verify checked.input "$checked"
"$seed" < "$out/checked.input" > "$out/checked.c"
"${CC:-cc}" -std=c11 -O1 -fwrapv -fno-strict-aliasing -Werror=return-type \
    -Werror=incompatible-pointer-types "$out/checked.c" -o "$out/checked"
if [ "$mode" = check ]; then sh "$here/$tests" "$out/checked"; fi
