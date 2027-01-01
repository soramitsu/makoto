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
        original=f715605dd676d2b489c3fac5baefd99fd615d56e6860758e6a13e82a25dc7d39
        checked=4b7c2ce66f2842b5bfe6e17a72e76d140320bd41a3326277bb628efd03a3e5ff ;;
    constants)
        change=constants.patch tests=constants-test.sh
        original=d0b8c8e161b0414747fc1b8b413cc55f6f9f33268e696f2405c05b5c58303410
        checked=1aa8f0f1da9bf1e151b77313ec40da3068f03a4d2d8d091c2ed258012c50eb3d ;;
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
baseline=336c185751fbc22148ed249f066a03c4efb17d30d2986a733584d7339afaccdc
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
