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
        original=00b3dc66bd4dd8c410d23f23e7d3e62a8d9c0a82d640e45cdaa5df5d483c7162
        checked=c96ce7d589f30be6e195245060b7259b5fcfc6704f47484d5c6965c0eee0a620 ;;
    constants)
        change=constants.patch tests=constants-test.sh
        original=27c1ffbcc73d003427d09c187792b83fcc41a00f886160ab04673139bf0a539e
        checked=fbaaa8e8b7e5386907169399f27157a0c6567fa909b67b608471d2acb1d394d3 ;;
    *) exit 2 ;;
esac
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
host=$here/../..
mkdir -m 700 "$out"
cp -R "$host/src" "$out/src"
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
baseline=d91738fb0ba49b08de7515c5c9962455c01385f0b92de7d8a6e5d2ea266fc8e2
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
