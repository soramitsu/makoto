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
        original=e25069af781ee18769a314a1b1677427b19237ee1c59b0619d991bf1a22ec0af
        checked=365cd5349ad3465489d7852413000d01c2e43a024053ded5bdb14100c19d35bc ;;
    constants)
        change=constants.patch tests=constants-test.sh
        original=d6102e37c43e24ad3b0decbb65ced252b73267acda0552a85bae24f7b98c7d1a
        checked=7361df8034c409355049aa0b80f77c782c42852570646cd67657051c0e0b3ab9 ;;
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
baseline=5aa1ef36f264bb0dbcb02a1ec21c25a9e7b94beab0139c183460403daf822684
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
