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
        original=b147b23effbb96b85469e6e84fb50f02d7dea349208f9720e81bbe447e635142
        checked=f275a6ec2309e1d6cccee5791919f0f375062eff3e2f6ac8c4654de50d1e3e61 ;;
    constants)
        change=constants.patch tests=constants-test.sh
        original=c90e1ea9d31a45363e4e187b66ab51731b48f2056a7d34f6e74ab13cf5ab389e
        checked=0466f19bf5479e011a772869ebdfe954eb349a793f5ccf9431f93548eec7a7d4 ;;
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
baseline=b0d8e6e6fd5b884f063157527c9fb8924ddfa544524ee15a0da3e9ca53a174a8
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
