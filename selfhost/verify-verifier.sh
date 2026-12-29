#!/bin/sh
# Check the lifted verifier twice, starting from the installed Makoto
# tools. Keep all translations and diagnostics in a fresh directory.
set -eu
evidence=false
if [ "$#" = 3 ] && [ "$3" = --evidence ]; then
    evidence=true
elif [ "$#" != 2 ]; then
    echo "usage: $0 BIN NEW_DIRECTORY [--evidence]" >&2
    exit 2
fi
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
bin=$(CDPATH='' cd "$1" && pwd -P)
work=$2
mkdir "$work"
unset KAMOTSU
seed=$bin/makoto-seed
driver=$bin/makoto-package
derive=$bin/makoto-derive
lock=$here/source-pinned/verifier.sources
inventory=$here/source-pinned/verifier.stream
pkg=$work/verifier
sh "$here/tools.sh" "$seed" "$work" "$here" --prepare-verifier
sh "$here/maintainer/lift-loans.sh" "$seed" "$work/lift"
sh "$here/maintainer/verifier-source.sh" "$work/lift/lift-loans" "$work/tool-build/derive" "$pkg"

# Check the input prior to code generation, then compare against the
# ordinary locked build. Never run a partially emitted translation.
if [ "$evidence" = true ]; then
    "$derive" export-groups-v1 "$pkg" "$lock" "$inventory" "$work/claims"
    "$bin/makoto-reissue" issue-groups-v1 "$lock" "$inventory" "$work/claims" --trace-first > "$work/proofs"
    set -- verify-groups-v1 "$pkg" "$lock" "$inventory" "$work/proofs" --build
else
    set -- verify-locked-v1 "$pkg" "$lock" "$inventory" --build
fi
"$derive" "$@" > "$work/verified.c"
"$driver" build-locked "$pkg" "$lock" > "$work/plain.c"
cmp "$work/verified.c" "$work/plain.c"
echo 'The verified translation matches the ordinary locked build.'
compile_stage() {
    set -- -std=c11 -O1 -Werror=return-type -Werror=incompatible-pointer-types
    if [ "$(uname -s)" = Darwin ]; then
        set -- "$@" -Wl,-stack_size,0x8000000
    fi
    "${CC:-cc}" "$@" "$work/verified.c" -o "$work/stage"
}
compile_stage
"$work/stage" "$@" > "$work/second.c"
cmp "$work/verified.c" "$work/second.c"
sh "$here/complete-replay-test.sh" "$work/stage"
sh "$here/product-measure-test.sh" "$work/stage" "$driver"
mv "$work/stage" "$work/makoto-derive"
echo "The rebuilt verifier checked and reproduced itself in $work."
