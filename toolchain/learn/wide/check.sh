#!/bin/sh
# Compare the numeric and bit-tree candidates for wide records.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
learn=$here/..
root=$(CDPATH='' cd "$learn/../.." && pwd -P)
seed=${1:-$root/target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-wide.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp "$here/study.mkt" "$here/numeric.mkt" "$here/selection.mkt" "$here/selection_tests.mkt" \
    "$learn/real.mkt" "$learn/extrema/heap.mkt" "$learn/bit_tree/forest.mkt" \
    "$learn/bit_tree/render.mkt" "$tmp/"
for name in fit network model tree bounded boosted write general_search; do
    cp "$learn/general/$name.mkt" "$tmp/"
done
modules=$(sed -n 's/^mod \([a-z_]*\);$/\1/p' "$here/study.mkt")
# The module list is intentionally split.
sh "$root/toolchain/maintainer/reference-input.sh" "$tmp/study.mkt" "$tmp/src" \
    binary64 bytes decimal json hex little_endian byte_writer -- $modules > "$tmp/input"
"$seed" < "$tmp/input" > "$tmp/study.c"
set --
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- -fsanitize=address,undefined -fno-sanitize-recover=all
fi
"${CC:-cc}" -std=c11 -O0 -fwrapv -fno-strict-aliasing -DMAKOTO_TEST \
    -Werror=return-type -Werror=incompatible-pointer-types "$@" "$tmp/study.c" -o "$tmp/study"
"$tmp/study"
echo 'Wide record search tests passed'
