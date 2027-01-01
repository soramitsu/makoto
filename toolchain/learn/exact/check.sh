#!/bin/sh
# Run the exact learner's tests with the self-hosted compiler.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
learn=$here/..
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
seed=${1:-$root/target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-exact.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp "$here"/*.mkt "$learn/big/domain.mkt" "$learn/big/index.mkt" \
    "$learn/big/quotient.mkt" "$learn/general/distinct.mkt" "$learn/extrema/heap.mkt" "$tmp/"
modules=$(sed -n 's/^mod \([a-z_]*\);$/\1/p' "$here/study.mkt")
# The module list is intentionally split.
sh "$root/toolchain/maintainer/reference-input.sh" "$tmp/study.mkt" "$tmp/src" \
    -- $modules > "$tmp/input"
"$seed" < "$tmp/input" > "$tmp/test.c"
set --
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- -fsanitize=address,undefined -fno-sanitize-recover=all
fi
"${CC:-cc}" -std=c11 -O2 -fwrapv -fno-strict-aliasing -DMAKOTO_TEST \
    -Werror=return-type -Werror=incompatible-pointer-types "$@" "$tmp/test.c" -o "$tmp/test"
"$tmp/test"
echo 'Exact learner tests passed'
