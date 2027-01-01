#!/bin/sh
# Checked Boolean diagrams and word operations. No prover is required.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
test "$#" -le 1 || exit 2
seed=${1:-$root/target/toolchain/makoto-seed}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-diagrams.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
sh "$root/toolchain/maintainer/reference-input.sh" "$here/diagram.mkt" "$tmp/src" \
    bytes decimal -- bdd bdd_tests word word_tests > "$tmp/input"
"$seed" < "$tmp/input" > "$tmp/test.c"
set --
if [ "${SANITIZE:-0}" = 1 ]; then set -- -fsanitize=address,undefined -fno-sanitize-recover=all; fi
"${CC:-cc}" -std=c11 -O2 -fwrapv -fno-strict-aliasing -DMAKOTO_TEST -Werror=return-type \
    -Werror=incompatible-pointer-types "$@" "$tmp/test.c" -o "$tmp/test"
"$tmp/test"
echo 'Decision diagram and checked word tests passed'
