#!/bin/sh
# Keep stdout empty until both the module tests and byte comparison pass.
set -eu
if [ "$#" -ne 1 ] || [ ! -f "$1" ] || [ ! -x "$1" ]; then
    echo "usage: $0 SEED" >&2
    exit 2
fi
case $1 in /*) seed=$1 ;; *) seed=$PWD/$1 ;; esac
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-blake3.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

"$seed" < "$here/blake3_reference.mkt" > "$tmp/reference.c"
set -- -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type -Werror=incompatible-pointer-types
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- "$@" -fsanitize=address,undefined -fno-sanitize-recover=all
fi
"${CC:-cc}" "$@" -DMAKOTO_TEST "$tmp/reference.c" -o "$tmp/tests" >&2
"$tmp/tests" >&2
"${CC:-cc}" "$@" "$tmp/reference.c" -o "$tmp/reference" >&2
"$tmp/reference" > "$tmp/reference.txt"
cmp "$here/blake3_vectors.txt" "$tmp/reference.txt" >&2
cat "$tmp/reference.txt"
