#!/bin/sh
# Build the saved-function input reader with the checkout's standard modules.
set -eu
[ "$#" = 2 ] || exit 2
compiler=$1
out=$2
test ! -e "$out" && test ! -L "$out" || exit 2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/evaluate-rows.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
sh "$here/../../maintainer/reference-input.sh" "$here/rows.mkt" "$tmp/src" \
    bytes decimal json json_text byte_index little_endian sha256 file_buffer file_snapshot -- > "$tmp/input"
"$compiler" < "$tmp/input" > "$tmp/rows.c"
set --
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- -fsanitize=address,undefined -fno-sanitize-recover=all
fi
"${CC:-cc}" -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type \
    -Werror=incompatible-pointer-types "$@" "$tmp/rows.c" -o "$out"
