#!/bin/sh
# Build the stored Core reader with the checkout's standard modules.
set -eu
[ "$#" = 2 ] || [ "$#" = 3 ] || exit 2
compiler=$1
out=$2
tests=${3:-}
if [ -n "$tests" ]; then test ! -e "$tests" && test ! -L "$tests" && test "$out" != "$tests" || exit 2; fi
test ! -e "$out" && test ! -L "$out" || exit 2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/core-reader.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
sh "$here/../maintainer/reference-input.sh" "$here/main.mkt" "$tmp/src" \
    bytes decimal json sha256 byte_writer little_endian hex json_value json_string utf8 \
    file_args fs json_object json_text byte_index file_buffer file_snapshot path \
    -- wire declarations execution specs program effects > "$tmp/in"
"$compiler" < "$tmp/in" > "$tmp/reader.c"
set --
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- -fsanitize=address,undefined -fno-sanitize-recover=all
fi
set -- -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type \
    -Werror=incompatible-pointer-types "$@"
"${CC:-cc}" "$@" "$tmp/reader.c" -o "$out"
if [ -n "$tests" ]; then
    "${CC:-cc}" "$@" -DMAKOTO_TEST "$tmp/reader.c" -o "$tests"
fi
