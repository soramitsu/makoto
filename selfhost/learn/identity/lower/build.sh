#!/bin/sh
# Stage the same token and symbol readers as the wide record linker.
set -eu
test "$#" -eq 2 || exit 2
seed=$1
out=$2
test ! -e "$out" && test ! -L "$out" || exit 2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
host=$here/../../..
tmp=$(mktemp -d "${TMPDIR:-/tmp}/model-reader.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
for name in modules symbols tokens number emit lex; do
    cp "$host/src/$name.mkt" "$host/src/$name.spec.mkt" "$tmp/"
done
cp "$here/main.mkt" "$here/items.mkt" "$here/layouts.mkt" "$tmp/"
sh "$host/maintainer/reference-input.sh" "$tmp/main.mkt" "$tmp/src" \
    bytes hex little_endian json byte_writer -- items layouts modules symbols tokens number emit lex > "$tmp/in"
"$seed" < "$tmp/in" > "$tmp/reader.c"
set --
if [ "${SANITIZE:-0}" = 1 ]; then set -- -fsanitize=address,undefined -fno-sanitize-recover=all; fi
"${CC:-cc}" -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type \
    -Werror=incompatible-pointer-types "$@" "$tmp/reader.c" -o "$out"
