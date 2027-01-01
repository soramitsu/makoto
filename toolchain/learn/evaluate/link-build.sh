#!/bin/sh
# Compile the linker with the lexical and type readers of the pinned compiler.
set -eu
[ "$#" = 2 ] || exit 2
compiler=$1 out=$2
test ! -e "$out" && test ! -L "$out" || exit 2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
host=$here/../..
tmp=$(mktemp -d "${TMPDIR:-/tmp}/evaluate-link.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp "$here/link.mkt" "$tmp/main.mkt"
for module in admission shape frozen links; do cp "$here/../big/$module.mkt" "$tmp/"; done
for module in modules symbols tokens number emit lex; do
    cp "$host/src/$module.mkt" "$host/src/$module.spec.mkt" "$tmp/"
done
sh "$host/maintainer/reference-input.sh" "$tmp/main.mkt" "$tmp/src" \
    bytes hex little_endian utf8 json byte_writer sha256 fs -- \
    shape admission frozen links modules symbols tokens number emit lex > "$tmp/input"
"$compiler" < "$tmp/input" > "$tmp/link.c"
set --
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- -fsanitize=address,undefined -fno-sanitize-recover=all
fi
"${CC:-cc}" -std=c11 -O2 -fwrapv -fno-strict-aliasing -Werror=return-type \
    -Werror=incompatible-pointer-types "$@" "$tmp/link.c" -o "$out"
