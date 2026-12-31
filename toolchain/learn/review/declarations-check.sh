#!/bin/sh
# declarations-check.sh [DIRECTORY_WITH_SELF_HOSTED_TOOLS]
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
host=$here/../..
tools=${1:-$host/../target/toolchain}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-declarations.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp "$here/declarations-check.mkt" "$tmp/main.mkt"
cp "$here/declarations.mkt" "$tmp/"
for name in lex tokens; do
    cp "$host/src/$name.mkt" "$host/src/$name.spec.mkt" "$tmp/"
done
sh "$host/maintainer/reference-input.sh" "$tmp/main.mkt" "$tmp/src" \
    bytes byte_index byte_pool hex little_endian json byte_writer -- lex tokens declarations > "$tmp/input"
set --
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- -fsanitize=address,undefined -fno-sanitize-recover=all
fi
for kind in seed checked; do
    "$tools/makoto-$kind" < "$tmp/input" > "$tmp/scan.c"
    "${CC:-cc}" -std=c11 -O1 -fwrapv -fno-strict-aliasing -Werror=return-type \
        -Werror=incompatible-pointer-types "$@" "$tmp/scan.c" -o "$tmp/scan"
    "$tmp/scan" || { echo "$kind declaration control $? failed" >&2; exit 1; }
    echo "$kind matched public declaration counts, sealing, interface edges and refusals"
done
