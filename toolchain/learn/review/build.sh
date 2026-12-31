#!/bin/sh
# build.sh SELF_HOSTED_COMPILER NEW_EXECUTABLE
set -eu
[ "$#" = 2 ] || exit 2
compiler=$1 out=$2
test ! -e "$out" && test ! -L "$out" || exit 2
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
host=$here/../..
tmp=$(mktemp -d "${TMPDIR:-/tmp}/learn-review.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
# Only rewrite standard imports in our modules. Keep the resolver's
# carried sources and its compiler tokens byte for byte.
standard='bytes hex little_endian utf8 json byte_writer sha256 fs file_buffer file_snapshot directory path makoto_digest byte_index byte_pool'
local_modules='graph inventory interfaces subject declarations scripts policy'
tools='resolver standard manifest files digest'
frontend='modules symbols tokens number emit lex'
sh "$host/maintainer/reference-input.sh" "$here/main.mkt" "$tmp/src" $standard -- $local_modules >/dev/null
for name in $tools; do
    cp "$host/tools/$name.mkt" "$host/tools/$name.spec.mkt" "$tmp/src/"
done
for name in $frontend; do
    cp "$host/src/$name.mkt" "$host/src/$name.spec.mkt" "$tmp/src/"
done
mods=''
for name in $standard; do mods="$mods __std_$name"; done
sh "$host/input.sh" "$tmp/src" $mods $local_modules $tools $frontend > "$tmp/input"
"$compiler" < "$tmp/input" > "$tmp/review.c"
set --
if [ "${SANITIZE:-0}" = 1 ]; then
    set -- -fsanitize=address,undefined -fno-sanitize-recover=all
fi
"${CC:-cc}" -std=c11 -O1 -fwrapv -fno-strict-aliasing -Werror=return-type \
    -Werror=incompatible-pointer-types "$@" "$tmp/review.c" -o "$out"
