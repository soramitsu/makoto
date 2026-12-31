#!/bin/sh
# Only the paired timing build embeds the fixed prefix introduced in
# Recall. Generate it from the very same random stream as the solver.
set -eu
seed=${1:?expected Makoto seed}
tmp=${2:?expected private slot build directory}
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
root=$(CDPATH='' cd "$here/../../../.." && pwd -P)
cp "$here/columns.mkt" "$tmp/columns.mkt"
sh "$root/toolchain/maintainer/reference-input.sh" "$tmp/columns.mkt" "$tmp/columns-src" \
    binary64 -- real point history > "$tmp/columns.input"
"$seed" < "$tmp/columns.input" > "$tmp/columns.c"
"${CC:-cc}" -std=c11 -O2 -fwrapv -fno-strict-aliasing "$tmp/columns.c" -o "$tmp/columns"
LC_ALL=C
export LC_ALL
prefix=$("$tmp/columns")
case $prefix in *[!0-M]*) echo 'invalid column encoding' >&2; exit 1 ;; esac
[ "${#prefix}" = 16384 ]
[ "$(grep -c '^    let prefix = b"";$' "$tmp/projection.mkt")" = 1 ]
# Keep the large literal after the solver declarations. Their source
# offsets must fit the seed's type representation.
sed -n '/^fn cached_columns(/,/^}/p' "$tmp/projection.mkt" > "$tmp/cache-function"
sed -e 's/^fn cached_columns(/pub fn cached_columns(/' \
    -e "s/^    let prefix = b\"\";$/    let prefix = b\"$prefix\";/" \
    "$tmp/cache-function" > "$tmp/prefix.mkt"
grep -q '^pub fn cached_columns(' "$tmp/prefix.mkt"
sed -e '/^fn cached_columns(/,/^}/d' -e 's/cached_columns(/prefix::cached_columns(/g' \
    "$tmp/projection.mkt" > "$tmp/with-columns.mkt"
grep -q 'prefix::cached_columns(' "$tmp/with-columns.mkt"
mv "$tmp/with-columns.mkt" "$tmp/projection.mkt"
