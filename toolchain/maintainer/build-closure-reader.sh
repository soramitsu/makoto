#!/bin/sh
# Build the same Makoto source reader for both closure checks.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
bin=$1
tmp=$2
cp "$here/maintainer/standard-closure.mkt" "$tmp/main.mkt"
for suffix in mkt spec.mkt; do
    cp "$here/tools/files.$suffix" "$here/tools/digest.$suffix" "$here/tools/standard.$suffix" "$here/src/lex.$suffix" "$tmp/"
done
sh "$here/input.sh" "$tmp" files digest lex standard > "$tmp/input"
"$bin/makoto-seed" < "$tmp/input" > "$tmp/tool.c"
"${CC:-cc}" -std=c11 -Werror=return-type -Werror=incompatible-pointer-types "$tmp/tool.c" -o "$tmp/check"
