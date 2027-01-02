#!/bin/sh
# The two historical imports are part of the pinned input, including the
# reserved __std_ module names. Build the same tools against those sources
# in a private directory. Nothing from this directory is installed.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
bin=$(CDPATH='' cd "$1" && pwd -P)
standard=$here/../std
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-imports.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
seed=$bin/makoto-seed
driver=$bin/makoto-package

# Use the ordinary Makoto source table generator. big_bits predates to_hex
# and word_search predates find_sorted64. Their little_endian is unchanged.
mkdir "$tmp/std"
cp "$here"/source-pinned/standard/*.mkt "$standard"/little_endian.*mkt "$tmp/std/"
cp "$here/maintainer/standard-source.mkt" "$tmp/main.mkt"
cp "$here/tools/files.mkt" "$here/tools/files.spec.mkt" "$tmp/"
sh "$here/input.sh" "$tmp" files > "$tmp/input"
"$seed" < "$tmp/input" > "$tmp/emit.c"
"${CC:-cc}" -std=c11 -Werror=return-type -O0 "$tmp/emit.c" -o "$tmp/emit"
(cd "$tmp" && ./emit big_bits word_search little_endian > standard.mkt)

sh "$here/tools.sh" "$seed" "$tmp" "$here" --prepare-package
sh "$here/tools.sh" "$seed" "$tmp" "$here" --prepare-verifier
for name in package derive; do
    pkg=$tmp/tool-build/$name
    cp "$tmp/standard.mkt" "$pkg/src/"
    "$driver" lock "$pkg" > "$tmp/$name.lock"
    "$driver" build-locked "$pkg" "$tmp/$name.lock" > "$tmp/$name.c"
    "${CC:-cc}" -std=c11 -Werror=return-type -O0 "$tmp/$name.c" -o "$tmp/$name"
done

sh "$here/source-big-bits-test.sh" "$tmp/derive" "$tmp/package" "$standard" "$bin"
sh "$here/source-linked-lemma-test.sh" "$tmp/derive" "$tmp/package" "$standard" "$bin"
