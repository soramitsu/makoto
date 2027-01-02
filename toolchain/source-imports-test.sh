#!/bin/sh
# Replay the receipts with the frozen standard table in the bootstrap tools.
# Build a second pair with the checkout sources in a private directory.
# Both pairs resolve real imports, including the reserved __std_ names.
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

# The checkout adds to_hex and find_sorted64 to the historical imports.
mkdir "$tmp/std"
for module in big_bits word_search little_endian; do
    cp "$standard/$module".*mkt "$tmp/std/"
done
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
    "${CC:-cc}" -std=c11 -Werror=return-type -O0 "$tmp/$name.c" -o "$tmp/makoto-$name"
done

sh "$here/source-big-bits-test.sh" "$bin/makoto-derive" "$driver" "$standard" "$tmp"
sh "$here/source-linked-lemma-test.sh" "$bin/makoto-derive" "$driver" "$standard" "$tmp"
