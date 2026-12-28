#!/bin/sh
# Rebuild the installed verifier source package with calls through
# mutable loans separated into statements. The input is the package
# assembled by tools.sh, including both copies of the checked kernel.
# This prepares source for checking. It does not certify the result.
set -eu
if [ "$#" != 3 ]; then
    echo "usage: $0 LIFT_LOANS TOOL_BUILD/derive NEW_PACKAGE" >&2
    exit 2
fi
lift=$(command -v "$1")
src=$2
out=$3
test -f "$src/Kamotsu.toml"
test -d "$src/src"
mkdir "$out"
stage=$out/.source
mkdir "$stage"
cp "$src/Kamotsu.toml" "$stage/"
cp -R "$src/src" "$stage/"
for name in abstracted algebra body buffers component countdown declarations \
    focus focused integers intro lower main observed optional projection \
    quantified ranges receipts renderer selection
do
    if [ "$name" != main ]; then
        test -f "$stage/src/$name.spec.mkt"
    fi
    "$lift" < "$src/src/$name.mkt" > "$stage/src/$name.mkt"
done
# Publish the manifest last. Never accept a partial output on a retry.
mv "$stage/src" "$out/src"
mv "$stage/Kamotsu.toml" "$out/Kamotsu.toml"
rmdir "$stage"
