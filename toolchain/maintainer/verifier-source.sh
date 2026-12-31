#!/bin/sh
# Rebuild the verifier or producer source package with calls through
# mutable loans separated into statements. The input is the package
# assembled by tools.sh, including both copies of the checked kernel.
# This prepares source for checking. It does not certify the result.
set -eu
if [ "$#" = 4 ] && [ "$4" = --producer ]; then
    mode=producer
elif [ "$#" = 3 ]; then
    mode=verifier
else
    echo "usage: $0 LIFT_LOANS TOOL_PACKAGE NEW_PACKAGE [--producer]" >&2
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
if [ "$mode" = producer ]; then
    set -- abstracted branches search pruned_candidates component countdown focus \
        focused intro lower main observed optional projection ranges receipts selection
else
    set -- abstracted algebra body buffers component countdown declarations \
        focus focused integers intro lower main observed optional projection \
        payload quantified ranges receipts renderer selection
fi
for name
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
