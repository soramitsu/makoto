#!/bin/sh
# Flat instructions and types were captured from the independent
# HelperReader and the original two-pass label resolver.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/helper_syntax
else
    bin=$1
fi
cd "$tmp"
printf ztest >key
i=0
while [ "$i" -lt 22 ]; do
    jq -j ".[$i]" "$here/positive.json" > program
    "$bin" key program >> observed
    printf '\n' >> observed
    i=$((i+1))
done
test "$(shasum -a 256 observed | cut -d' ' -f1)" = a5537410eccda49b36941297ee6878b737ca0cd1d48316c68dd98cfcd420fafd
reject() {
    if "$bin" key program > out 2>err || [ -s out ]; then
        echo "Unexpected acceptance of $(cat program)" >&2
        exit 1
    fi
    grep -q 'invalid helper or execution definition' err
}
i=0
while [ "$i" -lt 43 ]; do
    jq -j ".[$i]" "$here/negative.json" > program
    reject
    i=$((i+1))
done
for bad in 'unit bad() {}' 'unit ztest(unit x, int x) {}' 'unit ztest(void) {}' \
           'unit ztest() {} extra' 'ztest() {}' 'unit ztest() return 1;'; do
    printf '%s' "$bad" > program
    reject
done
echo 'Matched 22 C instruction streams and refused 49 invalid definitions.'

# Structured effect trees preserve C labels, nested tests, Sail bindings,
# typed undef values, partial writes, loop order and pattern arms.
for mode in c s; do
    printf ':effect-%s' "$mode" > key
    if [ "$mode" = c ]; then
        positive=10 negative=8
        digest=3259c35f3521622766de6297442f9d4fc71170aef781af8ee94cb9822884707b
    else
        positive=41 negative=31
        digest=9314cc69a9e4eb41c5f0489b6286e282e08cd28fc2817f019b0533f8c6f03aa5
    fi
    test "$(jq 'length' "$here/$mode-positive.json")" = "$positive"
    test "$(jq 'length' "$here/$mode-negative.json")" = "$negative"
    i=0
    while [ "$i" -lt "$positive" ]; do
        jq -j ".[$i]" "$here/$mode-positive.json" > program
        "$bin" key program >> "$mode-observed"
        printf '\n' >> "$mode-observed"
        i=$((i+1))
    done
    test "$(shasum -a 256 "$mode-observed" | cut -d' ' -f1)" = "$digest"
    i=0
    while [ "$i" -lt "$negative" ]; do
        jq -j ".[$i]" "$here/$mode-negative.json" > program
        reject
        i=$((i+1))
    done
done
echo 'Matched 51 structured trees and refused 39 invalid execution bodies.'
