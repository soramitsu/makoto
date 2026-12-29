#!/bin/sh
# Retained stream hashes from the independent allocation model.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/boundary_words
else
    bin=$1
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
fixture=$here/../reservation_words/allocation.json
"$bin" inputs >"$dir/input"
"$bin" outputs >"$dir/output"
test "$(digest "$dir/input")" = 586f5ac6b685befb0a3b2f986f507175fa540d2682463290ce8aa08205c82487
test "$(digest "$dir/output")" = b6739b105a74bba725dd596da6a6f4c8495dd0a936ac486f7e1c28c9db66a5fb
# The generator reads five build identities. Every case and summary must
# be reconstructed even when the reference cases have been changed.
sed 's/"reads": 0/"reads": 1/g' "$fixture" >"$dir/meta"
"$bin" report "$dir/meta" >"$dir/report"
cmp "$dir/report" "$fixture"
test "$(digest "$dir/report")" = 2ad486d252d596b0e70ac9b3403a087c83a40387364e440e321fc19ecda7bd00
test "$("$bin" verify "$dir/output")" = true
reject() {
    sed "$1" "$dir/output" >"$dir/changed"
    if "$bin" verify "$dir/changed" >"$dir/log" 2>"$dir/error"; then exit 1; fi
    test ! -s "$dir/log"
    grep -Fx 'different allocation trace, receipt reads or totals' "$dir/error" >/dev/null
}
reject '1s/err err/0 1/'
reject '1s/36893488147419103230/36893488147419103231/'
reject '52d'
echo 'Matched all 52 requests, wide ledger totals and canonical allocation bytes.'
