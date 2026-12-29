#!/bin/sh
# The default controls use synthetic observations. Supply --archive DIR
# to exercise every file in a real five-file scheduler packet as well.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -gt 0 ] && [ "$1" != --archive ]; then
    bin=$1
    shift
else
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/cooperative
fi
reject() {
    code=0
    "$@" >"$tmp/out" 2>"$tmp/err" || code=$?
    if [ "$code" != 1 ] || [ -s "$tmp/out" ] || [ ! -s "$tmp/err" ]; then
        echo "Expected rejection for $*" >&2
        exit 1
    fi
}
awk 'BEGIN {
    split("5000 2550 625 420 256 256 256", n)
    for (i=1; i<=7; i++) for (j=0; j<n[i]; j++) print substr("shapklr", i, 1), j
}' >"$tmp/rows"
cp "$tmp/rows" "$tmp/rust.txt"
cp "$tmp/rows" "$tmp/lean.txt"
"$bin" transcripts "$tmp" "$tmp" >"$tmp/result"
echo "9363 observations Counter({'s': 5000, 'h': 2550, 'a': 625, 'p': 420, 'k': 256, 'l': 256, 'r': 256})" |
    cmp - "$tmp/result"
for k in s h a p k l r; do
    sed "s/^$k 0$/$k 1/" "$tmp/rows" >"$tmp/lean.txt"
    reject "$bin" transcripts "$tmp" "$tmp"
done
for edit in '1d' '1s/^s/h/' '1s/^s/x/' '1s/ //'; do
    sed "$edit" "$tmp/rows" >"$tmp/lean.txt"
    cp "$tmp/lean.txt" "$tmp/rust.txt"
    reject "$bin" transcripts "$tmp" "$tmp"
done
reject "$bin" transcripts "$tmp" "$tmp" extra
echo 'Checked 9,363 observations, seven changed answers, four invalid pairs and an extra argument.'
[ "$#" -gt 0 ] || exit 0
[ "$#" = 2 ] && [ "$1" = --archive ] || exit 1
export S1_COOPERATIVE="$bin"
launcher=$here/../../lean/audit/S1/cooperative_tasks.sh
sh "$launcher" --archive "$2"
cp -R "$2" "$tmp/packet"
for name in report.json interpreter.json tasks.json rust.txt lean.txt; do
    printf ' ' >>"$tmp/packet/$name"
    reject sh "$launcher" --archive "$tmp/packet"
    cp "$2/$name" "$tmp/packet/$name"
done
touch "$tmp/packet/extra"
reject sh "$launcher" --archive "$tmp/packet"
mv "$tmp/packet/extra" "$tmp/extra"
mv "$tmp/packet/tasks.json" "$tmp/tasks.json"
reject sh "$launcher" --archive "$tmp/packet"
echo 'Rejected all five changed files, a missing file and an extra file.'
