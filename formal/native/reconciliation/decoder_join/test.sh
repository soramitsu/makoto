#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    checker="$work/target/debug/decoder_join"
else
    checker=$1
fi
cd "$work"
jq -cnf "$here/../ordered_sites/corpus.jq" > corpus
jq -cSf "$here/join.jq" corpus > join
template="$here/InnerJoinRows.lean.in"
"$checker" join "$template" > actual
# Reference headers, controls, gate and argument totals and complete Lean source.
test "$(shasum -a 256 actual | cut -d' ' -f1)" = 0b2b84c6404739a44fe1e7382e384d5aae441370fbce02162af759a97a928dde
while read -r edit; do
    jq -c "$edit" join > changed
    if "$checker" changed "$template" > refused 2> reason; then
        echo "accepted $edit" >&2
        exit 1
    fi
    test ! -s refused
    grep -qx 'invalid decoder join' reason
done < "$here/edits.txt"
echo "Matched 3,909 decoders, 9,095 selector arms, 74,418 source and 74,449 C slots"
