#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    checker="$work/target/debug/expand_requests"
else
    checker=$1
fi
cd "$work"
jq -cnf "$here/fixture.jq" >packet
template="$here/ExpandRows.lean.in"
"$checker" packet "$template" >actual
# Reference JSON rows and shapes followed by the complete Lean module.
test "$(shasum -a 256 actual | cut -d' ' -f1)" = babe7e7b19cf3433e1e88a2efe4ec46c125978be86dd00bcb12a22c3fe9223ce
while read -r edit; do
    jq -c "$edit" packet >changed
    if "$checker" changed "$template" >refused 2>reason || [ -s refused ]; then
        echo "accepted $edit" >&2
        exit 1
    fi
    grep -qx 'invalid expansion argument or binding' reason
done < "$here/edits.txt"
echo "Matched 27 expansion requests, seven shapes and 81 source edits"
