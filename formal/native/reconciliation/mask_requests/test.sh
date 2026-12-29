#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    checker="$work/target/debug/mask_requests"
else
    checker=$1
fi
cd "$work"
modes="$here/modes.json"
code="$here/locations.c.in"
template="$here/MaskRows.lean.in"
jq -c -f "$here/sites.jq" "$modes" >packet
"$checker" packet "$code" "$modes" "$template" >actual
test "$(shasum -a 256 actual | cut -d' ' -f1)" = 3ddc54f3113ca01d80c3114393a0cc0f9866127380d67eaff22aa508d1693b21
reject() {
    if "$checker" "$1" "$2" "$modes" "$template" >refused 2>reason || [ -s refused ]; then
        echo "accepted $edit" >&2
        exit 1
    fi
    grep -qx 'invalid mask request, transfer or consumer' reason
}
while read -r edit; do
    jq -c "$edit" packet >changed
    reject changed "$code"
done < "$here/edits.txt"
for edit in 's/30899/30898/' 's/30901/30902/' 's/30905/30906/' '/fourth/d' 's/assert(z3/assert(#/'; do
    sed "$edit" "$code" >changed
    reject packet changed
done
echo "Matched 11 mask requests, 30 consumer slots and seven helper locations"
