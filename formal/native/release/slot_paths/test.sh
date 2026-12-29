#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/slot_paths
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$temp"

digest() {
    shasum -a 256 < "$1" | cut -d ' ' -f 1
}

tags() {
    "$bin" tags "$1" "$here/tag_model.lean.inc" "$here/tag.lean.inc"
}

prefixes() {
    "$bin" prefixes "$1" "$here/../../LengthWrite.lean.inc" "$here/prefix_model.lean.inc"
}

reject() {
    if "$1" changed > out 2> error || [ -s out ]; then
        echo "Unexpected acceptance of a $1 edit" >&2
        exit 1
    fi
    grep -qx 'invalid indexed-store observations' error
}

"$bin" cases > cases
test "$(digest cases)" = 7e0841cbcc107683f9eb4d750cc32bc0309503e1bd34a6a7a34b5ee8b24f85a4
tags "$here/tags.json" > tags
test "$(digest tags)" = cc1e8324830a4adbaba24441a2a72f478d6c6127aaad5161992b3b83c11df9ed
prefixes "$here/prefixes.json" > prefixes
test "$(digest prefixes)" = 2d3a83792523c2b0c9a68dc1c1a2e5796bbbcd4b9baea606de5a27519a8979d9
for i in 0 1 2 3 4; do
    jq --argjson i "$i" '.rows[$i][2] |= .[:-1]' "$here/tags.json" > changed
    reject tags
    for pc in $(jq -r ".[1].entries[$i].store_pcs[]" tags); do
        for edit in '.rows[$i][3] |= map(if .==[$pc] then [] else . end)' \
                    '.rows[$i][3] |= map(if .==[$pc] then [$pc,$pc] else . end)' \
                    '.rows[$i][1][(($pc-.rows[$i][0])/4)] = 0'; do
            jq --argjson i "$i" --argjson pc "$pc" "$edit" "$here/tags.json" > changed
            reject tags
        done
    done
done
for i in 0 1 2; do
    for off in $(jq -r ".routines[$i] | .seen as \$s | .static[] | select(. as \$v | \$s | index(\$v))" "$here/prefixes.json"); do
        jq --argjson i "$i" --argjson off "$off" '.routines[$i].static -= [$off]' "$here/prefixes.json" > changed
        reject prefixes
    done
done
for i in 1 2; do
    jq --argjson i "$i" '.routines[$i].paths |= .[:-1]' "$here/prefixes.json" > changed
    reject prefixes
done
for i in 0 1 2 3; do
    for j in 0 1 2; do
        jq --argjson i "$i" --argjson j "$j" '.routines[2].fixed[$i][$j] += 1' "$here/prefixes.json" > changed
        reject prefixes
    done
done
echo 'Matched both modules and receipts, rejected 26 tag and 26 prefix changes'

if [ "${SLOT_CHECK_LEAN:-0}" = 1 ]; then
    cp "$here/../../Flow.lean" Flow.lean
    { echo 'import Flow'; cat "$here/../guards.lean.inc"; } > GuardModel.lean
    cp "$here/../link_register.lean.inc" LinkRegister.lean
    cp "$here/../link_slot_memory.lean.inc" LinkSlotMemory.lean
    jq -jr '.[0]' tags > TagWriteSlots.lean
    jq -jr '.[0]' prefixes > PrefixSlots.lean
    export LEAN_PATH=.
    for name in Flow GuardModel LinkRegister LinkSlotMemory TagWriteSlots PrefixSlots; do
        lean -j1 -DwarningAsError=true -o "$name.olean" "$name.lean"
        leanchecker "$name"
    done
fi
