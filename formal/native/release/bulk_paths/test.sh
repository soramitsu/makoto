#!/bin/sh
# Replay the observed loop trees and the original per-word controls.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/bulk_paths
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$temp"

digest() {
    shasum -a 256 < "$1" | cut -d ' ' -f 1
}

render() {
    "$bin" "$here/metadata.json" "$1" "$2" "$here/loop.lean.inc"
}

changed() {
    if [ "$1" = span ]; then render edit text; else render span edit; fi
}

reject() {
    if changed "$1" > out 2> error || [ -s out ]; then
        echo "Unexpected acceptance of $1 $2" >&2
        exit 1
    fi
    grep -qx 'invalid bulk writer path or loop' error
}

for name in span text; do xxd -r -p "$here/$name.hex" > "$name"; done
test "$(digest span)" = b289318e156a5464967c0a3990a3693ae2bf22f81a3ff577fec951b7f2a56f06
test "$(digest text)" = 73ffa481fbf378ba3f53a2d2201816ab776f61e0e0f0038fd6b563c1b7163ccd
render span text > result
test "$(digest result)" = 3e1b497fa0035e4537a8588ec1ce2ff8101ad542935740e9a5ab3c1ce086140d
sed '1d' result > BulkEntries.lean
test "$(digest BulkEntries.lean)" = 33c61a2c0385c696f64e68e6ddfac6a702b54f30b30333bf6962234a2ef90cfd

# The generator proposes paths. Some edits still admit a proposal. Check
# the digest of all proposed sources in order, including rejection slots.
for name in span text; do
    if [ "$name" = span ]; then
        words=122
        heads="13 41 56 110"
    else
        words=143
        heads="12 41 56 114"
    fi
    sed '$d' "$here/$name.hex" | xxd -r -p > edit
    reject "$name" truncated
    head -c "$((words*4-1))" "$name" > edit
    reject "$name" unaligned
    for i in $heads; do
        awk -v line="$((i+1))" 'NR == line { $0 = "c0035fd6" } { print }' "$here/$name.hex" | xxd -r -p > edit
        reject "$name" "return at $i"
    done
    i=0
    while [ "$i" -lt "$words" ]; do
        awk -v line="$((i+1))" '
            NR == line {
                digit=index("0123456789abcdef",substr($0,2,1))
                $0=substr($0,1,1) substr("1032547698badcfe",digit,1) substr($0,3)
            }
            { print }
        ' "$here/$name.hex" | xxd -r -p > edit
        case "$name-$i" in
            span-33|span-48|span-94|span-104|span-116|span-121|text-34|text-48|text-101|text-137|text-142)
                reject "$name" "$i"
                hash=rejected ;;
            *)
                changed "$name" > out
                sed '1d' out > proposed
                hash=$(digest proposed)
                case "$name-$i" in span-13|text-12) cp proposed "$name.lean" ;; esac ;;
        esac
        printf '%s %s %s\n' "$name" "$i" "$hash" >> edits
        i=$((i+1))
    done
done
test "$(digest edits)" = 5c9ae8138fa1490cb5a942cfc8417dcea7e0c6b366a6b7d94ce4f7ac3610d6b9
echo 'Matched both writers, 265 word edits, eight early returns and four truncations'

if [ "${BULK_CHECK_LEAN:-0}" = 1 ]; then
    cp "$here/../../Flow.lean" Flow.lean
    cp "$here/../ControlBounds.lean.inc" ControlBounds.lean
    cp "$here/../BulkProgress.lean.inc" BulkProgress.lean
    export LEAN_PATH=.
    for name in Flow ControlBounds BulkProgress BulkEntries; do
        lean -j1 -DwarningAsError=true -o "$name.olean" "$name.lean"
        leanchecker "$name"
    done
    # Each changed shift still forms a tree. The register no longer
    # establishes the descent inequality for all incoming states.
    for name in span text; do
        if lean -j1 -DwarningAsError=true "$name.lean" > "$name.log" 2>&1; then
            echo "Unexpected acceptance of changed $name descent proof" >&2
            exit 1
        fi
        grep -q 'error: unsolved goals' "$name.log"
        grep -q 'BitVec.toNat' "$name.log"
    done
    echo 'Lean checked both bounds and rejected both altered descent proofs'
fi
