#!/bin/sh
# Frozen observations and separate symbolic proofs from the linked library.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/copy_paths
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$temp"
fixture=$here/fixture

digest() {
    shasum -a 256 < "$1" | cut -d ' ' -f 1
}

progress() {
    "$bin" progress "$1" payload text "$fixture/payload.lean.inc" "$fixture/text.lean.inc" "$here/walk.lean.inc"
}

slots() {
    "$bin" slots "$1" payload text assign "$here/assign.lean.inc"
}

assignment() {
    "$bin" assign "$1" body "$here/../text_assign_progress.lean.inc" "$here/assignment_audit.lean.inc"
}

reject() {
    if "$1" changed > out 2> error || [ -s out ]; then
        echo "Unexpected acceptance of $1 edit" >&2
        exit 1
    fi
    grep -qx 'invalid copy observations, store reachability or handoff' error
}

for name in payload text assign; do xxd -r -p "$fixture/$name.hex" > "$name"; done
progress "$fixture/observations.json" > progress.json
slots "$fixture/observations.json" > slots.json
test "$(digest progress.json)" = 1800dc9052bca3567fd81063857bf110067f3ae6f23b32803f8e2de7730464bc
test "$(digest slots.json)" = 15e9ec7ec47cfb12c18ae32244c9437ac9104d9d4c23e863f909c06a65a5648f
for name in payload text; do
    if [ "$name" = payload ]; then store=15; else store=31; fi
    for row in 0 1; do
        jq --arg name "$name" --argjson row "$row" \
            '.[$name].rows[$row][4] = []' "$fixture/observations.json" > changed
        reject progress
        jq --arg name "$name" --argjson row "$row" --argjson store "$store" \
            '.[$name].rows[$row][2] |= ((. + [$store]) | sort)' "$fixture/observations.json" > changed
        reject slots
    done
done
jq '.assign.seen[1]=5' "$fixture/observations.json" > changed
reject slots
echo 'Matched the copy walks, slot proofs and receipts, rejected eight changed paths and one unaligned observation'

xxd -r -p "$fixture/assignment-progress.hex" > body
assignment "$fixture/assignment-progress.json" > assignment.json
test "$(digest assignment.json)" = d72a07533d64853f42617021989b4d7e83647970f4b43b91e1ed4d37c91c2c5a
for edit in '.validator += 4' '.imports = []' '.bound = "0"' '.image_sha256 = ("x"*64)' '.pc += 1'; do
    jq "$edit" "$fixture/assignment-progress.json" > changed
    reject assignment
done
cp "$fixture/assignment-progress.json" changed
for i in 0 8 18 19 20 23 28 86; do
    sed "$((i+1))s/.*/00000014/" "$fixture/assignment-progress.hex" | xxd -r -p > body
    reject assignment
done
echo 'Matched four Text assignment walks and rejected eight cycles and five altered observations'

if [ "${COPY_CHECK_LEAN:-0}" = 1 ]; then
    native=$(CDPATH='' cd -- "$here/../.." && pwd)
    lib=$(CDPATH='' cd -- "$native/../lean/.lake/build/lib/lean" && pwd)
    export LEAN_PATH="$temp:$lib"
    cp "$native/Flow.lean" "$native/TextCopy.lean" "$native/TextObject.lean" .
    cp "$here/../ControlBounds.lean.inc" ControlBounds.lean
    cp "$fixture/assign.lean.inc" TextObjectCandidate.lean
    jq -jr '.[2]' slots.json > AssignSlot.lean
    replay() {
        lean -j1 -DwarningAsError=true -o "$1.olean" "$1.lean"
        leanchecker "$1"
    }
    for module in Flow ControlBounds TextCopy TextObject TextObjectCandidate AssignSlot; do replay "$module"; done
    for name in payload text; do
        if [ "$name" = payload ]; then index=0; else index=1; fi
        mkdir "$name-proof"
        cp "$fixture/$name.lean.inc" "$name-proof/CopyCandidate.lean"
        jq -jr ".[$index]" progress.json > "$name-proof/CopyProgress.lean"
        jq -jr ".[$index]" slots.json > "$name-proof/CopySlot.lean"
        (
            cd "$name-proof"
            export LEAN_PATH="$PWD:$temp:$lib"
            for module in CopyCandidate CopyProgress CopySlot; do replay "$module"; done
        )
    done
fi
