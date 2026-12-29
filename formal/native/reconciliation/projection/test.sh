#!/bin/sh
# Differential fixtures captured from the earlier independent generators.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/projection.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    checker=$tmp/target/debug/projection
else
    checker=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
refuse() {
    if "$checker" "$@" > out 2> err || [ -s out ]; then
        echo "unexpected output for $1" >&2
        exit 1
    fi
    grep -q 'invalid reconciliation' err
}
matches() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}

dd if=/dev/zero of=raw bs=3956 count=1 2>/dev/null
dd if=/dev/zero of=image bs=533048 count=1 2>/dev/null
"$checker" coverage raw "$here/blocks.json" > counts
jq -e '. == {scalar:378,sample:578,pointer_frame_and_abi:33,
  scalar_block_words_including_sharing:{entry:116,regular:61,mixed:105,checked:137}}' counts >/dev/null
"$checker" selector raw > code
matches code 85eba44f41a172e4e03ff29cf1f6bc369e0cd2d0b03f67cc4c090d4ac4427972
"$checker" regular raw "$here/blocks.json" > code
matches code 037eaf58bb5093062a0e3ac088cbe9718aa4f96422ca7fa89b548a2bcbf67243
jq -nc --rawfile ResidualPhysicalStep "$here/../ResidualPhysicalStep.lean" \
    --rawfile ResidualPublicationJump "$here/templates/ResidualPublicationJump.lean.in" \
    '{$ResidualPhysicalStep,$ResidualPublicationJump}' > sources
"$checker" branch "$here/stores.json" sources > code
matches code 145b10afd77507f8d46273291950d6304182af63c218250f004582729b3f359a
"$checker" image raw image > result
head -1 result | jq -e '.image_bytes == 533048 and .batch == 4295248336' >/dev/null
tail -n +2 result > code
matches code fb996629031f7afa4353fefff09a689601b7f8e331468549f22590a4289985e6

jq 'del(.frame)' "$here/blocks.json" > missing
refuse coverage raw missing
jq '.ResidualPhysicalStep = ""' sources > missing
refuse branch "$here/stores.json" missing
refuse selector counts
refuse image raw raw
printf '\001' | dd of=image bs=1 seek=281040 count=1 conv=notrunc 2>/dev/null
refuse image raw image
refuse project raw "$here/blocks.json"
refuse physical raw
refuse flow raw
refuse combined raw "$here/blocks.json" "$here/stores.json" sources
refuse changes raw "$here/changes.json" sources
mkdir job
printf '[[4,"%07912d"]]\n' 0 > unsigned
refuse control-plan unsigned "$here/changes.json" "$here/catalog.json" "$here/.." "$here/.." job
refuse control-report unsigned "$here/changes.json" "$here/catalog.json" "$here/.." "$here/.." job
test -z "$(ls -A job)"
sh "$here/../linked_controls.sh" --help | grep -q -- '--lean-bin'
if sh "$here/../linked_controls.sh" --image image --proof job > out 2> err || [ -s out ]; then
    echo "accepted missing Lean installation" >&2
    exit 1
fi
echo 'Reconciliation source fixtures and refusal checks passed'
