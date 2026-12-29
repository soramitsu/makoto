#!/bin/sh
# Small independent receipt and import maps exercise both compositions.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/entry_archive
else
    test "$#" = 1
    bin=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
reject() {
    code=0
    "$bin" "$@" >bad 2>err || code=$?
    if [ "$code" != 1 ] || [ -s bad ] || ! grep -Fq 'invalid prepared encoder proof archive' err; then
        echo "unexpected archive verdict for $*" >&2
        exit 1
    fi
}

# Dependencies are visited in Lean search order. Identical imports
# retain their first provider and shared names are listed in byte order.
jq -n '
    def row($name): {object_sha256:("object."+$name),source_sha256:("source."+$name)};
    [{Z:row("Z"),A:row("A")},{B:row("B"),A:row("A")},{Z:row("Z")}]' >sources
"$bin" merge sources >inventory
jq -e '.[0] | map(.[0:2])==[["A",0],["B",1],["Z",0]]' inventory >/dev/null
jq -e '.[1]==["A","Z"] and .[0][2][2].source_sha256=="source.Z"' inventory >/dev/null
for edit in '.[1].A.source_sha256="other"' '.[2].Z.object_sha256="other"' 'del(.[0].A.object_sha256)'; do
    jq "$edit" sources >changed
    reject merge changed
done
printf '%s' '[{"A":{},"\u0041":{}}]' >changed
reject merge changed

jq -n '
    {core:"core",ofuda:"ofuda",checked_core_sha256:"model",signed_core_sha256:"source"} as $signed |
    {image_sha256:"image"} as $image |
    {frame:($image+{signed:$signed}), public:$image, seal:$image,
     start:($image+{encoder_text_receipt_sha256:"text"}),
     text:($image+{public_receipt_sha256:"public"}),
     prepared:($image+{signed:$signed,start_receipt_sha256:"start",seal_receipt_sha256:"seal"}),
     hashes:{public:"public",text:"text",start:"start",seal:"seal",frame:"imports",prepared:"prepared"}}' >frame
"$bin" frame frame >claim
jq -e '.theorem=="Norito.Release.PreparedFrame.outcome" and .frame_receipt_sha256=="imports"
       and .prepared_receipt_sha256=="prepared" and .signed.core=="core"' claim >/dev/null
for edit in '.frame.signed.core="other"' '.frame.signed.ofuda="other"' '.public.image_sha256="other"' \
    '.prepared.signed.checked_core_sha256="other"' '.seal.image_sha256="other"' \
    '.hashes.start="other"' '.hashes.seal="other"' '.hashes.text="other"' '.hashes.public="other"'; do
    jq "$edit" frame >changed
    reject frame changed
done

printf 'prepared' >body
id=$(shasum -a 256 < body | cut -d ' ' -f1)
jq --arg id "$id" '
    {prepared:(.+{proof_sha256:$id,compiled_modules:{PreparedFrame:{source_sha256:$id}}}),
     assignment:{theorem:"Norito.Release.TextAssignResult.verified",signed:.signed,
                 image_sha256:.image_sha256,proof_sha256:"a",compiled_modules:{TextAssignResult:{source_sha256:"a"}}},
     hashes:{frame:"imports",prepared:"frame",assignment:"assignment"}}' claim >assignment
"$bin" assign assignment body | jq -e '.theorem=="Norito.Release.PreparedAssign.encoded" and
    .frame_imports_sha256=="imports" and .assignment_receipt_sha256=="assignment"' >/dev/null
for edit in '.hashes.frame="other"' '.assignment.theorem="other"' '.prepared.theorem="other"' \
    '.assignment.signed.core="other"' '.prepared.compiled_modules.PreparedFrame.source_sha256="other"' \
    '.assignment.compiled_modules.TextAssignResult.source_sha256="other"'; do
    jq "$edit" assignment >changed
    reject assign changed body
done
printf '\n' >> body
reject assign assignment body

# The selected records come from the verified upstream map, independently
# of the objects in the observed closure. The host compares them afterwards.
for mode in frame assign; do
    if [ "$mode" = frame ]; then
        first=FrameSuccessCrc second=PreparedSeal name=PreparedFrame
    else
        first=TextAssignResult second=PreparedFrame name=PreparedAssign
    fi
    jq -n --arg a "$first" --arg b "$second" --arg name "$name" '
        [{($a):1, ($b):2, unused:3}, {($a):0, ($b):2, ($name):3, ($name+"Controls"):4}]' >closure
    "$bin" "$mode-imports" closure >selected
    jq -e --arg a "$first" --arg b "$second" '.=={($a):1,($b):2}' selected >/dev/null
    jq --arg b "$second" 'del(.[1][$b])' closure >changed
    reject "$mode-imports" changed
    jq '.[1].unexpected=4' closure >changed
    reject "$mode-imports" changed
done
echo 'Checked frame and assignment prerequisites, shared identities and selected imports.'
