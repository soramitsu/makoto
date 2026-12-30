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

# Hash the actual upstream files and reject even a semantically equivalent
# replacement when its bytes no longer match a downstream receipt.
digest() { shasum -a 256 < "$1" | cut -d ' ' -f1; }
mkdir links
jq .public frame >links/public
jq --arg hash "$(digest links/public)" '.text|.public_receipt_sha256=$hash' frame >links/text
jq --arg hash "$(digest links/text)" '.start|.encoder_text_receipt_sha256=$hash' frame >links/start
jq .seal frame >links/seal
jq --arg start "$(digest links/start)" --arg seal "$(digest links/seal)" '
    .prepared|.start_receipt_sha256=$start|.seal_receipt_sha256=$seal' frame >links/prepared
jq --arg hash "$(digest links/prepared)" '.frame|.prepared_receipt_sha256=$hash' frame >links/frame
"$bin" frame-request links >linked
jq -e --arg hash "$(digest links/frame)" '.frame_receipt_sha256==$hash' linked >/dev/null
for name in prepared seal start text public; do
    cp "links/$name" saved
    printf '\n' >>"links/$name"
    reject frame-request links
    mv saved "links/$name"
done
jq '.assignment' assignment >links/assignment
printf 'prepared' >body
jq --arg hash "$(digest links/frame)" '.prepared|.frame_receipt_sha256=$hash' assignment >links/prepared
"$bin" assign-request links body >linked
jq -e --arg hash "$(digest links/assignment)" '.assignment_receipt_sha256==$hash' linked >/dev/null
printf '\n' >>links/frame
reject assign-request links body

# Inspect the same source bytes used for the module identity. Only a
# tactic starting a line after whitespace requires a retained CNF/LRAT.
mkdir -p archive/modules/A archive/assertions/FrameSuccessCrc
folder=archive/assertions/FrameSuccessCrc
printf 'theorem test : True := by\r\n\t  bv_decide +kernel\r\n' >archive/modules/FrameSuccessCrc.lean
printf '%s\n' '-- bv_decide ignored' >archive/modules/A/B.lean
printf 'clauses' >"$folder/problem.cnf"
printf 'witness' >"$folder/refutation.lrat"
jq -n --arg leaf "$(digest archive/modules/A/B.lean)" --arg root "$(digest archive/modules/FrameSuccessCrc.lean)" \
    --arg cnf "$(digest "$folder/problem.cnf")" --arg lrat "$(digest "$folder/refutation.lrat")" '
    {theorem:"Norito.Release.FrameSuccess.sealNative", assertions:{FrameSuccessCrc:{$cnf,$lrat}},
     compiled_modules:{FrameSuccessCrc:{source_sha256:$root},"A.B":{source_sha256:$leaf}},
     recompiled_modules:["A.B","FrameSuccessCrc"]}' >manifest
"$bin" manifest manifest archive | jq -e 'keys==["A.B","FrameSuccessCrc"]' >/dev/null
for edit in 'del(.assertions.FrameSuccessCrc)' '.assertions["A.B"]=.assertions.FrameSuccessCrc' \
    '.assertions.FrameSuccessCrc.lrat="wrong"' '.assertions.FrameSuccessCrc.cnf="wrong"' \
    '.theorem="other"' '.recompiled_modules|=reverse' 'del(.recompiled_modules[0])' \
    '.compiled_modules["A.B"].source_sha256="wrong"'; do
    jq "$edit" manifest >changed
    reject manifest changed archive
done
printf '\n' >>"$folder/refutation.lrat"
reject manifest manifest archive
echo 'Checked frame and assignment prerequisites, shared identities, signed SAT inventory and selected imports.'

# The frame archive retains a second copy of the public receipt, with
# the generated directory removed. Bind every upstream dependency and
# check a source hidden by the native frame module of the same name.
mkdir -p proof/generated proof/success-sources
printf 'hidden' >proof/success-sources/FrameSuccessCrc.lean
printf 'selected' >proof/generated/FrameSuccessCrc.lean
echo '{"image_sha256":"image","core":"core","ofuda":"ofuda","definitions":"defs"}' >proof/ids
echo '{"source":true}' >proof/signed
echo '{"image_sha256":"image","signed":{"source":true},"theorem":"Norito.Release.PreparedSeal.encodePrepared",
       "library_theorem":"Norito.Release.PreparedSeal.encode"}' >proof/prepared
echo '{"paths":{"Plain":{"module":"Plain"},"Padded":{"module":"Padded"}}}' >proof/physical
for key in headers primitives native_crc; do cp proof/ids "proof/$key"; done
jq --arg hash "$(digest proof/success-sources/FrameSuccessCrc.lean)" \
    '.+{modules:{FrameSuccessCrc:{source:$hash}}}' proof/ids >proof/success
jq --arg hash "$(digest proof/physical)" '.+{physical_receipt_sha256:$hash,modules:{}}' proof/ids >proof/writers
jq '.+{native:{source:"word",cnf:"sat",lrat:"trace"}}' proof/ids >proof/word
jq --arg headers "$(digest proof/headers)" --arg primitives "$(digest proof/primitives)" \
    --arg word "$(digest proof/word)" --arg success "$(digest proof/success)" --arg writers "$(digest proof/writers)" '
    del(.definitions)+{receipts:{$headers,$primitives,$word,$success,$writers}}' proof/ids >proof/caller
jq --arg frame "$(digest proof/caller)" --arg native_crc "$(digest proof/native_crc)" \
    --arg hash "$(digest proof/generated/FrameSuccessCrc.lean)" '
    .+{dependencies:{$frame,$native_crc,public_writers:.receipts.success},
       entries:{"frame::seal_frame":"Norito.Release.FrameSuccess.sealNative"},modules:{FrameSuccessCrc:$hash},
       module_sha256:{FrameSuccessCrc:"object"}}' proof/caller >proof/native_frame
jq --slurpfile parent proof/native_frame --arg native_frame "$(digest proof/native_frame)" \
    --arg native_crc "$(digest proof/native_crc)" '
    .receipts+={$native_frame,$native_crc}|.+{source:{source:true},definitions:"defs",entries:$parent[0].entries,domain:"40 ≤ capacity"}' \
    proof/caller >proof/inner
jq '.proof_directory="proofs-frame"' proof/inner >proof/outer
"$bin" frame-inputs proof >inputs
jq -cS '.+{compiled:{FrameSuccessCrc:{source_sha256:.native_frame.modules.FrameSuccessCrc,object_sha256:"object"},
                    FrameWordRange:{source_sha256:"word"}},
           shared:["MakotoPkg.Defs","FramePrimitiveProjection","SealWriterRefusal"]}' inputs >request
"$bin" assertions request proof | jq -e '.=={FrameWordRange:{cnf:"sat",lrat:"trace"}}' >/dev/null
for edit in 'del(.shared[2])' '.compiled.FrameWordRange.source_sha256="wrong"' \
    '.compiled.FrameSuccessCrc.object_sha256="wrong"' '.compiled.Extra={}' \
    '.native_frame.dependencies.public_writers="other"' '.caller.extra=true' \
    '.prepared.signed.source=false' '.headers.ofuda="other"' '.inner.extra=true'; do
    jq -cS "$edit" request >changed
    reject assertions changed proof
done
printf '\n' >>proof/success-sources/FrameSuccessCrc.lean
reject assertions request proof
for name in native_frame native_crc headers success writers primitives physical word caller; do
    cp "proof/$name" saved
    printf '\n' >>"proof/$name"
    reject frame-inputs proof
    mv saved "proof/$name"
done
echo 'Checked signed frame inputs, retained source identities and replay selection.'
