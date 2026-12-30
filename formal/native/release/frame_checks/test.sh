#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/frame_checks
else
    test "$#" = 1
    bin=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
digest() { shasum -a 256 | cut -d ' ' -f1; }
reject() {
    if "$bin" "$@" >bad 2>err || [ -s bad ]; then
        echo "unexpected frame binding for $*" >&2
        exit 1
    fi
}

# The archive name is a single child directory. Both the outer release
# and the retained build record must identify the copied bytes.
printf '{}' >local
test "$("$bin" archive local)" = .
printf '{"proof_directory":"proofs-slot"}' >local
test "$("$bin" archive local)" = proofs-slot
for bad_name in '.' '..' 'proofs-x/..' 'proofs-x/y' 'proofs-\nchild'; do
    printf '{"proof_directory":"%s"}' "$bad_name" >changed
    reject archive changed
done
mkdir inputs
printf 'image' >inputs/image
printf 'artifact' >inputs/artifact
printf 'certificate' >inputs/ofuda
core_id=$({ printf 'makoto.core.v1\000'; cat inputs/artifact; } | digest)
cert_id=$({ printf 'makoto.ofuda.v1\000'; cat inputs/ofuda; } | digest)
jq -n --arg id "$(digest <inputs/image)" --arg core "sha256:$core_id" --arg ofuda "sha256:$cert_id" \
    '{image_sha256:$id,canonical_core:$core,source_certificate:$ofuda}' >inputs/build
jq '{build:.}' inputs/build >parent
"$bin" build . >expected
"$bin" parent . parent >observed
cmp expected observed
jq '.build.image_sha256="changed"' parent >changed
reject parent . changed
for key in artifact image ofuda; do
    cp "inputs/$key" saved
    printf 'changed' >>"inputs/$key"
    reject build .
    mv saved "inputs/$key"
done

# The signed reader must be unique and each proof skeleton must have
# exactly one site for the selected declaration.
printf '{"fns":[{"name":{"module":"frame","name":"open_frame"}}]}' >reader
test "$("$bin" open-entry reader)" = 0
jq '.fns+=.fns' reader >changed
reject open-entry changed
printf 'signed text' >post
for op in open success; do
    case $op in
        open) tag=SIGNED_POST ;;
        success) tag=SIGNED_SOME ;;
    esac
    printf 'a %s b' "$tag" >template
    test "$("$bin" "$op-source" template post)" = 'a signed text b'
    cat template template >changed
    reject "$op-source" changed post
done
mkdir binding
printf '{}' >binding/prior
printf '{"core":"c"}' >binding/ids
printf 'crc' >binding/FrameSuccessCrc.olean
printf 'open' >binding/FrameOpenChecksum.olean
jq -n --arg crc "$(digest <binding/FrameSuccessCrc.olean)" \
    --arg check "$(digest <binding/FrameOpenChecksum.olean)" \
    '{module_sha256:{FrameSuccessCrc:$crc,FrameOpenChecksum:$check}}' >binding/writers
"$bin" open-input binding binding | jq -e --arg id "$(digest <binding/writers)" \
    '.ids.core=="c" and .ids.native_frame==$id' >/dev/null
printf 'swapped' >binding/FrameOpenChecksum.olean
reject open-input binding binding

# A signed source mutation changes only the first typed magic-byte store.
jq -n '{fns:[{name:{module:"frame",name:"write_header"},public:false,ret:"Unit",
              params:(["RefMut","Ref","Value","Value","Value"]|map({mode:.})),
              body:[null,{kind:{Assign:{src:{Const:{Int:{ty:"U8",value:"78"}}}}}}]}]}' >writer-core
"$bin" changed-magic writer-core >modified
jq -e --slurpfile original writer-core '
    .==($original[0]|.fns[0].body[1].kind.Assign.src.Const.Int.value="77")' modified >/dev/null
for edit in '.fns[0].params[1].mode="Value"' '.fns[0].public=true' '.fns[0].ret="Bool"' \
            '.fns[0].body[1].kind.Assign.src.Const.Int.ty="U16"' \
            '.fns[0].body[1].kind.Assign.src.Const.Int.value="79"'; do
    jq "$edit" writer-core >changed
    reject changed-magic changed
done
printf 'namespace Norito.Release.HeaderWriter\nCORE_BODY\ntheorem source_effect' >model
printf 'def coreByte := 77' >body
printf 'theorem changed := rfl' >altered
"$bin" header-model model body >emitted
"$bin" header-control emitted altered >control
grep -qx 'namespace Norito.Release.HeaderWriterControl' control
grep -qx 'def coreByte := 77' control
reject header-model body body
reject header-control body altered
cat model model >duplicate
reject header-model duplicate body
: >empty-suffix
test "$("$bin" header-model "$here/../header_writer_refusal.lean.inc" empty-suffix | digest)" = 22743329a200a9a3d6727cd517a3a7fb640623e9b5144ea9b3b72145e0f5ad3c
reject header-control duplicate altered

# Only the selected store within the checked range is changed. The report
# must identify the exact altered bytes observed by the interpreter.
mkdir word word/native
printf '{"fns":[{"name":{"module":"frame","name":"write_word"}}]}' >word/artifact
printf '[[0,100,4,8]]' >word/ranges
printf 'skip\000\000\000\000\002\151\041\370' >word/image
printf '{"index":1,"original":4162939138,"altered":4162939137}' >word/edit
test "$("$bin" word-bytes word)" = '[0,4162939138]'
"$bin" word-change word >word/changed-code
printf '\000\000\000\000\001\151\041\370' >expected
cmp expected word/changed-code
printf '{"image_sha256":"i","core":"c","ofuda":"o"}' >word/ids
printf '{}' >word/signed
printf '{}' >word/word-base
for name in FrameWordSource.lean FrameWordRangeControl.lean native/FrameWordRange.lean \
            native/problem.cnf native/refutation.lrat; do printf '%s' "$name" >"word/$name"; done
"$bin" word-report word word | jq -e '.control.pc==104 and .control.original==4162939138' >/dev/null
printf 'changed' >word/changed-code
reject word-report word word
for edit in '.index=0' '.index=2' '.original=0' '.altered=0'; do
    jq -n "{index:1,original:4162939138,altered:4162939137}|$edit" >word/edit
    reject word-change word
done
printf '[[0,100,4,8],[0,100,4,8]]' >word/ranges
reject word-bytes word
cp word/ids word/primitive
cp word/ids word/header
jq -n '{obligations:["seal_frame","write_frame","write_header"]|
          map({id:("frame::"+.+"#s.post"),class:"postcondition"})}' >word/ofuda
"$bin" writer-inputs word | jq -e '(.seal_frame|length)==1 and (.write_header|length)==1' >/dev/null
printf '{"image_sha256":"other"}' >word/primitive
reject writer-inputs word
cp word/ids word/primitive
jq '.obligations[1].class="precondition"' word/ofuda >changed
mv changed word/ofuda
reject writer-inputs word

# Each public result must equal exactly one specification applied to its
# parameters, with at most one integer lift. The argument locals need
# not be contiguous or start at zero.
jq -n '
  def primitive($name;$id):
    {name:{module:"frame",name:$name},params:[{local:1},{local:3}],
     locals:[null,{ty:{Enum:0}}],
     ensures:[{prop:{kind:{Binary:["Eq",{kind:{Lift:{kind:"Result"}}},
       {kind:{Call:[$id,[{kind:{Local:1}},{kind:{Lift:{kind:{Local:3}}}}]]}}]}}}]};
  {types:[{Enum:{variants:["Fixed","Compact","Dense"]}}],
   spec_fns:[{name:{module:"frame",name:"offset"}},{name:{module:"frame",name:"step"}}],
   fns:[primitive("extend_crc";1),{name:{module:"frame",name:"extend_crc_range"}},primitive("payload_start";0)]}
' >core
test "$("$bin" primitives core)" = '[[0,"extend_crc","crcNative"],[2,"payload_start","offsetNative"]]'
test "$("$bin" range-entry core)" = 1
for edit in '.fns[0].params|=reverse' '.fns[2].ensures=[]' '.fns[2].ensures+=.fns[2].ensures' \
            '.spec_fns[1].name.module="elsewhere"' '.spec_fns[0].name.name="step"' \
            '.types[0].Enum.variants|=reverse' 'del(.fns[2])'; do
    jq "$edit" core >changed
    reject primitives changed
done
for edit in 'del(.fns[1])' '.fns += [.fns[1]]'; do
    jq "$edit" core >changed
    reject range-entry changed
done

# Compare all four modules with the original printer on actual linked
# payload_start and extend_crc outcomes.
terms="$here/PrimitiveTerms.lean.inc"
model="$here/../frame_primitives.lean.inc"
audit="$here/../../core_axioms.lean.inc"
"$bin" modules "$terms" "$model" "$audit" >sources
test "$(jq -jr .FramePrimitiveProjection sources | digest)" = 4c012c1b3d0efd235158142767d5620f6c798892766f55968338d6fcf16e880c
test "$(jq -jr .NativeOffset sources | digest)" = 36f9be4a52da3b41b6e62083b6837c37ef06f3a15d216899d67cf7ba8b5debe0
test "$(jq -jr .NativeCrc sources | digest)" = a8a2654f564fe4d60e99d613c9e78840fe7bc52ff4d5389c25625ec00e95e02c
test "$(jq -jr .FramePrimitiveSource sources | digest)" = b7d6e09ae9d19c0a2c01c2aec76a24dd152d0cde0423cce4d85a7d211b73675a
for marker in NATIVE_PROJECTIONS NATIVE_GOALS SECOND_GOAL SOURCE_JOIN; do
    sed "s/$marker/lost/" "$model" >changed
    reject modules "$terms" changed "$audit"
done

# Compare before and after replay using the same hashes and source bytes.
printf 'range' >native
jq -n --arg source "$(digest <native)" '
    {image_sha256:"image",source_sha256:$source,
     core_routine_sha256:"dc629735f9355e138daa4e0971877e27079fa9b0409ab8446af800267264584d"} as $expected |
    {expected:$expected,report:$expected,core:"core",
     definitions:"6e9d53c01d6d85d41fc01834bb5a5c752784ba2ef9ee2ba154c4f70ca084dce2"}
' >range
"$bin" range-source range native native | jq -e '.theorem=="Norito.Release.StreamingRange.Contract.linkedSourceContinued"' >/dev/null
for edit in '.definitions="other"' '.report.start=0' '.expected.core_routine_sha256="old" | .report=.expected'; do
    jq "$edit" range >changed
    reject range-source changed native native
done
reject range-source range native changed
reject range-source range changed changed

jq -n '
  ["CrcCopyMemory","CrcCopyBytes","CrcScalarBytes","CrcAffine","CrcEdgeRegs",
   "CrcLaneStep","CrcLaneImage","CrcLaneDecode","CrcCopyResult","CrcStoreMutants"] as $modules |
  {core:"c",ofuda:"o",image_sha256:"i"} as $ids |
  {ids:($ids+{source_sha256:"d"}), public:($ids+{definitions_sha256:"d"}),
   frame:($ids+{receipts:{headers:"h",primitives:"p",writers:"w",word:"x",success:"s",opened:"future"}}),
   address:200,bytes:8,success_sha256:"s",machine:"m",
   artifacts:($modules|map({key:.,value:[.,"obj-"+.]})|from_entries),
   crc:{address:200,symbol:"_mk_crc64_xz_copy",function_words:2,theorem:"CrcCopyResult.returned",
        machine_sha256:"m",image_sha256:"i",
        modules:($modules|map({key:.,value:.})|from_entries),
        module_sha256:($modules|map({key:.,value:("obj-"+.)})|from_entries)}}
' >caller
relation="$here/../crc64_memory_result.lean.inc"
"$bin" caller caller "$relation" "$relation" | jq -e '
    (.[0].receipts|length)==5 and (.[1].entries|length)==2 and
    .[1].reader_checksum=="Norito.Release.FrameOpen.rangeCheck"' >/dev/null
for edit in '.address+=4' '.bytes-=4' '.success_sha256="stale"' '.public.ofuda="other"' \
            '.frame.image_sha256="other"' '.ids.core="other"' '.public.definitions_sha256="other"' \
            '.machine="changed"' 'del(.crc.modules.CrcStoreMutants)' '.crc.modules.extra="extra"' \
            '.crc.module_sha256.CrcAffine="bad"' '.crc.modules.CrcCopyResult="stale"' \
            'del(.artifacts.CrcLaneImage)' '.crc.theorem="other"'; do
    jq "$edit" caller >changed
    reject caller changed "$relation" "$relation"
done
reject caller caller "$relation" changed
echo 'Frame primitive equations, CRC caller evidence and seeded range inputs passed'
