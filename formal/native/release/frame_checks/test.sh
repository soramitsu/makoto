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
