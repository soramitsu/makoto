#!/bin/sh
# The full little-endian function and the independently observed symbolic
# register columns let CI check the generated sources without a signed archive.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build
    tool="$temp/target/debug/crc_bindings"
else
    test "$#" = 1
    tool=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$temp"
xxd -r -p "$here/../link_marks/crc.hex" > code
facts="$here/memory.json"
set -- "$here/CopyBytes.lean.inc" "$here/CopyBlock.lean.inc" "$here/ScalarBytes.lean.inc" \
       "$here/EdgeRegisters.lean.inc" "$here/LaneImage.lean.inc" "$here/StoreMutants.lean.inc"
"$tool" memory code "$facts" "$@" > packet
jq -j '.[0]' packet > CrcCopyBytes.lean
jq -j '.[1]' packet > CrcScalarBytes.lean
jq -j '.[2]' packet > CrcEdgeRegs.lean
jq -j '.[3]' packet > CrcLaneImage.lean
jq -j '.[4]' packet > CrcStoreMutants.lean
jq -e 'length == 6 and .[5] == [
  {"name":"wrongSourceQ","pc_index":238},
  {"name":"wrongDestinationOffset","pc_index":238},
  {"name":"mismatchedCursors","pc_index":269},
  {"name":"wrongSecondSourceQ","pc_index":288}
]' packet >/dev/null
shasum -a 256 -c <<'SUMS'
c491d08ae0d5a9dd40962301e6557d6137fd014954545223c4594b9e56312e4d  CrcCopyBytes.lean
c525d52f8010cf928f0e08882ec336fd7463b065792d7a5caedaaa3fded5f01d  CrcScalarBytes.lean
b25e6e5a156b95d07de3f8f1b472c0ef4f869e226214c1005b90cf6582ab9f6f  CrcEdgeRegs.lean
9dae5fc9438efec7a007b5654e964b8e94801fa3e3e924af245efd2810d3b729  CrcLaneImage.lean
7ce42e73b69bc25e0b8f0bf8bf1dd52a34744449e0d56d414955cd87c7d28bcb  CrcStoreMutants.lean
SUMS

reject() {
    if "$tool" memory "$@" > rejected; then
        echo "unexpectedly accepted $edit" >&2
        exit 1
    else
        test "$?" = 1
    fi
    test ! -s rejected
}
for edit in '.groups[1][2][0][2]+=1' '.groups[0][2][1][2]+=1' '.groups[2][2][8][1]-=1' \
            '.paths[0]=.paths[1]' '.paths[49].stores[0][2]=15' '.paths[49].stores[0][0]+=1' \
            '.forms|=.[1:]' '.forms[0][-1]|=.[1:]' '.forms[-1][-1]|=.[1:]' \
            '.mini[1][3]=8' '.blocks[0][3]-=1' '.finals=[]' '.stop=999'; do
    jq "$edit" "$facts" > changed
    reject code changed "$@"
done
edit='changed first vector load base'
cp code changed
# Change the first LDR Q base register from X10 to X11.
echo 6501c03d | xxd -r -p | dd conv=notrunc of=changed bs=4 seek=237 2>/dev/null
reject changed "$facts" "$@"
echo 'Matched the five CRC64 memory proofs, four store controls and fourteen refusals.'

# Use the same cutpoints pinned in crc64_machine/test.sh. Supply small
# stand-ins for the compiled files here. The linked run checks real Lean
# proofs and hashes the files produced by that run.
digest() { shasum -a 256 | cut -d ' ' -f1; }
jq -cj . "$here/copy-layout.json" > layout
test "$(digest <layout)" = 1afb2eb88f081f7efc2a264a2b8d22f1b7f0b2caf1275e6da06a1a3ac472d4e6
"$tool" layout code layout > plan
jq -e --slurpfile f "$facts" '.memory==($f[0]|del(.start,.groups,.paths,.forms)) and
    .lanes.finals==[[2,580],[4,961]] and .window=={first:235,stop:592}' plan >/dev/null
jq '["vector",([.groups[][2][]|select(.[0]=="store")|.[1]]|unique),.groups]' "$facts" > vector
jq '.start as $s | ["scalar",([.paths[].stores[][0]|(.-$s)/4]|unique),.paths]' "$facts" > scalar
jq -n --slurpfile v vector --slurpfile s scalar \
   '{address:41784,offset:0,stores:(($v[0][1]+$s[0][1])|sort)}' > meta
model="$here/../link_slot_memory_crc.lean.inc"
"$tool" footprint code layout code meta vector scalar "$model" > copy
jq -e '.scalar_classes==96 and .vector_stores==38 and .scalar_stores==14 and
    .vector_blocks==19 and .vector_instructions==357 and (.indirect_store_pcs|length)==52' copy >/dev/null
jq '{image_sha256,symbol,function_start:.start,function_bytes:3936,whole_routine_words:984,mutation_checks:47}' copy > machine
jq '.[5]' packet > changes
names='CrcCopyMemory CrcCopyBytes CrcScalarBytes CrcAffine CrcEdgeRegs CrcLaneStep CrcLaneImage CrcLaneDecode CrcCopyResult CrcStoreMutants'
set -- code layout code full vector scalar "$model" copy machine changes
cp meta full
for key in $names; do
    if [ ! -f "$key.lean" ]; then printf '%s\n' "$key" >"$key.lean"; fi
    jq --arg name "$key" --arg sha "$(digest <"$key.lean")" '.modules[$name]=$sha' full > scratch
    mv scratch full
    set -- "$@" "$key.lean"
done
for key in $names; do
    printf 'object %s\n' "$key" > "$key.olean"
    set -- "$@" "$key.olean"
done
printf 'machine object\n' > image.olean
set -- "$@" image.olean
"$tool" compose "$@" > composed
jq -e --slurpfile inputs full --arg obj "$(digest <image.olean)" '
    .modules==$inputs[0].modules and .machine_sha256==$obj and (.module_sha256|length)==10 and
    .theorem=="CrcCopyResult.returned" and .physical_lane_blocks==18 and .vector_blocks==38 and
    .barrett_exits==2 and .machine_mutations==47 and (.copy_mutations|length)==4' composed >/dev/null
refuse() {
    if "$tool" "$@" > accepted || [ -s accepted ]; then
        echo "unexpected receipt acceptance $*" >&2
        exit 1
    fi
}
for edit in '.[0][1][0]=true' '.[1]|=.[0:4]' '.[2][0][2]=9'; do
    jq "$edit" layout > changed
    refuse layout code changed
done
for edit in '.stores|=.[1:]' '.stores+=[1]' '.offset=4'; do
    jq "$edit" meta > changed
    refuse footprint code layout code changed vector scalar "$model"
done
for edit in '.[1]+=[16]' '.[1]+=[238]' '.[2][0][1]-=1'; do
    jq "$edit" vector > changed
    refuse footprint code layout code meta changed scalar "$model"
done
for edit in '.symbol="wrong"' '.whole_routine_words=983' '.image_sha256="stale"' '.mutation_checks=0'; do
    jq "$edit" machine > changed
    cp machine good
    cp changed machine
    refuse compose "$@"
    cp good machine
done
for input in copy CrcScalarBytes.lean CrcAffine.olean image.olean; do
    mv "$input" saved
    : > "$input"
    refuse compose "$@"
    mv saved "$input"
done
echo 'Matched both receipts and rejected 17 changes to coverage, evidence and image identity.'

# Column zero is the constant. Exercise the last input column of a wide
# initializer and the first free seed bit of a zero-byte tail. Keep the
# two copy modes identical until the disagreement check.
jq -c .paths "$facts" > paths
dd if=/dev/zero of=matrix bs=153600 count=1 2>/dev/null
byte() { printf '%b' "$3" | dd of="$1" bs=1 seek="$2" conv=notrunc 2>/dev/null; }
for start in 0 76800; do
    byte matrix "$start" '\001'
    byte matrix $((start+1749)) '\001'
    byte matrix $((start+3225)) '\002'
done
"$tool" columns paths matrix > maps
jq -e 'length==48 and .[0]==["short",0,1] and .[1][3][7]==32 and .[2][3][0]==2' maps >/dev/null
cp matrix changed
byte changed 0 '\000'
refuse columns paths changed
for index in 0 1 8 9 3199; do
    cp matrix changed
    byte changed "$index" '\002'
    byte changed $((index+76800)) '\002'
    refuse columns paths changed
done
for edit in '.[0]=.[1]' '.[3].copy=true' '.[95].residue=16' '.[:-1]'; do
    jq "$edit" paths > bad
    refuse columns bad matrix
done
refuse columns paths code
echo 'Checked 48 register maps and rejected eleven altered path and register inputs.'
