#!/bin/sh
# Exercise only the native projections and receipt binding here. The
# full linked replay also needs Lean and matching callee proofs.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/frame-progress.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    driver=$tmp/target/debug/frame_progress
else
    driver=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P)/$(basename "$1")
fi
cd "$tmp"
refuse() {
    if "$driver" "$@" >partial 2>err || [ -s partial ]; then
        echo "unexpected acceptance or partial output for $*" >&2
        exit 1
    fi
    grep -q 'invalid linked frame progress evidence' err
}
hash() { shasum -a 256 "$1" | cut -d' ' -f1; }
printf 'aaaabbbbccccdddd' >image
echo '{"fns":[{"name":{"module":"frame","name":"fixture"},"test":true,
 "ret":"Unit","effects":[],"params":[],"requires":[]},
 {"name":{"module":"frame","name":"seal_frame"},"test":false},
 {"name":{"module":"encoder","name":"seal"},"test":false},
 {"name":{"module":"frame","name":"open_frame"},"test":false}]}' >core
echo '{"entries":[[0,4100,0,4],[1,4096,4,4],[2,4104,8,4],[3,4108,12,4]],
 "symbols":[["_mk_fn0",0,4],["_mk_fn1",4,4]],
 "functions":[[4096,4,4],[4100,0,4],[4104,8,4],[4108,12,4]],
 "imports":[[4200,"_exit"],[4212,"_memmove"]],"probes":[]}' >view
echo '[{"fid":0,"start":4100,"unit":"done","observed":[],"seen":[0]}]' >traces
"$driver" domains >packet
head -1 packet | jq -e '.entries[0]==[4096,"frame::seal_frame"] and
    .entries[1]==[4100,"frame::fixture"] and .fixtures[0].size==4' >/dev/null
printf aaaa >expected
tail -n+2 packet >code
cmp expected code
echo '["linked Lean source",[]]' >rendered
"$driver" domains-result >previous
"$driver" domains-replay >again
cmp previous again
echo '{}' >previous
refuse domains-replay
cp traces original
jq '.[0].start=4104' original >traces
refuse domains
cp original traces
cp view reference
jq '.symbols[0][0]="_mk_fn1"' reference >view
refuse domains
jq '.entries[2][1]=4100' reference >view
refuse domains
jq '.entries[3][2]=13' reference >view
refuse domains
cp reference view
refuse public
refuse fixtures
"$driver" open_frame >packet
head -1 packet >rows
jq -e '.stops==[4200] and .imports==[4200,4212] and .starts==[4096,4100,4104,4108]' rows >/dev/null
printf dddd >expected
tail -n+2 packet >code
cmp expected code
mkdir -p crc control header/Plain header/Padded parent/arguments
echo transitive >control/Transitive.lean
echo sum >crc/Crc64Progress.lean
image_id=$(hash image)
jq -n --arg image "$image_id" --arg code "$(hash control/Transitive.lean)" \
    '{image_sha256:$image,transitive:{source_sha256:$code,entry_bounds:{"frame::inspect_header":73}}}' >control/bounds.json
jq -n --arg image "$image_id" --arg code "$(hash crc/Crc64Progress.lean)" \
    '{image_sha256:$image,address:5000,helper:"_mk_crc64_xz_copy",obligation_sha256:$code}' >crc/progress.json
echo '["inspect_header",4000,5000,4108,4112,"loans"]' >open_frame
echo '[["return",[]]]' >edges
"$driver" scan >data
jq -e '.header==4000 and .helper==5000 and .bound==73 and .start==4108' data >/dev/null
echo changed >control/Transitive.lean
refuse scan
echo header >header/HeaderProgress.lean
for label in Plain Padded; do
    echo source >"header/$label/HeaderGuards$label.lean"
    echo cnf >"header/$label/problem.cnf"
    echo lrat >"header/$label/refutation.lrat"
done
jq -n --arg image "$image_id" --arg code "$(hash header/HeaderProgress.lean)" \
    --arg model "$(hash header/Plain/HeaderGuardsPlain.lean)" --arg problem "$(hash header/Plain/problem.cnf)" \
    --arg evidence "$(hash header/Plain/refutation.lrat)" '
    def packet($label): {("HeaderGuards"+$label+".lean"):$model,"problem.cnf":$problem,"refutation.lrat":$evidence};
    {image_sha256:$image,proof_sha256:$code,entries:{"frame::write_header":{pc:4000}},
     guard_proofs:{Plain:packet("Plain"),Padded:packet("Padded")}}' >header/header-progress.json
echo '{"name":"seal_frame","start":4096,"targets":[[4000,"write_header"],[5000,"crc"]]}' >seal_frame
"$driver" seal_frame >packet
printf bbbb >expected
tail -n+2 packet >code
cmp expected code
echo changed >header/Padded/refutation.lrat
refuse seal_frame
echo lrat >header/Padded/refutation.lrat
echo changed >crc/Crc64Progress.lean
refuse seal_frame
echo paths >parent/arguments/SealPaths.lean
echo seal >parent/SealFrame.lean
jq -n --arg image "$image_id" --arg code "$(hash parent/SealFrame.lean)" --arg paths "$(hash parent/arguments/SealPaths.lean)" \
    '{image_sha256:$image,pc:4096,proof_sha256:$code,partition_sha256:$paths}' >parent/frame-seal-progress.json
"$driver" encoder >packet
head -1 packet | jq -e '.base==4104 and .target==4096 and .code==[1667457891]' >/dev/null
echo changed >parent/arguments/SealPaths.lean
refuse encoder
echo 'Checked frame projections, dependency digests and eleven altered inputs'
