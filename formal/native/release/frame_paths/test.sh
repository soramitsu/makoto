#!/bin/sh
# Synthetic observer inputs exercise the renderer. The full run checks
# the generated Lean modules against the linked image.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/frame-paths.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -gt 0 ]; then
    exe=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
else
    mkdir "$tmp/term_bindings" "$tmp/frame_paths"
    cp -R "$here/../term_bindings/src" "$here/../term_bindings/Kamotsu.toml" "$tmp/term_bindings/"
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/frame_paths/"
    "${KAMOTSU:-kamotsu}" --package "$tmp/frame_paths" build >&2
    exe=$tmp/frame_paths/target/debug/frame_paths
fi
cd "$tmp"
fixture() {
    "$exe" fixture "$1" "$2" "$here/Fixture.lean.inc" "$here/Helper.lean.inc" \
        "$here/Scalar.lean.inc" "$here/Header.lean.inc" "$here/Writer.lean.inc"
}
encoder() {
    "$exe" encoder "$1" "$2" "$here/Encoder.lean.inc" machine progress
}
reject() {
    if "$@" > packet 2> err || [ -s packet ]; then
        echo "unexpected success or partial certificate" >&2
        exit 1
    fi
    grep -qx 'invalid frame observations' err
}
echo '10000094100000940f0000940f0000940f000094c0035fd6' | xxd -r -p > code
jq -cn '{
    fid:7,start:16,visits:6,names:[16,80,84,88,92],imports:[96],stops:[96],
    args:"x",binders:"(x : Bool)",unit:"theorem closed7 (x : Bool) : True := by trivial",
    lines:[["v0","Bool","x"],["v1","Bool","false"],["v2","Bool","v0"]],
    limits:{"frame::inspect_header":12},guards:[[36,"v2",false]],
    calls:[
        [16,80,"write_frame",256,{"0":[240,160,52],"1":[224,96,16],"2":1,"3":16,"4":[208,192,3],"5":3}],
        [20,84,"write_header",256,{"0":[240,160,52],"1":[224,96,16],"2":1,"3":48,"4":3}],
        [24,84,"write_header",256,{"0":[240,160,52],"1":[224,96,16],"2":0,"3":40,"4":0}],
        [28,88,"inspect_header",320,{}],
        [32,92,"crc",224,{data:192,count:3}]
    ]
}' > rows
fixture rows code > packet
jq -e '.[1] == {pc:16,caller_instructions:6,stack_at_calls:320,module:"FrameFixture7",
    reached_transfers:[[16,80],[20,84],[24,84],[28,88],[32,92]]}' packet >/dev/null
jq -jr '.[0]' packet > Fixture.lean
jq '.calls=[] | .guards=[]' rows > empty
fixture empty code > packet
jq -e '.[1].stack_at_calls == 0 and .[1].reached_transfers == []' packet >/dev/null
jq -jr '.[0]' packet > Leaf.lean
for change in '.calls += [.calls[0]]' '.calls[0][2]="other"' '.calls[2][4]["1"][2]=15' \
              '.calls[4][4].count=193' '.calls[4][4].data=225' '.limits={}' \
              '.guards[0][1]="v3"' '.lines[0][2]="v2"' '.names|=reverse'; do
    jq "$change" rows > changed
    reject fixture changed code
done

# A backward call at offset four lands at 8. Offsets must cover every word.
echo '1f2003d5fdffff97c0035fd6' | xxd -r -p > wrapper
echo '{"start":16,"target":8,"seen":[0,4,8]}' > abi
echo 'machine' > machine
echo 'progress' > progress
encoder abi wrapper > packet
jq -e '.[1] == {pc:16,words:3,call:20,target:8}' packet >/dev/null
jq -jr '.[0]' packet > Encoder.lean
for change in '.target=12' '.seen=[0,4]' '.seen=[0,4,4]' '.seen=[0,8,4]'; do
    jq "$change" abi > changed
    reject encoder changed wrapper
done
echo '1f2003d51f2003d5c0035fd6' | xxd -r -p > absent
echo '1f2003d5fdffff97fcffff97' | xxd -r -p > repeated
reject encoder abi absent
reject encoder abi repeated
head -c 11 wrapper > partial
reject encoder abi partial
shasum -a 256 -c <<'END'
8afef99e3889cc06c03524ac27036c22202338fcfa60fc1066be815230a31342  Fixture.lean
f031df958f19251fb322bb30bc543a3d70a2a10cc807d827fe4798c8a2b9ed4f  Leaf.lean
f8ce7d61bbae0b5374237d2bdb5437e59dbe34df78165b438447e9172d5c622e  Encoder.lean
END

# Five-fixture layout with one observed and one unreachable transfer.
echo 'fcffff97fbffff97c0035fd6c0035fd6c0035fd6' | xxd -r -p > bodies
jq -cn '{
    entries:([[16,"frame::write_word"]] + [range(0;5)|[32+4*.,"frame::case\(.)"]]),
    fixtures:[range(0;5)|{fid:.,start:(32+4*.),size:4,unit:"theorem closed\(.) : True := by trivial\n",
                          observed:[],seen:[]}]
} | .fixtures[0].seen=[0] | .fixtures[0].observed=[[32,32,[
    {register:0,kind:"descriptor",length:16,alignment:8,displacement:32},
    {register:0,kind:"mutable data",length:2,alignment:1,displacement:8}]]]' > traces
domains() {
    "$exe" domains "$1" "$2" "$here/Loans.lean.inc" "$here/Slot.lean.inc"
}
domains traces bodies > packet
jq -jr '.[0]' packet > ClosedFrameLoans.lean
jq -cS '.[1]' packet > sites
jq -e 'map(.status) == ["reached","unreachable"] and .[0].target == 16 and
    .[0].frame_bytes == 32 and .[1].private_slots == []' sites >/dev/null
for change in '.fixtures[0].observed=[]' '.fixtures[1].seen=[0]' '.fixtures[0].observed[0][0]=20' \
              '.entries[0][1]="other::target"' '.fixtures|=.[1:]' \
              '.fixtures[0].observed[0][2][0].displacement=31' \
              '.fixtures[0].observed[0][2][0].length=33' \
              '.entries+=[[64,"frame::inspect_header_bounded"]]'; do
    jq "$change" traces > changed
    reject domains changed bodies
done
reject domains traces partial
shasum -a 256 -c <<'END'
46e165439f1413a7b4e51ffe1d407dbea169aeced38fe72e76e5fe0077537b65  ClosedFrameLoans.lean
0a0542acd44e74ea6d84495af1cd8883c6e98923c53915df4b0b8263fc873ef0  sites
END
