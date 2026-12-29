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

# Model two word reads and the recorded equality control. This short
# sequence tests projection only. The real run also checks wordSite,
# defaultTarget, maxBranch and fastReader in Lean.
echo '0280a05201000014' | xxd -r -p > default
echo '000000000b000094000000000900000008000094' | xxd -r -p > bounded
echo 'c0035fd6' | xxd -r -p > word
echo 'header model' > model
jq -cn '{
    entries:[["inspect_header",0,8,7],["inspect_header_bounded",1,16,6],["read_word",2,64,1]],
    seen:[0,1,2,3,4],calls:[[1,23],[4,31]],guards:2,
    control:{pc:28,word:9,replacement:3,returned_tags:[1,0],size:3,maximum:3},
    binders:"(x : Bool)",lines:[["v0","Bool","false"],["v1","Bool","x"]],conclusion:"v1"
}' > stream
reader() {
    "$exe" bounded "$1" bounded default word model "$here/Bounded.lean.inc" \
        "$here/Finishes.lean.inc" "$here/Refines.lean.inc"
}
reader stream > packet
jq -e '.[2].helper_calls == [[20,23],[32,31]] and .[2].reachable_header_words == 5' packet >/dev/null
jq -jr '.[0]' packet > Refines.lean
jq -jr '.[1]' packet > Bounded.lean
for change in '.seen|=.[1:]' '.calls[0][1]=31' '.calls[1][0]=3' '.entries[2][2]=68' \
              '.entries[1][2]=20' '.control.word=3' '.control.returned_tags=[1,1]' \
              '.control.maximum=4' '.lines[1][2]="v2"' '.conclusion="v7"'; do
    jq "$change" stream > changed
    reject reader changed
done
shasum -a 256 -c <<'END'
83e009ddf4ae0e03e2fd241636686d14187b12874a45d77d518a4afeda8ba572  Refines.lean
c06f6692a2bc9ea84794834f332f77d43a7736a192caf527923a87940e451b60  Bounded.lean
END

# A non-streaming layout has nine internal call sites. One header
# transfer and a Darwin copy are absent from the observed paths.
echo '1800009417000094170000941300009412000094f8ffff970f000094f8ffff97f0ffff970700009408000094' | xxd -r -p > public
jq -cn '
    def body($name;$start;$size;$sites):
        {name:$name,start:$start,size:$size,sites:$sites,memory:[],seen:[]};
    def site($pc;$name): [$pc,$name,64,[[-16,16]]];
    {wrapper:0,entries:[[16,"write_header"],[32,"inspect_header"],[48,"seal_frame"],
        [64,"open_frame"],[80,"write_frame"],[108,"read_word"],[112,"write_word"]],
     imports:[[116,"_bzero"],[120,"_memmove"]],
     bodies:[
        (body("write_header";16;12;[site(20;"write_word")]) | .seen=[1,2] | .memory=[[24,116]]),
        body("inspect_header";32;8;[site(32;"read_word"),site(36;"read_word")]),
        body("seal_frame";48;8;[site(48;"write_header"),site(52;"write_word")]),
        body("open_frame";64;4;[[64,"inspect_header",64,[[-48,32]]]]),
        body("write_frame";80;12;[site(80;"write_header"),site(84;"write_word")])
    ]}' > handoffs
jq -cn '[range(0;6)|"statement \(.)\n"]' > claims
echo 'audit' > audit
handoff() {
    "$exe" handoff "$1" "$2" claims "$here/Forwarded.lean.inc" model "$here/Calls.lean.inc" audit
}
handoff handoffs public > packet
jq -e '.[0] == null and (.[1]|length) == 6 and (.[2]|length) == 9 and
    .[2][0].outcome == "unreachable on header domain" and
    .[3][0].outcome == "domain proved" and .[3][1].outcome == "unreachable on frame domain"' packet >/dev/null
jq -cS . packet > ordinary.json
cat default public > extended
jq '.wrapper=8 | .entries[1][1]="inspect_header_bounded" | .entries+=[[24,"inspect_header"]] |
    .bodies[1].name="inspect_header_bounded" | .bodies[3].sites[0][1]="inspect_header_bounded"' handoffs > expanded
handoff expanded extended > packet
jq -e '(.[2]|length) == 10 and .[2][0].forwarded_registers == [0,1,8]' packet >/dev/null
jq -cS . packet > extended.json
for change in '.bodies[0].seen=[0,1,2]' '.bodies[0].memory=[]' '.bodies[4].seen=[2]' \
              '.bodies[1].sites|=.[1:]' '.bodies[0].sites[0][3]+=[[-24,16]]' \
              '.bodies[3].sites[0][3][0][0]=-80' '.bodies|=reverse' '.wrapper=8'; do
    jq "$change" handoffs > changed
    reject handoff changed public
done
shasum -a 256 -c <<'END'
781b45c7de2ea6ffaa81afedf8480678d5260e078dc46989e6bdf3aaeafc7ed9  ordinary.json
230a4ec3fde8d9a21aed95f9a89874c5da0b6b2fe1b4374d7ab11bba0f1b5484  extended.json
END

# One path visits all three callees. A second path returns immediately.
echo '81000054f5ffff97f8ffff97f1ffff97c0035fd6' | xxd -r -p > body
jq -cn '{
    name:"seal_frame",start:64,targets:[[16,"write_word"],[24,"crc"],[40,"write_header"]],
    args:"out n",bind:"(out n : BitVec 64)",domain:"v1",offset:"v2",size:"n",
    lines:[["v0","Bool","false"],["v1","Bool","true"],["v2","BitVec 64","out"]],
    paths:[[[[64,false]],[[64,"v1"]],"v1",[[68,24],[72,40],[76,16]],5],
           [[[64,true]],[[64,"v1"]],"v1",[],2]]
}' > seal
jq '.name="write_frame"' seal > "write"
echo 'writer model' > trace
writers() {
    "$exe" writers "$1" "$2" "$here/Partition.lean.inc" "$here/NativeWriter.lean.inc" \
        "$here/Done.lean.inc" "$here/ApplyHeader.lean.inc" audit trace
}
for name in write seal; do
    writers "$name" body > packet
    jq -e '(.[0] | contains("let v0") | not) and
           (.[1] | contains("fixedWalk1")) and .[2][1].calls == [] and
           .[2][0].calls == [[68,24],[72,40],[76,16]]' packet >/dev/null
    jq -cS . packet > "$name.json"
done
for change in '.targets|=reverse' '.paths[1][1][0][0]=68' '.paths[0][3]|=.[1:]' \
              '.paths[0][3][0][1]=16' '.paths[0][4]=0' '.size="v3"' \
              '.paths[1][0][0][1]=1' '.name="read_frame"'; do
    jq "$change" seal > changed
    reject writers changed body
done
reject writers seal code
shasum -a 256 -c <<'END'
d63296b365bfa87608e08393544880d198f7ce0e38d22beaf123b387baf07da7  write.json
9ddf843842e6a59030ab907b1951878cf673d728483f11514b1fde8440d8b625  seal.json
END
