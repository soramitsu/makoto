#!/bin/sh
# Test the native loan projections without needing an Apple image or Lean.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/sha_loans
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
reject() {
    rc=0
    "$@" >bad 2>error || rc=$?
    test "$rc" = 1
    test ! -s bad
    grep -q 'invalid SHA loan projection' error
}
caller() {
    "$bin" caller "$1" "$2" "$here/Caller.lean.inc" "$here/Call.lean.inc" \
        "$here/Mutations.lean.inc" "$here/Call.json.in"
}

# A synthetic frame with two BLs, at 524 and 536, calls both compressors.
echo fd030091e0030091e18300918dffff97e0030091e18300919affff97fd7b40a9c0035fd6 | xxd -r -p >words
echo '{"targets":[[64,32],[128,64]],"units":[[512,36]],"text_size":36}' >text
"$bin" scan text words >inventory
jq -e '.[1]==[[512,[[3,64],[6,128]]]] and .[2]==9 and (.[0]|contains("[(524,64),(536,128)]"))' inventory >/dev/null
jq --slurpfile image text '{targets:$image[0].targets,start:.[1][0][0],name:"sha2::update",
    depths:[128,128,128,128,128,128,128,128,0],calls:.[1][0][1],constants:"def env := ()"}' inventory >spec
caller spec words >packet
jq -e '.[1][0].state_offset_from_entry_sp == -128 and .[1][0].block_offset_from_entry_sp == -96 and
       .[1][1].block_bytes==128 and (.[0]|contains("theorem composed536")) and
       .[2]==["alias","outside","callee","skip","fp_clobber"]' packet >/dev/null
for change in '.depths[4]=null' 'del(.calls[0])' '.calls[1][1]=64' '.targets[1][1]=32'; do
    jq "$change" spec >changed
    reject caller changed words
done
for change in '.text_size+=4' '.units[0][1]-=4' '.targets[0][0]=68'; do
    jq "$change" text >changed
    reject "$bin" scan changed words
done
xxd -p words | sed 's/8dffff97/8dffff17/' | xxd -r -p >tail
reject "$bin" scan text tail
xxd -p words | sed 's/fd030091/1f2003d5/' | xxd -r -p >changed
reject caller spec changed
echo 'Checked two linked compressor loans, five Lean controls and nine refusals.'

# Move the algorithm enum to index zero. The ABI checker must follow the
# type and parameter indices, including the two writable slice arguments.
jq -nS '
    def name($m;$n): {module:$m,name:$n};
    def arr($t;$n): {Array:[{Int:$t},$n]};
    def fn($m;$n;$params;$ret):
        {name:name($m;$n),requires:[],effects:[],ret:$ret,
         params:[$params|to_entries[]|{mode:.value[0],local:.key}],
         locals:[$params[]|{ty:.[1]}]};
    {Slice:{Int:"U8"}} as $bytes |
    ["Ref",$bytes] as $read | ["RefMut",$bytes] as $write |
    {types:[
        {Enum:{name:name("sha512";"Algorithm"),variants:["Sha384","Sha512","Sha512_224","Sha512_256"]}},
        {Struct:{name:name("sha2";"Sha256"),fields:([arr("U32";8),arr("U8";64),{Int:"U64"}]|map({ty:.}))}},
        {Struct:{name:name("sha512";"Hasher"),
          fields:([{Enum:0},arr("U64";8),arr("U8";128),{Int:"U64"},{Int:"U64"}]|map({ty:.}))}}
    ], fns:[
        fn("sha2";"finalize";[["Ref",{Struct:1}]];arr("U8";32)),
        fn("sha2";"digest";[$read];arr("U8";32)),
        fn("sha2";"digest224";[$read];arr("U8";28)),
        fn("sha256";"schema_hash";[$read];arr("U8";16)),
        fn("sha512";"digest";[["Value",{Enum:0}],$read,$write];"Bool"),
        fn("sha512";"finalize";[["Ref",{Struct:2}],$write];"Bool")
    ]}' >core
"$bin" abi core "$here/Abi.json.in" | grep -qx true
for change in '.types[0].Enum.variants|=reverse' '.types[2].Struct.fields[0].ty.Enum=1' \
        '.fns[4].params[2].mode="Ref"' '.fns[3].ret.Array[1]=17' '.fns[0].effects=["io"]' 'del(.fns[1])'; do
    jq "$change" core >changed
    reject "$bin" abi changed "$here/Abi.json.in"
done

# A context, descriptor and output in a production SHA-512 digest. Retain the
# symbolic capacity for the incorrect-width case, even when it is zero.
echo '[[520,-320,"sha512::finalize",0,"cap",[
    {"role":"context","region":"stack","offset":-304,"size":216,"align":8,"mutable":false},
    {"role":"output descriptor","region":"stack","offset":-48,"size":16,"align":8,"mutable":true},
    {"role":"output","region":"out","offset":0,"size":"cap","align":1,"mutable":true}]]]' >cases
"$bin" domains cases >proof
jq -e '(.[0]|contains("theorem domains520_0")) and (.[1][0]|contains("0 ≤ cap ∧ cap ≤ 65535"))
    and (.[1][0]|contains("216 = (0 : Int) ∨ cap = (0 : Int)"))' proof >/dev/null
for change in '.[0][3]=4' '.[0][5][0].align=0' '.[0][5][0].size="cap"' '.[0][5][2].offset=1'; do
    jq "$change" cases >changed
    reject "$bin" domains changed
done
echo '[{"region":"stack","offset":-256,"size":104},
       {"region":"stack","offset":-256,"size":32,"mutable":true}]' >alias
"$bin" alias alias | grep -q 'aliasRefutesDisjoint'
jq '.[1].mutable=false' alias >changed
reject "$bin" alias changed

# Move all six targets below the synthetic caller. Check the signed
# offsets, a 24-word batch boundary and all four mutation addresses.
jq -n '[64,128,192,256,320,384] as $targets |
    ["sha2::sha224_known_answer","sha512::widths_and_padding","sha256::schema_digest_block_boundaries",
     "sha2::digest","sha2::known_answers_and_padding","sha512::digest"] as $from |
    ["sha2::digest224","sha512::digest","sha256::schema_hash","sha2::finalize",
     "sha2::digest","sha512::finalize"] as $to |
    {units:[[512,112]],text_size:112,targets:$targets,
     incoming:[range(26) as $i | [520+4*$i,$targets[$i%6],$from[$i%6],$to[$i%6]]]}' >links
jq -r '.incoming[] | [.[0],.[1]] | @tsv' links >edges
printf '1f2003d51f2003d5' >linked.hex
while read -r pc target; do
    word=$((0x94000000 | (((target-pc)/4) & 0x3ffffff)))
    printf '%02x%02x%02x%02x' "$((word & 255))" "$(((word >> 8) & 255))" \
        "$(((word >> 16) & 255))" "$((word >> 24))" >>linked.hex
done <edges
xxd -r -p linked.hex >linked
"$bin" transfers links linked >transfers
jq -e '(.[0]|contains("edge608_64")) and .[1]==28 and ([.[2][].address]==[512,520,524,528])' transfers >/dev/null
for change in 'del(.incoming[0])' '.incoming[1][1]=64' '.targets[2]=128' '.text_size-=4'; do
    jq "$change" links >changed
    reject "$bin" transfers changed linked
done

jq -n --slurpfile edges links --slurpfile cases cases --slurpfile proofs transfers '
    {image_sha256:("0"*64),count:$proofs[0][1],incoming:$edges[0].incoming,controls:$proofs[0][2],
     records:[$edges[0].incoming[] as $row|$cases[0][0]|.[0]=$row[0]|.[2]=$row[3]]}' >observed
jq -rj '.[0]' proof >claims.lean
jq -rj '.[0]' transfers >edges.lean
"$bin" report observed claims.lean edges.lean "$here/Report.json.in" >result
jq -e '(.sites|length)==26 and .distinct_domains==26 and .sites[0].domains[0].output_capacity=="cap"
    and (.verification_sources["FinalizerDomains.lean"]|length)==64' result >/dev/null
jq 'del(.records[1])' observed >changed
reject "$bin" report changed claims.lean edges.lean "$here/Report.json.in"
echo 'Checked six signatures, domain and alias proofs, 26 transfers, four controls and 16 refusals.'

# Exercise the linked host on two compressor signatures and one caller.
mkdir host
cd host
jq -n '
def compressor($module;$ty;$size):
    {name:{module:$module,name:"compress"},requires:[],effects:[],ret:"Unit",
     params:[{mode:"RefMut",local:0},{mode:"Ref",local:1}],
     locals:[{ty:{Array:[{Int:$ty},8]}},{ty:{Array:[{Int:"U8"},$size]}}]};
{fns:[compressor("sha2";"U32";64),compressor("sha512";"U64";128),
      {name:{module:"sha2",name:"update"}}]}' >core
echo '[[0,512,0,8],[1,520,8,8],[2,528,16,8]]' >ranges
echo '{"base":512,"file":0,"functions":[[512,8],[520,8],[528,8]],"imports":[608],"probes":[],"fatal":[]}' >layout
echo '{"starts":[512,520,528]}' >environment
printf 'abcdefghijklmnopqrstuvwx' >code
cp code image
printf '000000000000000000000000000000001000000020000000' | xxd -r -p >depths
"$bin" linked compressors >bindings
"$bin" linked calls >calls
jq -e '.targets==[[512,32],[520,64]] and .text_size==24' calls >/dev/null
echo '["proof",[[528,[[0,512],[1,520]]]],6]' >scanned
"$bin" linked tasks >tasks
read -r pc skip size request <tasks
[ "$pc $skip $size" = '528 4 2' ]
printf '%s' "$request" | jq -e '.depths==[16,32] and .name=="sha2::update" and
    .calls==[[0,512],[1,520]] and (.constants|contains("#[512,520,528]"))' >/dev/null
mv core original
for edit in '.fns[0].params[0].mode="Ref"' '.fns[1].locals[1].ty.Array[1]=64' '.fns[1].name.name="other"'; do
    jq "$edit" original >core
    reject "$bin" linked compressors
done
echo '[]' >depths
reject "$bin" linked tasks

# A changed copy must replace the original word at its text address.
echo '{"address":512,"from":1684234849,"to":0,"rejected":"stack bounds"}' >edit
"$bin" linked change >new
[ "$(xxd -p -l4 new)" = 00000000 ]
[ "$(xxd -p -l4 image)" = 61626364 ]
printf 'stack bounds\ncaller trace' >rejection
"$bin" linked rejected >verified
echo 'unrelated failure' >rejection
reject "$bin" linked rejected
echo '{"address":512,"from":0,"to":1}' >edit
reject "$bin" linked change
echo '{"address":512,"rejected":"output overlaps context"}' >edit
echo '[[[516,0,null,[{"mutable":true}]]],[]]' >mutant
"$bin" linked alias >selected
[ "$(cat selected)" = '[{"mutable":true}]' ]
echo '[[[516,0,null,[]],[516,0,null,[]]],[]]' >mutant
reject "$bin" linked alias
echo 'Checked both compressors, linked caller requests, independent edits and seven host refusals.'
