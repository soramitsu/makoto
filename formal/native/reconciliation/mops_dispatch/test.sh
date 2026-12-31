#!/bin/sh
# Check all MOPS selectors and register-independent paths on small decoder fragments.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if test "$#" = 0; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin="$dir/target/debug/mops_dispatch"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$dir"
reject() {
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1 && test ! -s out && test -s err || exit 1
}
digest() {
    shasum -a 256 "$1" | cut -c1-64
}
cp "$here/fixtures/"* .
cp "$here/../mops_trials/fixtures/"*.json .
jq -c 'map(.[0:5])' words.json >opcodes.json
echo '[[[[27,1,1],[25,1,0]],"A64_LoadStore"],[[],"Other"]]' >root
jq -c 'map(. as [$k,$o,$tag] |
    ["cpy","cpyf","set","setg"][$k] as $name |
    {tag:$tag,target:"zdecode_\($tag)_mcpymset_\($name)",nested:false,invalid:[],avoid:[],location:"",
     need:(if $k<2 then [[24,6,29-4*$k],[21,1,0],[10,6,4*$o+1]]
           else [[21,9,206+32*($k-2)],[10,4,4*$o+1]] end),
     fields:([[0,5],[5,5],[12,4],[16,5]] + (if $k<2 then [[22,2]] else [] end) + [[30,2]])})' \
    selectors.json >rows.json
"$bin" paths root rows.json selectors.json opcodes.json >got
cmp words.json got
jq -e 'length == 480 and (map(.[4]) | unique | length) == 480 and
       (map(select(.[5] | length == 2)) | length) == 24' got >/dev/null
for edit in '.[0].nested=true' '.[0].invalid=[[1,1,1]]' '.[0].avoid=[[1,1,1]]' \
            '.[0].need+=[[0,5,0]]' '.[32].tag+=20' '.[16].tag+=20'; do
    jq -c "$edit" rows.json >bad
    reject paths root bad selectors.json opcodes.json
done
echo '[[[[5,5,0]],"A64_LoadStore"]]' >bad
reject paths bad rows.json selectors.json opcodes.json
jq -c '.[0][0][0][2]=0' root >bad
reject paths bad rows.json selectors.json opcodes.json
for edit in '.[0][1]=1' '.[0][4]+=1' '.[191][4]+=32' '.[479][4]+=65536' '.[2]=.[1]' '.[:-1]'; do
    jq -c "$edit" opcodes.json >bad
    reject paths root rows.json selectors.json bad
done
# Start with SET so both missing halves of the retry path are tested on SET.
jq -c 'map(select(.[0]>=2)) + map(select(.[0]<2))' words.json >set-words
jq -c 'map(.[0:5])' set-words >set-first
"$bin" paths root rows.json selectors.json set-first >got
cmp set-words got
for edit in '.[32:]' '.[:32]'; do
    jq -c "$edit" rows.json >bad
    reject paths root bad selectors.json set-first
done
# Expand the four operation forms over all forty decoders.
jq -c 'to_entries | map(.value.target as $name |
    [.key,[$name,0,("zexecute_aarch64_instrs_memory_mcpymset_"+($name|split("_")|last))]])' \
    rows.json >sites.json
jq -r --rawfile src decode.sail.in '.[][1] | .[0] as $name | .[2] as $exec |
    ($name|contains("_cpy")) as $copy | $src |
    gsub("@symbol@";$name[1:]) | gsub("@execute@";$exec[1:]) |
    gsub("@tag@";if $name|endswith("_setg") then "HaveMTEExt();" else "" end) |
    gsub("@options@";if $copy then "options_name : bits(4) = op2; match op1 {"
        else "options_name : bits(2) = op2[1 .. 0]; match op2[3 .. 2] {" end) |
    gsub("@retry@";if $copy then "throw(Error_See(0));" else "" end) |
    gsub("@guard@";if $copy then "s == 31 | " else "" end)' sites.json >instrs64.sail
jq -c --rawfile src decode.c.in 'map(.[1] | .[0] as $name | .[2] as $exec |
    ($name|contains("_cpy")) as $copy | {key:$name,value:($src |
    gsub("@execute@";$exec) |
    gsub("@tag@";if $name|endswith("_setg") then "zHaveMTEExt(UNIT);" else "" end) |
    gsub("@options@";if $copy then "a = zop1; b = zop1; c = zop1; zoptions_name = zop2;"
        else "a = (safe_rshift(M, 64 - 2) & (zop2 >> INT64_C(0))); b = (safe_rshift(M, 64 - 2) & (zop2 >> INT64_C(2)));" end) |
    gsub("@retry@";if $copy then "zError_See(0);" else "" end) |
    gsub("@guard@";if $copy then "(zs == INT64_C(31)) || " else "" end))}) |
    from_entries' sites.json >decoders.json
"$bin" labels instrs64.sail rows.json sites.json decoders.json >labels
jq -e --slurpfile expected selectors.json '.[1]==$expected[0] and (.[0]|length)==40' labels >/dev/null
"$bin" function zdecode_153_mcpymset_cpy instrs64.sail >first
jq -e --arg sha "$(digest first)" '.[0][0].source==$sha' labels >/dev/null
reject function zdecode_unknown instrs64.sail
for edit in 's/s == n/n == n/' 's/0b01 =>/0b10 =>/' 's/HaveMTEExt/HaveOther/' \
            's/sz !=/sz ==/' 's/Constraint_NOP/Constraint_UNDEF/'; do
    sed "$edit" instrs64.sail >bad
    reject labels bad rows.json sites.json decoders.json
done
for edit in 's/zHaveFeatMOPS/zHaveOther/g' 's/zstageshadowz37 = zstage/zstageshadowz37 = x/g' \
            's/zd, zn, zoptions_name/zn, zd, zoptions_name/g' 's/INT64_C(2)/INT64_C(3)/g'; do
    sed "$edit" decoders.json >bad
    reject labels instrs64.sail rows.json sites.json bad
done
jq '.[0][1][2]="wrong"' sites.json >bad
reject labels instrs64.sail rows.json bad decoders.json
jq '.[0].fields[0][1]=4' rows.json >bad
reject labels instrs64.sail bad sites.json decoders.json

cat mem.sail.in mem.sail.in >mem.sail
jq -r 'to_entries[] | (if .value==0 then "bits(64)" else "boolean()" end) as $type |
    "function \(.key) () = {\n    return(__UNKNOWN_\($type))\n}"' choices.json >stubs.sail
"$bin" names >names
jq -c 'map({key:.,value:(
    if startswith("zexecute_") then "zzzero_sizze_exceptions = false;"
    elif .=="zPhysMemTagWrite" then "x = zundefined_PhysMemRetStatus(UNIT);"
    elif endswith("SizzeChoice") then "x = UINT64_C(0x0000000000000000); return x;"
    else "x = false; return x;" end)})|from_entries' names >helpers.json
printf 'size = INT64_C(16);\n  zTAG_GRANULE = size;\n' >granule.c
"$bin" choices mem.sail stubs.sail helpers.json granule.c >got
cmp choices.json got
reject choices mem.sail.in stubs.sail helpers.json granule.c
sed 's/16/32/' granule.c >bad
reject choices mem.sail stubs.sail helpers.json bad
sed 's/__UNKNOWN_boolean/__UNKNOWN_bits/' stubs.sail >bad
reject choices mem.sail bad helpers.json granule.c
for edit in 's/return x/return y/' 's/ = false;/ = true;/' 's/zundefined/zdefined/'; do
    sed "$edit" helpers.json >bad
    reject choices mem.sail stubs.sail bad granule.c
done
echo "Checked 40 MOPS decoders, 480 opcode paths and 11 setup choices"
