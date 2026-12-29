#!/bin/sh
set -eu

here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/site_tables
else
    bin=$1
fi
cd "$temp"
reject() {
    if "$bin" "$@" >out 2>err || [ -s out ]; then
        echo "Unexpected acceptance of $*" >&2
        exit 1
    fi
    grep -q 'invalid site table' err
}
matches() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}
# Expected file hashes come from the independent Python drivers.
jq -cn '[[[],["b0","d2"]],[["l0"],["h3","s22","s109","s4","w2","s2","s3"]],
         [[],["w1"]],[[],["w0","h2","s1"]]] as $samples |
         [range(4817)|$samples[.%4]]' > programs
echo '[["a",0,0]]' > locations
echo '[[true,["reply"]],[false,["nonreply"]],[false,[["reply"]]]]' > traces
echo '{"1":"any","2":"immh","3":"imm3H","4":"imm5","22":"any","109":"any"}' > shapes
"$bin" scan programs locations traces shapes > needs
matches needs 4d262ab77bc5f0ffc23b7aa5daef45bce746450c79d8fa3aca7dfdc76a221e3b
for edit in 'del(.[0])' '.[1][0]=["l1"]' '.[0][1]=["x0"]' '.[0][1]=["s6"]' '.[0][1]=["w3"]'; do
    jq -c "$edit" programs > bad
    reject scan bad locations traces shapes
done

cat > checks <<'JSON'
[[["IT"],[],[]],[["helper"],[],[]],[["reply","helper"],[],[]],
 [["imm3H"],[[0,1,"e1320",["error"]]],[]],
 [["immh"],[[0,1,"e2426",["error"]]],[]],
 [["imm5"],[[0,1,"e2290",["error"]]],[]],
 [["SIMD"],[[0,1,"e1792",["error"]],[0,1,"e32",["helper","AdvSIMDExpandImm",1]]],[]]]
JSON
"$bin" guards checks > actual
test "$(cat actual)" = '["it",null,null,"imm3H","immh","imm5","simd"]'
for edit in 's/e1792/e100/' 's/AdvSIMDExpandImm/invalid/' 's/error/failed/' 's/e32/e33/'; do
    sed "$edit" checks > bad
    reject guards bad
done
cat > rules <<'JSON'
[[["helper"],[],[0]],[["helper"],[],[25]],[["helper"],[],[16,17]],[["helper"],[],[4]],
 [["IT","helper"],[],[0]],[["helper","reply"],[],[]],[["helper"],[[0,0,"e766"]],[12,13]]]
JSON
"$bin" helpers rules > actual
test "$(cat actual)" = '["sve","fp","vmov","direct","it",null,"no15"]'
for edit in 's/e766/e1/' 's/16,17/1,17/' 's/25/26/' 's/25//'; do
    sed "$edit" rules > bad
    reject helpers bad
done

jq -cn '[range(4817)|[(. < 4523 and .%5 != 1),. < 4523]]' > bits
jq -cn '[range(71)|["zDecoder_\(.)",.%7,.,.,["immh","imm3H","imm5","it","simd"][.%5],.%2==1,.]]' > guards
jq -cn '[range(330)|["zDecoder_\(.)",.%7,71+.,.%96,["direct","it","fp","sve","vmov","no15"][.%6],
         .%2==1,.,(if .%12==5 then "e766" elif .%12==11 then "e1442" else "" end)]]' > builtin
plain="$here/InnerPlainRows.lean.in"
guard="$here/InnerGuardedRows.lean.in"
helper="$here/InnerBuiltinRows.lean.in"
coverage="$here/InnerCoverageRows.lean.in"
"$bin" plain bits "$plain" > actual
matches actual 19970a8b512b4c6661abd3125232003f7f603a5ce0fdf2bea912b7a8f3313d57
"$bin" guarded guards "$guard" > actual
matches actual 491af8545f8139cf1424f1e49e232701181d8f3bd70914ec0f82cb9259c0aac3
"$bin" builtin builtin "$helper" > actual
matches actual 202ff013dc1347097d085d2f0d86596769b5bc79118c0d8d10d2e0d1094ea57c
jq '.[0][0]="bad name"' guards >bad
reject guarded bad "$guard"
jq '.[0][3]=4817' builtin >bad
reject builtin bad "$helper"
jq '.[5][7]="e33"' builtin >bad
reject builtin bad "$helper"
jq '.[0]=[true,false]' bits >bad
reject plain bad "$plain"
echo 'Matched the program scan, availability and two ticket tables.'

jq -cn '[range(11235)|["zDecoder_\(.%3909)",.%7,"target"]]' > labels
jq -c '[to_entries[] | .key as $i |
        (if $i<10495 then ["plain",$i] elif $i<10566 then ["guarded",$i-10495]
         elif $i<10896 then ["builtin",$i-10566] else ["replies",$i-10896] end) as [$f,$j] |
        .value[:2]+[(if $f=="plain" then $j%4523 else 4523+($j*43)%294 end),$f,$j,"direct"]]' labels > rows
jq -c '[to_entries[]|.value[2] as $p|[(.key%2==1 or $p%5==1),$p]]' rows > sites
"$bin" coverage rows "$coverage" labels sites bits > actual
matches actual bea3fa97a88fa6d68c3db71e4afafa31734c61e2efd29feace2a0071e80e4184
for edit in 'del(.[-1])' '.[1][0]="other"' '.[0][1]=5' '.[3][2]=4' '.[10495][3]="plain"' \
            '.[10567][4]=0' '.[10896][3]="other"'; do
    jq -c "$edit" rows >bad
    reject coverage bad "$coverage" labels sites bits
done
jq '.[1][0]=false' sites >bad
reject coverage rows "$coverage" labels bad bits
echo 'Matched 11,235 ordered witnesses and rejected altered callers, program order and gates.'
