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

# Compare every hand-off using digests from the previous readers.
jq -cn -f "$here/availability.jq" > inputs
for field in programs locations traces labels sites events; do
    jq -c ".$field" inputs > "$field"
done
jq -r .source inputs > paths
echo 'def shape22 : Shape := ⟨.any, fun e allowed => test' > scalar
"$bin" shapes scalar > guards
test "$(cat guards)" = '{"22":"any"}'
jq -cn '[range(26)|"helper_\(.)"]+["helper_0"]' > rules
jq -r 'to_entries[]|select(.key<26)|"def rule\(.key) : Rule := \(.value)"' rules > source
"$bin" rules rules source > count
test "$(cat count)" = 26
"$bin" events events paths > count
test "$(cat count)" = 35
"$bin" scan programs locations traces guards > scan
jq -sc '.' scan labels sites > first
"$bin" split first > available
matches available e679035b1f6682e8b5da83e5381734caab09bebfa59d2ead2b4fd4688d4bd6c4
jq -c --slurpfile a available '[$a[0][2],.labels,.sites,.events,[],[],[],.headers]' inputs > second
"$bin" resolve-guards second paths > guarded
matches guarded ff7759454841bb71d9639d5ef03ca090d49e9d208aed5c9249e5eeabdfa1cfc7
jq -c --slurpfile a guarded '[$a[0][1],.labels,.sites,.events,.programs,[],[],.calls]' inputs > third
"$bin" resolve-helpers third paths > builtin
matches builtin 12a2fd0f72f4efac54b869c90c8656cf7ba77d3581528d5c25b899c43c3719d5
jq -c --slurpfile a builtin '[$a[0][1],.labels,.sites,.events,.programs,.locations,.traces,[]]' inputs > fourth
"$bin" resolve-replies fourth paths > replies
jq -jc '.[0]' replies > selected
matches selected 79a7f63883b659c4ed6c9dd0dea5b11cdb06cffeafff7785dc55257352ff31e3
"$bin" reply selected "$here/InnerReplyRows.lean.in" > actual
matches actual cb0696efea5e7910aaf6fe6454f9272d72f56f7d250b5c03cbd3be8213abb2ac
jq -sc '[.[0],.[1],.[2][1],.[3][0],.[4][0],.[5]]' labels sites available guarded builtin selected > pages
"$bin" partition pages > partition
matches partition 73ae7d1b3bad5f08918bfe9f73c1d390383e5715cdd9673c86eadc55a87ac059
jq -c '.[0]' available > bits
"$bin" coverage partition "$coverage" labels sites bits > actual
matches actual 0d5e131f5784f87cc38e48c809e5490f7c19b3ae718f7c06dc2212253cd6aacb

cat > oracles <<'LEAN'
def e13 : Expr := .oracle "first_bitmasks" 5 e0 e1 e5 e5 e5
def e15 : Expr := .oracle "carry" 0 e5 e5 e5 e5 e5
def e16 : Expr := .oracle "first_a32_carry" 2 e35 e11 e5 e5 e5
def e17 : Expr := .oracle "second_t32_carry" 2 e9 e1 e5 e5 e5
def e18 : Expr := .oracle "first_shift_tuple" 2 e13 e4 e5 e5 e5
def e19 : Expr := .oracle "rounding" 1 e2 e5 e5 e5 e5
def e20 : Expr := .oracle "round_mode" 1 e6 e5 e5 e5 e5
def e21 : Expr := .oracle "zUnpredictable_WBOVERLAPST" 0 e5 e5 e5 e5 e5
def e22 : Expr := .oracle "fpcr" 0 e5 e5 e5 e5 e5
def e23 : Expr := .oracle "fpscr" 0 e5 e5 e5 e5 e5
def e24 : Expr := .oracle "vfp_imm" 2 e17 e30 e5 e5 e5
def e25 : Expr := .oracle "vfp_imm" 2 e14 e38 e5 e5 e5
def e26 : Expr := .oracle "vfp_imm" 2 e15 e6 e5 e5 e5
def e137 : Expr := .oracle "half" 2 e111 e2 e5 e5 e5
def e138 : Expr := .oracle "one" 2 e111 e3 e5 e5 e5
def e139 : Expr := .oracle "two" 2 e111 e7 e5 e5 e5
def e523 : Expr := .oracle "first_bitmasks" 5 e111 e2 e5 e5 e5
def e569 : Expr := .oracle "first_bitmasks" 5 e111 e2 e5 e5 e5
def e570 : Expr := .oracle "second_bitmasks" 5 e111 e2 e5 e5 e5
LEAN
requests="$here/InnerReplyRequests.lean.in"
"$bin" library oracles "$requests" > actual
matches actual e6e42d1adf91376a5924281ed360b3330d5ecafab7eb1889a66863e076f8a3c7
for edit in 's/e15 : Expr := .oracle "carry" 0/e15 : Expr := .oracle "carry" 4/' \
            's/imm" 2 e14 e38/imm" 2 e14 e37/' 's/"fpcr"/"unknown"/' \
            '/^def e523 /d' 's/e35 e11/e35/' 's/def e21/opaque e21/'; do
    sed "$edit" oracles > bad
    reject library bad "$requests"
done
sed 's/def rule25/def rule7/' source > bad
reject rules rules bad
for edit in 's/Undefined/Other/' 's/32,.helper/33,.helper/' 's/,e5,"assert"/,e6,"assert"/' \
            's/def chunk32/def chunk0/'; do
    sed "$edit" paths > bad
    reject events events bad
done
jq -c '.[2][0][0]=false' first > bad
reject split bad
jq -c '.[7][32][2]=0' second > bad
reject resolve-guards bad paths
jq -c '.[7][32][1][315]=0' third > bad
reject resolve-helpers bad paths
for edit in '.[0][0][4]=[]' '.[0][0][0]="missing"' '.[0][0][3]=2' \
            '.[2][-1][0]=false' '.[4][4526]=[[],["w0"]]' '.[5][1][2]=142' \
            '.[6][1][1]=["reply"]' '.[3][34][1][1]=320' 'del(.[0][-1])'; do
    jq -c "$edit" fourth > bad
    reject resolve-replies bad paths
done
for edit in '.[2][1]=.[2][0]' 'del(.[4][-1])' '.[3][0][1]=0' '.[5][0][3]=5' \
            '.[4][1][4]="sve"'; do
    jq -c "$edit" pages > bad
    reject partition bad
done
echo 'Matched 339 reply tickets, all four availability tables and 11,235 ordered choices.'
