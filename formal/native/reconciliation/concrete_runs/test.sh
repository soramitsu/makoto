#!/bin/sh
# Synthetic complement with two banks, all four outcomes and quoted CSV.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/concrete_runs
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P)/$(basename "$1")
fi
cd "$tmp"
reject() {
    if "$bin" "$@" >out 2>err || [ -s out ]; then echo "accepted $*" >&2; exit 1; fi
    grep -q 'invalid supplemental execution' err
}
hash() { shasum -a 256 "$1" | cut -d' ' -f1; }

set -- options --packet p --arm a --effects e --joint j --replay 'replay folder'
"$bin" "$@" --archive 'saved run' >opts
test "$(jq -r .archive opts)" = 'saved run'
reject "$@"
reject "$@" --out result --archive saved
reject "$@" --archive saved --arm duplicate
reject "$@" --out dir --build obj --switch tools --gmp g
"$bin" "$@" --out new --build obj --switch tools --gmp g --z3 solver >opts
reject prepare . opts

mkdir data
awk 'BEGIN {
    print "extra,generated_c_function,family_packet" > "rows"
    print "\"z\nx\",zother,projection only" > "rows"
    printf "{" > "programs"
    for (i=482;i>=0;i--) {
        printf "\"a,\"\"x\"\"\",zexecute_zz%04d,%s\n",i,(i<64?"count":"family") > "rows"
        if (i>=64) printf "%s\"zexecute_zz%04d\":[]",(i==482?"":","),i > "programs"
    }
    print "}" > "programs"
    split("-1 1 6 7",tags)
    split("ok Error_ExceptionTaken Error_Undefined Error_Unpredictable",answers)
    for (i=0;i<966;i++) {
        for (j=0;j<2;j++) printf "%d %d execute_z%04d 1 bank %d end %s other status 0\n",i%483,j,i%483,i%7,tags[1+i%4] > "data/direct.log"
        print i,i+1,i%5,0,1,answers[1+i%4] > "data/independent.txt"
        print i,0 > "data/c-memory.txt"
    }
}'
"$bin" select rows programs >keys.json
jq -e 'length==483 and .[0]=="zexecute_zz0000" and .[482]=="zexecute_zz0482"' keys.json >/dev/null
sed 's/zz0482/zz0481/' rows >bad
reject select bad programs
sed 's/zz0063,count/zz0063,family/' rows >bad
reject select bad programs
jq 'del(.zexecute_zz0064)' programs >bad
reject select rows bad
jq '.zexecute_zz0000=[]' programs >bad
reject select rows bad
for edit in '1s/execute_/other_/' '2s/bank/changed/' '967s/status 0/status 1/' '1932d'; do
    sed "$edit" data/direct.log >bad
    reject inventory keys.json bad data/independent.txt
done
for edit in '1s/0 1/0 0/' '4s/Error_Unpredictable/ok/' '484s/^483/0/' '966d'; do
    sed "$edit" data/independent.txt >bad
    reject inventory keys.json data/direct.log bad
done
printf driver >driver.c
echo seeds >seeds.txt
printf plugin >plugin.ml
printf bank >bank
printf cases >data/cases.bin
printf calls >data/calls.sail
echo '{"calls":966,"rejected":{"vector-length.sail":1}}' >abi.json
echo '{"accessed":0,"written":0}' >memory.json
echo changed >data/sail-memory.txt
reject report .
cp data/c-memory.txt data/sail-memory.txt
"$bin" report . >result
cmp result data/report.json
test "$(hash data/inventory.json)" = 6f25d07dd188156d006951adf6f43aff87cdf859af0c4b8a6db38f61a65624a0
test "$(hash result)" = 39f641175edd68eface16bd12b4e1ea0b89bc28c02fc61a0e057f933ac24844d
rm data/report.json data/inventory.json
# The fixture report differs from the issued report.
reject finish . opts
echo 'Matched 483 targets, 966 verdicts, four outcomes and the supplement report.'
