#!/bin/sh
# Use short source fragments and synthetic observations. The full Z3
# observations require the authenticated retail archive and C snapshot.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/memory_challenges
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
fixture=$here/fixtures
rows=$fixture/rows.json
sources=$fixture/sources.json
observed=$fixture/transcript.json

reject() {
    reason=$1
    shift
    code=0
    "$bin" "$@" >out 2>err || code=$?
    test "$code" = 1
    test ! -s out
    test "$(cat err)" = "$reason"
}
mutate() {
    sed "$1" "$observed" >changed
    if cmp -s "$observed" changed; then echo "missing mutation $1" >&2; exit 1; fi
    reject "$2" check "$rows" changed
}
verify() {
    test "$(shasum -a 256 "$1" | cut -c1-64)" = "$2"
}

"$bin" options --sail='src/a b' --guards --snapshot x --archive bundle >out
test "$(cat out)" = '["bundle","src/a b","x"]'
reject '' options --archive bundle --snapshot x --sail file
reject '' options --guards --archive bundle --sail file
reject '' options --guards --sail file --archive --snapshot x
reject '' options --guards --archive dir --sail file --snapshot x --extra

"$bin" plan "$rows" "$sources" >plan
verify plan 9364b2bf944aa61a2a79de225f26cda14719f60089fbe4c0cbe60f154b4fa6d3
"$bin" check "$rows" "$observed" >result
verify result 36c029d10fd61ecf232b912d71c163ecb307cf388cd33529b9966b1997ae0099

sed 's/1,2,1,0,0/1,1,1,0,0/' "$rows" >bad
reject '' plan bad "$sources"
sed 's/32,1,0,5,9/32,0,0,5,9/' "$rows" >bad
reject '' plan bad "$sources"
sed 's/31,0,8,1/31,0,0,1/' "$rows" >bad
reject '' plan bad "$sources"
sed 's/full_data = data2 @ data1/gone/' "$sources" >bad
reject 'bad mutation full_data = data2 @ data1' plan "$rows" bad
sed 's/sail_zeros(n)/sail_zeros(n) sail_zeros(n)/' "$sources" >bad
reject 'bad mutation sail_zeros(n)' plan "$rows" bad

printf '[]' >bad
reject 'wrong mutation census' check "$rows" bad
mutate 's/64,139,31,0,0/64,139,30,0,0/' ''
mutate 's/"changed0"/"original0"/' 'ineffective mutation repeatAddress'
mutate 's/"changed1",1/"changed1",2/' 'ineffective mutation reverseLittle'
mutate 's/"changed2",1,{"request":1}/"changed2",1,{"request":2}/' 'ineffective mutation reverseBig'
mutate 's/"changed3"/"original3"/' 'ineffective mutation badWriteback'
mutate 's/"changed4"/"original4"/' 'ineffective mutation swappedDest'
mutate 's/"changed5"/"original5"/' 'ineffective mutation lostOffset'
mutate 's/symbolic difference in branch//' 'mutation survived: guard'
mutate 's/wrong single address/other/' 'wrong rejection byteLoopAddress: other'
mutate 's/\[\[1\],\[2\]\]/[[1],[1]]/' 'mutation survived: pairFlag'
mutate 's/wrong UXTX displacement//' 'mutation survived: uxLength'
mutate 's/wrong zero extension helper/error/' 'wrong rejection wrongZeros: error'
echo 'Matched six coordinated Lean controls and 16 one-sided checks. Rejected 22 invalid inputs.'
