#!/bin/sh
# Check the generated MOPS packet against the original trial generator.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if test "$#" = 0; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin="$dir/target/debug/mops_trials"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$dir"
cp "$here/fixtures/"*.json .
reject() {
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1 && test ! -s out && test -s err || exit 1
}
digest() {
    shasum -a 256 "$1" | cut -c1-64
}

"$bin" opcodes selectors.json >opcodes
jq -ce --slurpfile rows words.json '. == ($rows[0] | map(.[0:5])) and length == 480' opcodes >/dev/null
"$bin" generate selectors.json words.json >result
# The first 24 bytes give the three stream lengths. Preserve 64-bit JSON
# integers by checking the hash of the entire result before using jq.
test "$(digest result)" = cedc572477f60abe625269a40cb1ae89e5efc4746ad54b003d00d12425080979
tail -c +25 result | head -c 1208576 >inputs.bin
tail -c +1208601 result | head -c 12625600 >states.bin
tail -c +13834201 result | head -c 3519744 >events.bin
test "$(digest inputs.bin)" = 3faa1dd8dc68d9ef82ac6696401007afa15bdb2e66f89277aa42c90c39ce7b88
test "$(digest states.bin)" = fe78b04a74d5b4b97d2be05ec1c582e91f87dde523f1c4295e3fccf1d575cb07
test "$(digest events.bin)" = d35c13930b579188f0335d5c3cf3bc042d1c72f77571d34b8d9a55ab719a6b06
tail -c +17353945 result | jq -e '
    (.trials | length) == 3648 and (.samples | length) == 264 and
    .counts.common.programs == 1536 and .counts.common.events == 101544 and
    .counts.common.exceptions == 400 and .counts.policy_only.exceptions == 2112' >/dev/null
for edit in '.[1]=.[0]' '.[39][1]=4' '.[0][2]=0' '.[0][2]=.[1][2]' '.[1][0]=4' '.[:-1]'; do
    jq -c "$edit" selectors.json >bad.json
    reject opcodes bad.json
done
for edit in '.[0][4]+=1' '.[0][5][0]+=1' '.[384][5][0]+=1' '.[384][5]|=reverse' \
        '.[385][5]+=[1]' '.[479][5][0]+=1' '.[479][3]=0' 'reverse' '.[:-1]'; do
    jq -c "$edit" words.json >bad.json
    reject generate selectors.json bad.json
done
printf '[[0,0],[30,17],[3,18446744073709551615]]' >moves
test "$("$bin" moves moves)" = '[[3531603968],[3531604542],[3533701091,4072669155,4074766307,4076863459]]'
for value in '[[31,0]]' '[[0,-1]]' '[[0,18446744073709551616]]' '[[0,0],[1]]'; do
    printf %s "$value" >bad.json
    reject moves bad.json
done
printf 'abcd' >a
printf 'abZ' >b
test "$("$bin" difference a a)" = '[]'
test "$("$bin" difference a b)" = '[2,"6364","5a"]'
printf 'ab' >b
test "$("$bin" difference a b)" = '[2,"6364",""]'
echo 'Checked 480 MOPS opcodes, 3,648 programs, 19,424 states and 109,992 byte accesses.'
