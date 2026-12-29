#!/bin/sh
# Read synthetic scattered clauses and compare with independent reference hashes.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/dispatch_clauses
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi

expect() {
    hash=$1
    shift
    "$bin" "$@" >out
    if command -v sha256sum >/dev/null; then actual=$(sha256sum out | cut -c1-64)
    else actual=$(shasum -a 256 out | cut -c1-64)
    fi
    test "$actual" = "$hash"
}

reject() {
    if "$bin" "$@" >out 2>err; then exit 1; fi
    test ! -s out
    test "$(cat err)" = 'invalid scattered Sail decoder'
}

cd "$dir"
cp "$here/fixtures/"* .
printf '%s' '[bitone, _, bitzero, bitone]' >pat
test "$("$bin" pattern 4 pat)" = '[[3,1,1],[0,2,1]]'
reject pattern 3 pat
printf '%s' '0b1001' >pat
test "$("$bin" pattern 4 pat)" = '[[0,0,9]]'
printf '%s' '0b10.1' >pat
reject pattern 4 pat
printf '%s' '0xA @ _ @ 0b1 @ (_ : bits(4))' >pat
test "$("$bin" selector pat)" = '[[28,4,10],[4,1,1]]'
printf '%s' '0x1234567 @ _ @ 0b1 @ (_ : bits(4))' >pat
reject selector pat

expect 9f13d5879344352d7ec5d0b3cd17b877786058de3c75b4ca626e404937cadd16 declarations decode_start.sail decode_end.sail
expect 4cf2aa5a4e2ca9f5151c1f0a4bbdd0c2f86820a0d51bdd668871be5fb0f87c5d group T16 src/instrs32.sail instrs32.sail
printf '%s' "$(sed '1,2d' instrs32.sail)" >clause
expect 315698758f6d02dbe21bfc57e55507b525b3d4f2b2d7b1b6daf0a223de2529d4 clause src/f.sail clause
for change in 's/SEE = 1/SEE = 2/' 's/ | / \& /' 's/ConstrainedUnpredictable/Undefined/' \
              's/let y/let x/' 's/let y/let SEE/' 's/(y, x)/(x, x)/' 's/6, 2/15, 2/' \
              's/!= 0b0/== 0b0/' 's/\[7\]/[16]/'; do
    sed "$change" clause >wrong
    reject clause src/f.sail wrong
done
for change in 's/=> __DecodeA64_b/=> __DecodeA64_a/' 's/0b0 @ (/0b10 @ (/' \
              's/throw (Error_Undefined/throw (Error_See/' 's/end __DecodeT16/end __DecodeX/'; do
    sed "$change" decode_end.sail >wrong
    reject declarations decode_start.sail wrong
done
sed 's/bits(16)/bits(32)/' decode_start.sail >wrong
reject declarations wrong decode_end.sail

# Three hand-written rows exercise field order, exceptions and both guards.
# Fill the other 3,936 tags with distinct literal handlers.
i=4
while [ "$i" -le 3939 ]; do
    printf 'function clause __DecodeA64_a ((pc, (0b11111111111111111111111111111111 as __opcode)) if SEE < %d) = {\n    SEE = %d;\n    decode_test_%d()\n}\n' "$i" "$i" "$i"
    i=$((i+1))
done >instrs64_sme.sail
set -- names.json decode_start.sail instrs32.sail instrs64.sail instrs64_sve.sail instrs64_sme.sail decode_end.sail
expect 22b095ad7b05ec378d614f85ab55c3ffe9ce852795de4db593dbad69efc78ab0 read "$@"
cp instrs64_sme.sail original
for change in 's/test_4()/test_5()/' 's/SEE < 4)/SEE < 3)/;s/SEE = 4;/SEE = 3;/' \
              's/SEE < 4)/SEE < 0)/;s/SEE = 4;/SEE = 0;/' '1,4d'; do
    sed "$change" original >instrs64_sme.sail
    reject read "$@"
done
mv original instrs64_sme.sail
sed 's/instrs64_sve.sail/extra.sail/' names.json >wrong
mv wrong names.json
reject read "$@"
echo 'Verified decoder declarations, selectors, exception predicates and 3,939 clauses.'
