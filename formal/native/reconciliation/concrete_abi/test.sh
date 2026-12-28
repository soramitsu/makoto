#!/bin/sh
# Compare with the archived independent generator on synthetic inputs.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if test "$#" = 0; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin="$work/target/debug/concrete_abi"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
f=$here/fixtures
cd "$work"
reject() {
    if "$bin" "$@" >out 2>err || [ -s out ]; then
        echo "accepted changed ABI $*" >&2
        exit 1
    fi
    grep -q 'invalid execution ABI' err
}
for mode in projection supplement; do
    "$bin" "$mode" "$f/rows.json" > requests
    test "$(shasum -a 256 requests | cut -d' ' -f1)" = 486feb2b1b9f848259bbac978e71d437134e38235fff700a4511b3ec16c9672b
done
for change in '.[0][0]="zexecute_wrong"' '.[0][1].finite.neg=[]' 'del(.[0][1].finite.neg)' \
    '.[0][1].parameters+=[["d4","z","bits(1)","sail_int"]]' '.[3][1].parameters=[]' \
    '.[7][1].finite.VL=[128]' '.[0][2]=[["call"]]' \
    '.[0][1].parameters=[range(33) | [tostring,tostring,"unit","unit"]]'; do
    jq -c "$change" "$f/rows.json" > bad
    reject projection bad
done
sed 's/-9223372036854775808/-9223372036854775809/g' "$f/rows.json" > bad
reject projection bad
echo "Matched both request streams for 22 signatures and rejected nine changes."
test "$("$bin" widths "$f/widths.json" "$f/types.sail")" = '[[64],[null,4,64,61],[64],[null,2],[1,null],[null]]'
for change in 's/27\.\.26/27..28/' 's/27\.\.26/32..26/' 's/27\.\.26/27..26, QC:2..2/' \
    's/QC : 27/QC9 : 27/' 's/27\.\.26/27..26x/' 's/bits(32)/bits(33)/' \
    's/bitfield/badfield/' 's/bitfield/ bitfield/' 's/QC : 27/ABCQC : 27/' 's/27\.\.26/27 ..26/'; do
    sed "$change" "$f/types.sail" > bad
    reject widths "$f/widths.json" bad
done
cat "$f/types.sail" "$f/types.sail" >bad
reject widths "$f/widths.json" bad
for change in 's/bits(61)/bits(65)/' 's/bits(61)/bits(0)/' 's/bits(61)/bits(N)/' \
    's/bits(61)/Word2/' 's/bits(61))/bits(61)/' 's/-> bits(64)/-> /' \
    's/-> bits(64)/-> int -> int/' 's/bits(61)/bits(6. 1)/'; do
    sed "$change" "$f/widths.json" > bad
    reject widths bad "$f/types.sail"
done
for call in '["bad",["fbits"]]' '["zB",["unit","unit","unit","unit","fbits"]]' \
    '["zMk_Word",["unit","fbits"]]' '["z_update_FPSCR_Type_QC",["uint64_t"]]' \
    '["zUnknown",["uint64_t"]]'; do
    jq -c --argjson call "$call" '.[0]=[$call]' "$f/widths.json" >bad
    reject widths bad "$f/types.sail"
done
echo 'Matched fixed input widths, including the setter and constructor. Rejected 24 changes.'
