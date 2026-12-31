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

# Each digest is from the independent generator, including the NUL between
# the decoded helper names and the instrumented C program.
model=$f/model.c
sail=$f/model.sail
rows=$f/trace.json
template=$here/../concrete_trace.c
matches() {
    digest=$1
    shift
    "$bin" "$@" >actual
    test "$(shasum -a 256 actual | cut -d' ' -f1)" = "$digest"
}
matches 74eead79d0ef5c1e4244dcf19e23d6be87884350ff1ad144ad9daf7a5ab586f9 schema "$model" "$sail"
matches 7f20e7c923966a9fda33889cf7b8fe579eeb08965870b7505da76271997107f3 bank-schema "$model" "$sail"
matches 920803810b70e039567d53f47f302dc0b2dc3071f37eb69da761739fa8b79765 direct "$model" "$sail" "$rows" "$template"
matches ea34d025769140e3bb7d0b05f6c8532bb9faccd8a7adab3108f631f22695f279 direct-fpsr "$model" "$sail" "$rows" "$template"
matches 7cde20d944f12ad7af5640fad0fac0b6e1d889c73451dcf7df8dd2552dea2695 observer "$model" "$sail" "$rows" "$template"
for mode in direct observer; do
    for change in 's/zR1;/zR2x;/' 's/zdepth;/zmissing;/' 's/zClosed/Closed/' \
        's/unit zexecute_Skip/unit zno/'; do
        sed "$change" "$model" >bad
        reject "$mode" bad "$sail" "$rows" "$template"
    done
    for change in 's/type Word/type Other/' 's/bits(5)/bits(65)/' 's/register R1/register R2/'; do
        sed "$change" "$sail" >bad
        reject "$mode" "$model" bad "$rows" "$template"
    done
    for width in 'bits(65)' 'bits(0)' "bits('n)"; do
        jq --arg w "$width" '.[0][1].parameters[3][2]=$w' "$rows" >bad
        reject "$mode" "$model" "$sail" bad "$template"
    done
    jq '.[0][1].parameters[0][0]="m"' "$rows" >bad
    reject "$mode" "$model" "$sail" bad "$template"
done
for change in 's/zCode(zc)/zc/' 's/zCode(zc)/zCode(zCode(zc))/' 's/[*]zanswer/zanswer/' \
    's/void zPair/unit zPair/' 's/zPair(&pair/zOther(\&pair/'; do
    sed "$change" "$model" >bad
    reject observer bad "$sail" "$rows" "$template"
done
for change in 's/val Pair/val Other/' 's/bits(4) -> bits(4)/bits(4) -> bits(65)/' \
    "s/bits('n), bits(4)/bits('n), bits(0)/"; do
    sed "$change" "$sail" >bad
    reject observer "$model" bad "$rows" "$template"
done
cp "$sail" bad
echo 'val Code : bits(4) -> bits(3)' >>bad
reject schema "$model" bad
cat "$template" "$template" >bad
reject observer "$model" "$sail" "$rows" bad
echo 'Matched both schemas and three generated programs. Rejected 30 paired changes and two additional ambiguities.'
