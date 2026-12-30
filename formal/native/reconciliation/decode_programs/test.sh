#!/bin/sh
# Golden hashes use the original guarded path reader and Lean printer.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/decode_programs
else
    bin=$1
fi
cd "$tmp"
reject() {
    if "$bin" "$@" > out 2> err || [ -s out ]; then
        echo "unexpected acceptance of $*" >&2
        exit 1
    fi
    grep -q 'invalid decoder' err
}
matches() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}
matches "$here/targets.json" 31f000393143f8cc9b05f3cc20da206d3c9eaedf105c4ae0c12c450f9c575f49
# Both masks accept word 34. The fallback extracts a full 32-bit field.
echo '[[[12,34],[24,4294967295]],[[[69,15,2,[[0,4],[5,19]]]],[[3,0,0,[[0,32]]]]]]' > masks
echo '[[12,34,69,[[0,4],[5,19]],[2,1]],[24,4294967295,3,[[0,32]],[4294967295]]]' > selected
"$bin" select masks > result
cmp result selected
for edit in 'del(.[1][1])' '.[0][1][1]=4294967296' '.[1][0][0][3][1]=[5,28]' '.[1][0][0][3][1]=[0,0]'; do
    jq "$edit" masks > changed
    reject select changed
done

# Four branches exercise both signs, repeated conditions and repeated paths.
branch=$here/branch.json
"$bin" collect "$branch" > expected
matches expected 0c054b3efcc1d2fcdcfb59547f1a66f50102385ec13febf3665a9beca2b6e831

# Interleaved visits use distinct arities. The declarations sort by tag,
# each side deduplicates locally and the original request order survives.
jq '.[1]+=[3] | .[2] |= [ .[] | ., (.[2]=3 | .[3]+=[8]) ]' "$branch" > mixed
"$bin" collect mixed > grouped
jq -c '.[0] |= [(.[0] | .[0]=3 | .[1]=3), .[0]] |
       .[1] |= [ .[] | ., (.[2]=3 | .[3]+=[8]) ]' expected > sorted
cmp grouped sorted
jq '.[2][-1][3]+=[7]' mixed > changed
reject collect changed
jq '[.[0],.[2][0][4]]' "$branch" > single
"$bin" formula single > result
matches result 6200f213d576d4afcb9fdc3df8f55869f45bef4b65722d7c4319e3efdd57702c
jq '.[0]' expected > programs
"$bin" render programs > modules
matches modules 06f39acc399a847ebc70dbceab78d0c47fa41a344c5cc76e3d1cf017836237c7
test "$("$bin" verify expected)" = true
for edit in '.[0]+=["absent"]' '.[0]+=[.[0][0]]' '.[1]+=[42]' '.[1]=[]' \
    '.[2][0][4][0]="missing"' '.[2][0][4][3][1]=4' '.[2][0][5][3][0]=3' \
    '.[2][0][5][2][1]=["lit",8]' '.[2][0][3]+=[1]'; do
    jq "$edit" "$branch" > changed
    reject collect changed
done

# Nine unsorted tags cross the block boundary. Check all arithmetic
# operators, missing and competing matches, and output equality.
terms=$here/terms.json
test "$("$bin" verify "$terms")" = true
jq '.[0]' "$terms" > programs
"$bin" render programs > modules
matches modules d19554ae442783fb203ae8edfd871280b42fffb721dfe5a97fe40b85c47d3dc0
for side in 2 3; do
    for edit in '.=[]' '.+=.'; do
        jq ".[0][1][$side] |= ($edit)" "$terms" > changed
        reject verify changed
        grep -q 'ambiguous' err
    done
    for edit in '.[0][1]=4' '.[0][2][0]=["lit",0]'; do
        jq ".[0][1][$side] |= ($edit)" "$terms" > changed
        reject verify changed
        grep -q 'shadowed' err
    done
done
for edit in '.[0][1][1]=1' '.[1][1][2]=1' '.[0][1][2][0][2][0]=["arg",2]' \
    '.[0][1][2][0][2][0]=["div",["lit",1],["lit",0]]' \
    '.[0][1][2][0][2][0]=["<<",["lit",1],["lit",256]]' \
    '.[0][1][2][0][2][0]=["-",["lit",0],["lit",1]]' \
    '.[0][1][2][0][2][0]=["high",["lit",0]]'; do
    jq "$edit" "$terms" > changed
    reject verify changed
done
max=115792089237316195423570985008687907853269984665640564039457584007913129639935
printf '["lit",%s]' "$max" > term
test "$("$bin" term term)" = "$max"
for edit in '["lit","#eval 1"]' '["lit",true]' '["lit",-1]' '["lit",1.5]' \
    '["lit",115792089237316195423570985008687907853269984665640564039457584007913129639936]' \
    '["bad",["arg",0],["arg",1]]' '["+",["arg",0]]'; do
    echo "$edit" > changed
    reject term changed
done
echo "Matched ordered masks, four paired branches and nine decoder definitions. Rejected 36 edits."

# Compare both edited definitions, not just the rejection label. The
# repeated text and deliberately insensitive calls test first-match order.
matches "$here/edits.json" 60f54c6ebe1f1da2d60878089c918e46ee034504b321c68fd802bf8c3b77e8a9
jq -s '[.[0],.[1]] + .[2]' "$here/edits.json" "$here/targets.json" "$here/controls.json" > controls
"$bin" controls controls > result
matches result c1c024c097461f32468cafa48a19dc75d5bd30d8d104c4ee6c441bfbb5cf9ec7
for edit in 'del(.[0][0])' '.[0][1][5]=.[0][0][5]' '.[0][0][3]="missing"' \
    '.[0][0][4]=.[0][0][3]' '.[0][0][2]=2' '.[0][0][0]="invalid"' \
    '.[0][11][6]=[5,9876]' '.[0][0][6]=[0,0]' '.[2]=[]' \
    '.[3]=[]' '.[4]=[]' '.[5]=[]'; do
    jq "$edit" controls > changed
    reject controls changed
done
echo "Matched the 22 mutation requests and rejected 12 changes to their inputs."

# Two small source definitions in the original grammars. Cover branch
# polarity, sign extension, finite-set constraints, pattern matching and
# the ordered statement visits used by the scratch audit.
matches "$here/enums.json" 3c91f11a9ea936548a28ec614486d318f44fd288f98e16c380b2a8ddfd2b61b0
jq -s '[.[0],0,.[1]]' "$here/enums.json" "$here/paths.json" > paths
"$bin" paths paths > result
matches result fe4c06c9393ba2cacdcbab935f67518f9fa3bb9083f461dde705fc9a1cd479fb
for edit in '.[2][0][1][0]="wrong_symbol"' '.[2][0][3][0]=15' \
    '.[2][0][1][2][5][1][2][1][2]=["lit","1"]' \
    '.[2][0][1][2][5][1][2][1][2]=["lit","64"]' \
    '.[2][0][1][2][5][1][2][3]=["var","false"]' \
    '.[2][0][1][2][1]=["jump",0]' '.[2][0][1][2][1]=["jump",99]' \
    '.[2][0][1][2][0]=["declare","result","bool"] | .[2][0][1][2][8][2]=["lit","2"]' \
    'del(.[2][0][1][2][-1])' 'del(.[2][0][2][0])' '.[2][0][1][1][0]="zn"' \
    'del(.[2][1][0][2][1][2][1]) | .[2][1][0][2][1][2][0][0][0]="bitzero"' '.[2][1][0][2][0][2][1][2][1][1][1]="2"'; do
    jq "$edit" paths > changed
    reject paths changed
done
jq '.[2]=[.[2][0]] | .[2][0][0]=null' paths > trace
"$bin" paths trace > result
echo '[["execute_aarch64_instrs_branch_conditional_cond",[2,18446744073709551612],[0,1,4,5,6,7,8,9]]]' > wanted
cmp result wanted
jq '.[2][0][1][2][5][1][2][1]=["var","zghz1"]' trace > fault
reject paths fault
jq '.[2][0][0]="probe"' fault > probe
test "$("$bin" paths probe)" = '[[null,[],[0,1,4,5]]]'

# Exercise the two restricted primitives in isolation. The production
# host can enable them only inside the authenticated no-fold control.
jq -s '[.[0],1,.[1]]' "$here/enums.json" "$here/primitives.json" > primitives
"$bin" paths primitives > result
matches result 50f614c9f17901c4c941a6c0995f5741bde134a0a0a9a1f513d18722fe67c99b
for edit in '.[1]=0 | .[2]=[.[2][0]]' '.[1]=0 | .[2]=[.[2][1]]' \
    '.[2][0][1][2][1][1][2][1]=["lit","13"]' '.[2][0][1][2][1][1][2][1]=["var","x"]' \
    '.[2][1][1][2][0][1][2][0][2][0]=["var","other"]'; do
    jq "$edit" primitives > changed
    reject paths changed
done
echo "Matched five paired paths and the scratch trace. Rejected 19 changes and retained the failing access."
