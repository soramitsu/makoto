#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    checker=$tmp/target/debug/length_selectors
else
    checker=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"

reject() {
    jq -c "$2" "$1" > changed
    if "$checker" "$1" changed > out 2> err || [ -s out ]; then
        echo "accepted $2" >&2
        exit 1
    fi
    grep -qx "invalid decoder selectors" err
}

jq -nc -f "$here/case.jq" > records
"$checker" records records > rows
test "$(jq -cS . rows | shasum -a256 | cut -d' ' -f1)" = d13d229ad26fc19101431cae837c696d434a5177f8d08b2d10fe61ce5b88b92b
jq -c -f "$here/inventory.jq" rows > inventory
"$checker" inventory inventory > tables
jq -e '.[0] == [[0,"zexecute_example",2]] and
       .[1][0][1] == ["VL","unit",[[128,0],[256,1]]] and
       .[3] == [["zdecode_example",0,0,4,19,[["VL",128]]],
                ["zdecode_example",1,1,7,34,[["VL",256]]]] and
       .[4] == [["zdecode_example",0,0,0]] and .[5] == []' tables >/dev/null
reject records '.[0][0][2] = "0128 => {"'
reject records '.[0][0][3] = "assert(false)"'
reject records '.[0][0][9] = "_ => {"'
reject records '.[0][1][1][0][2] = true'
reject records '.[0][2][5] |= sub("VL";"SVL")'
reject records '.[0][2][15] |= sub("128";"129")'
reject records '.[0][2][16] |= sub("case_4";"case_5")'
reject records '.[0][2][20] = "if (zVL) {"'
reject records '.[0][2][21] |= sub("_8";"_9")'
reject records '.[0][2][24] |= sub("_3";"_1")'
reject records '.[0][2][49] |= sub("_1";"_3")'
reject records '.[0][2][55] = "return zu;"'
reject records '.[0][3][34][0][2] = true'
reject records '.[0][6][0] = 2'
reject inventory '.[0][1][1] = 2'
reject inventory '.[1][0] = [true]'
reject inventory '.[2][0][5][1] = ["128"]'
reject inventory '.[2][0][12][0][1] = "zexecute_other"'
reject inventory '.[2][0][15][0][1] = "assert(false)"'
reject inventory '.[2][0][16][0][1] = true'

jq -nc '"__label__ case_1, case_2, case_3, case_4, case_5, case_6, case_7, finish_match_8;" as $h |
        [$h,"case_4: ;","case_5: ;","case_6: ;"] as $parts | [($parts|join("\n")),$parts]' > reduce
"$checker" reduce reduce > reduced
jq -e '.[1] == ["case_5","case_6"] and (.[0]|contains("case_6")|not)' reduced >/dev/null
reject reduce '.[0] += "goto case_5;"'
reject reduce '.[1] |= .[:2]+["call();"]+.[2:]'

echo '["size","esize","zesizze","zesizzeshadowz31",18,3,false,[[0,8,[]]],["=","zesizze",10],1,false,[false],[]]' > history
"$checker" history history > proof
jq -e '.[0] == [false] and .[1].copy == 10 and .[1].writes == [[0,8,[]]]' proof >/dev/null
reject history '.[8][2] = 8'
reject history '.[10] = true'
reject history '.[11][0] = true'
reject history '.[12] = ["unexpected"]'

jq -nc --slurpfile edits "$here/edits.json" '[{
  VL:["128 => _ => ()","== INT64_C(128) zCurrentVL_read( if (have_exception) {  goto end_1; goto case_4; zexecute_f() goto finish_match_3;"],
  joined:["match VL { esize = 16 assert(false)",""],
  gated:["","zConditionPassed(UNIT)"],
  insert:["size > 3 256 => then 128 else 64",""]
},$edits[0]]' > mutations
"$checker" mutations mutations > changes
jq -e 'length == 15 and (.[7][3]|contains("goto finish_match_0;"))' changes >/dev/null
reject mutations '.[0].joined[0] = ""'
echo 'Checked decoder switches, assertion positions, size writes, label pruning and 15 controls.'
