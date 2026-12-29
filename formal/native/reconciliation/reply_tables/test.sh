#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    checker=$tmp/target/debug/reply_tables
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
    grep -qx "invalid reply programs" err
}

jq -nc -f "$here/masks.jq" > masks
"$checker" masks masks > report
jq -e '.cases == {"pair":23360,"undefined":1216,"assertion":8192} and
       .digest == "a95fd32d7a2a6f50260d83a7e174b90ce49cd968278d86083ecde17effd2f0e2" and
       .source_steps == 163748 and .c_steps == 205100' report >/dev/null
jq -nc -f "$here/banks.jq" > banks
"$checker" banks banks > tables
jq -e '.[0]==.[1] and (.[0].shifts|length)==128 and .[0].constraints==[0,0,0,0,0] and
       (.[0].constants|length)==18 and .[0].rounding==[0,0,0,0] and (.[0].vfp|length)==768' tables >/dev/null
for i in 0 1 2 3 4 5 6 7; do
    case "$i" in 6|7) file=masks ;; *) file=banks ;; esac
    jq -c --argjson i "$i" '[$i,.[if $i<=3 or $i==7 then 1 else 0 end]]' "$file" > probe
    test "$("$checker" probe probe)" = true
done
reject masks 'walk(if type=="string" and .=="ROR" then "LSL" else . end)'
reject masks 'walk(if type=="string" and .=="have_exception" then "lost" else . end)'
reject masks 'walk(if type=="string" and .=="current_exception" then "wrong" else . end)'
reject masks '.[1][0][2][-1][1] = 0'
reject masks '.[0][0][2][1][2][0][1][1] = "unknown"'
reject masks '.[0][0][2][6][2] = ["var","r"]'
reject masks '.[1][0][2][0][2][2][2] = ["var","false"]'
reject banks '.[1][0][2][0][1][2][2][1] = ["lit","31"]'
reject banks '.[1][0][2][0][1][2][2][0][1] = "zSRType_OTHER"'
reject banks '.[1][1][2][0][1][1] = "zConstraint_UNKNOWN"'
reject banks '.[0][6][2][0][1] = ["lit","0b0"]'
reject banks '.[0][5][2][0][1][2][0] = ["slice",["var","data"],["lit","24"],["lit","23"]]'
reject banks '.[0][0][2][0][1] = ["var","uninitialized"]'

jq -nc '[["DecodeImmShift","return((shift_t, shift_n))",false],
         ["DecodeBitMasks","throw(Error_Undefined())",false],
         ["DecodeBitMasks","&((&tmp)->ztup1)",true],
         ["FPSCR_read__1",("r.bits[7] = b;" * 5),false]]' > prepare
"$checker" prepare prepare > adapted
jq -e '.==["return(pairResult(shift_t, shift_n))","raiseUndefined()","&secondOuttmp",
           ("r = storeBits(r, 7, 7, b);" * 5)]' adapted >/dev/null
reject prepare '.[0][1] += "storeBits"'
reject prepare '.[1][1] += "raiseUndefined"'
reject prepare '.[3][1] = "r.bits[7] = b;"'
jq -nc --slurpfile cfg "$here/programs.json" '[
   {FPOne:"Ones(E - 1)",VFPExpandImm:"[imm8[7]]",DecodeBitMasks:"ROR(welem, r)"},
   {DecodeImmShift:"zSRType_RRX INT64_C(32)",FPDecodeRounding:"zFPRounding_POSINF",
    undefined_Constraint:"zConstraint_NONE",DecodeBitMasks:"have_exception = true"},
   $cfg[0].controls]' > mutations
"$checker" mutations mutations > changed
jq -e 'length==8 and .[6]=="ROR(welem, 0)" and .[7]=="have_exception = false"' changed >/dev/null
reject mutations '.[0].FPOne = ""'
echo 'Checked both helper banks, eight probes, and three results for each of 32,768 mask inputs.'
