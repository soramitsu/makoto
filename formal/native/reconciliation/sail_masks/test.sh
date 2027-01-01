#!/bin/sh
# Table order, guarded patterns and field coverage without an Arm checkout.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    bin=$work/sail_masks
    sh "$here/../../toolchain.sh" "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here" "$bin" >&2
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
refuse() {
    status=0
    "$bin" "$@" >partial 2>error || status=$?
    test "$status" = 1 && test ! -s partial && test -s error || exit 1
}
cd "$work"

# Two fixed bits followed by a field. Every subsequent pattern is a
# literal. Only the 661st clause has a second predicate.
awk 'BEGIN {
    bits = "[bitone, bitzero"
    for (j = 0; j < 30; ++j) bits = bits ", _"
    for (i = 1; i <= 1036; ++i) {
        pattern = i == 1 ? bits "]" : "0b00000000000000000000000000000001"
        guard = i == 661 ? "special & " : ""
        printf "function clause __DecodeA64_Test ((pc, (%s as __opcode)) if %sSEE < %d) = {\n",pattern,guard,i
        printf "    SEE = %d;\n",i
        if (i == 1) print "    let arg = Slice(__opcode, 0, 30);"
        printf "    decode_case%d(%s)\n}\n",i,(i == 1 ? "arg" : "")
    }
}' >sample
"$bin" table sample >table
jq -e 'length==1036 and .[0]==[3221225472,2147483648,1,[["arg","0","30"]],["case1"]]
    and .[660]==[4294967295,1,661,[],["case661"]] and .[-1][2]==1036' table >/dev/null
for change in '1d' '1s/bitone, //' '2s/SEE = 1/SEE = 2/' 's/special & //' 's/SEE < 9)/SEE < 8)/' \
              's/decode_case1(/run_case1(/'; do
    sed "$change" sample >bad
    refuse table bad
done
refuse decode sample sample
grep -q 'wrong Sail revision' error

jq -cn --slurpfile names "$here/spellings.json" \
    '{clause:[4294967264,0,6,[["Rd","0","5"]],["adc"]],word:16,spellings:$names[0]}' >input
test "$("$bin" extract input)" = '{"Rd":16}'
for change in '.word=32' '.word=4294967296' '.clause[2]=4' '.clause[3][0][2]="4"' \
              '.clause[3][0][1]="32"' '.clause[3][0][2]="0"' '.clause[3]+=.clause[3]' '.clause[4]=[]'; do
    jq "$change" input >bad
    refuse extract bad
done
echo '{"Q":1,"imm4":15,"Rd":7,"Rn":0,"Rm":31}' >ext
"$bin" ext ext >out
jq -e '.[0]=="q7" and (.[1]|length)==16 and .[1][0]==["pre_q31",112] and
    .[1][-2]==["pre_q31",0] and .[1][-1]==["pre_q0",120]' out >/dev/null
for change in '.Q=0' '.imm4=16' '.Rn=32' 'del(.Rd)'; do
    jq "$change" ext >bad
    refuse ext bad
done
if [ -n "${INSTRS64:-}" ]; then
    "$bin" table "$INSTRS64" >table
    test "$(shasum -a 256 table | cut -c1-64)" = 63e8f6b647d8aa1f1809d2a28cd9914d4ab81ad2dbdfbb4886e4f206f488db2a
    jq -cn --slurpfile names "$here/spellings.json" \
        '{scope:"vector",words:[[1845590016,"ext"]],spellings:$names[0]}' >request
    "$bin" decode "$INSTRS64" request >out
    jq -e '.==[[[205],{"Q":1,"imm4":15,"Rd":0,"Rn":0,"Rm":1}]]' out >/dev/null
    for change in '.scope="base"' '.words[0][1]="adc"' '.words[0][0]=0'; do
        jq "$change" request >bad
        refuse decode "$INSTRS64" bad
    done
fi
echo 'Checked Sail clause order, masks, field coverage and EXT byte selections.'
