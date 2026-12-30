#!/bin/sh
# Recreate the 14 source clauses at their original line numbers. The full
# qualification supplies all 575 group entries and both generated C bodies.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    reader=$tmp/target/debug/conversion_decoder
else
    reader=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
plan=$here/profile.json
tail=$here/Clause.sail.in
lean=$here/FloatRows.lean.in
verify() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}
refuse() {
    if "$reader" "$@" > out 2> err || test -s out; then
        echo "unexpected decoder acceptance $*" >&2
        exit 1
    fi
    grep -q 'invalid scalar conversion' err
}
cp "$here/fixtures/masks.json" masks
cp "$here/fixtures/routes.json" routes
xxd -r -p "$here/fixtures/observed.hex" > observed
echo 'function HaveFP16Ext() = true' > features
jq -c 'map({key:("z"+(.[1]|gsub("z";"zz"))),value:{
    target:"zexecute_aarch64_instrs_float_convert_int",
    calls:([16,32,64,128]|map([["d",tostring,"intsize","n","op","part","rounding","is_unsigned"],
        ["zd","INT64_C(\(.))","i","n","op","part","round","u"],[]]))}})|from_entries' masks > sites
jq -rj --rawfile body "$here/fixtures/decoder.sail" --rawfile tail "$tail" '
    reduce .[] as $r ("";
      . + ("\n" * ($r[3][0]-19-([scan("\n")]|length))) +
      "function \($r[1]) (Rd, Rn, opcode, rmode, ftype, sf) = {" + $body +
      "\nfunction clause __DecodeA64_DataProcFPSIMD ((pc, ([" +
      ($r[2]|split("")|map(if .=="0" then "bitzero" elif .=="1" then "bitone" else "_" end)|join(", ")) +
      ($tail|gsub("@0@";$r[0]|tostring)|gsub("@1@";$r[1])))' masks > source
"$reader" clauses "$plan" sites source features "$tail" routes > got
cmp got masks
"$reader" requests "$plan" got > requests
verify requests 0790bcc06c0cd954438ed25643718c81d08b1bd697b34333dae4081448ad9aa8
"$reader" observations "$plan" got observed "$lean" > evidence
head -n 1 evidence | jq -cS '.[0]' > reached
head -n 1 evidence | jq -cS '.[1]' > report
tail -n +2 evidence > module
verify reached 6a425309862700b16ecf0fa8c08c551d11f53a072cf27ad5d84ec5111afc2c6a
verify report c589bc4c6c116171a99256861d426736325510c50373e764b38ace01946bdd67
verify module 27f6aebd19ededc789ce0d4d9715e8dfc4bf0085909bff8e0c0ae7f30d62164c

cat > unit <<'C'
intro
unit zexecute_aarch64_instrs_float_convert_int(int64_t zd, int64_t zfltsizze, int64_t zintsizze, int64_t zn, enum zFPConvOp zop, int64_t zpart, enum zFPRounding zrounding, bool zis_unsigned)
{
 fake();
}
remaining
C
probe=$here/probe.h
driver=$here/main.h
"$reader" instrument "$plan" unit "$probe" "$driver" > replaced
verify replaced 4af7e0ccd529ca6e63464bf77cac51920cc453237d338e214d68cefd29507a25
cat unit unit > bad
refuse instrument "$plan" bad "$probe" "$driver"
sed 's/int64_t zd/int64_t zz/' unit > bad
refuse instrument "$plan" bad "$probe" "$driver"
jq '.body="changed"' "$plan" > bad
refuse requests bad masks
for expr in '.[0][2]=.[1][2]' '.[0][2]|=.[1:]' '.[2][0]+=1' '.[3][3][0]=65536'; do
    jq "$expr" masks > bad
    refuse requests "$plan" bad
done
for expr in '.[0][0][0]=[]' '.[0][0][0]=[[0,5,0]]' '.[1][0].need=[]' \
            '.[1][1].invalid=[1]' '.[1][2].nested=true' '.[1][3].avoid=[[31,1,1]]'; do
    jq "$expr" routes > bad
    refuse clauses "$plan" sites source features "$tail" bad
done
for edit in 's/SEE < 284/SEE < 285/' 's/16, 3/15, 3/' 's/UInt(Rd)/UInt(Rn)/' \
            's/bitone/bitzero/' 's/_, _]/_, bitone]/'; do
    sed "$edit" source > bad
    refuse clauses "$plan" sites bad features "$tail" routes
done
sed 's/INT64_C(64)/INT64_C(16)/g' sites > bad
refuse clauses "$plan" bad source features "$tail" routes
refuse clauses "$plan" sites source masks "$tail" routes
for offset in 0 1 2 3 4 5 6 113 114 7223; do
    cp observed bad
    printf '\377' | dd of=bad bs=1 seek="$offset" conv=notrunc 2>/dev/null
    refuse observations "$plan" masks bad "$lean"
done
head -c 7223 observed > bad
refuse observations "$plan" masks bad "$lean"
echo "Matched 14 decoder masks, 129 seeds, 1,032 observations, 40 reached calls and the Lean module."
echo "Rejected 31 changes to the ABI, source, routes, inputs and observations."
