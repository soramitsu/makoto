#!/bin/sh
# Exercise flag execution, feature lookup and the boot observations.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/flag_group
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
    test "$(cat err)" = 'invalid flag proof'
}

cd "$dir"

"$bin" schedule >order
test "$(cat order)" = '{"axflag":3573563487,"cfinv":3573563423,"xaflag":3573563455}'
printf '%s' '(~(operand_1) & UINT64_C(0b1))' >mask
"$bin" normalize mask >negation
test "$(cat negation)" = 'flagNot(operand_1)'
reject normalize negation
printf '%s' '1' >index
cat >carry <<'JSON'
["unit","zexecute_aarch64_instrs_integer_flags_cfinv",[["unit","arg"]],[
 ["declare","tmp","uint64_t"],
 ["assign","tmp",["var","zPSTATE.zC"],false],
 ["assign","zPSTATE.zC",["call","flagNot",[["var","tmp"]]],false],
 ["label","done"],["return",["var","UNIT"]],
 ["label","failure"],["return",["var","UNIT"]]],"<end>"]
JSON
"$bin" project index carry >out
test "$(cat out)" = 'n, z, ((~~~c) &&& 1), v'
for change in 's/uint64_t/unit/' 's/"var","tmp"/"var","unused"/' \
              's/"assign","zPSTATE.zC"/"assign","zPSTATE.zV"/' 's/"flagNot"/"negate"/' \
              's/"<end>"/"extra"/' 's/"return"/"jump"/'; do
    sed "$change" carry >wrong
    reject project index wrong
done

# These invented names keep the fixture independent of an Arm archive.
feature() {
    case "$1" in
        4|5|6|7) key=FEAT_AA64EL$(($1-4)) ;;
        17) key=FEAT_DoubleLock ;;
        29) key=FEAT_EPAC ;;
        71) key=FEAT_FlagM ;;
        83) key=FEAT_FlagM2 ;;
        233) key=FEAT_SME ;;
        *) key=FEAT_Test$1 ;;
    esac
}
: >registers
: >writes
: >clear
printf 'enum Feature = {\n' >sail
printf '[[' >bits
i=0
while [ "$i" -lt 258 ]; do
    feature "$i"
    if [ "$i" -gt 0 ]; then printf ',\n' >>sail; printf ',' >>bits; fi
    printf '  %s' "$key" >>sail
    printf '"%s"' "$key" >>bits
    printf 'register %s_IMPLEMENTED : bool = true\n' "$key" >>registers
    printf '    FeatureImpl[num_of_Feature(%s)] = %s_IMPLEMENTED;\n' "$key" "$key" >>writes
    if [ "$i" -ge 4 ] && [ "$i" -le 7 ]; then
        printf '        FeatureImpl[num_of_Feature(%s)] = false;\n' "$key" >>clear
    fi
    i=$((i+1))
done
printf '\n}\nregister FeatureImpl : vector(259, bool)\n' >>sail
cat registers >>sail
printf 'function InitFeatureImpl () = {\n' >>sail
cat writes >>sail
printf '    return()\n}\n' >>sail
cat clear >>sail
cat >>sail <<'SAIL'
function IsFeatureImplemented feat = {
    return(FeatureImpl[num_of_Feature(feat)])
}
function CurrentVL_read () = {
    let 'SVL = CurrentSVL_read();
    return(if HaveSME() & PSTATE.SM == 0b1 then SVL else CurrentNSVL_read())
}
SAIL
printf '],[1' >>bits
i=1
while [ "$i" -lt 258 ]; do printf ',1' >>bits; i=$((i+1)); done
printf ']]' >>bits
i=0
while [ "$i" -lt 168 ]; do
    name=HaveTest$i
    slot=$((i%158))
    case "$i" in
        71) name=HaveFlagManipulateExt ;;
        83) name=HaveFlagFormatExt ;;
        157) name=HaveSME; slot=233 ;;
    esac
    feature "$slot"
    printf 'function %s () = {\n    return(IsFeatureImplemented(%s))\n}\n' "$name" "$key" >>sail
    i=$((i+1))
done
"$bin" features sail >inventory
"$bin" current sail inventory >out
test "$(cat out)" = ok
expect 41e9e1473c81004904d8b45322491d13380911def499eba37915a8ff610e158a config inventory
sed 's/FEAT_Test1_IMPLEMENTED;/FEAT_Test2_IMPLEMENTED;/' sail >wrong
reject features wrong
sed 's/HaveFlagManipulateExt/HaveOtherExt/' sail >wrong
"$bin" features wrong >other
reject config other
sed 's/CurrentSVL_read/CurrentNSVL_read/' sail >wrong
reject current wrong inventory

expect 43c2a128e707a0d5664b198841f0474790bf58c92292553fb86b1d1e073a1212 samples bits
expect 40830211ad1057b7ecf29880ea9f64631de4d783268ce7306f81c222d954a8aa expected bits
cp out observed
expect 3922ddf13dc7cbe0e854ea269e906807c1be39b53f46461977793b14c959fd87 vector-edits observed
pin=0000000000000000000000000000000000000000000000000000000000000000
printf '{"program":"%s","model":"%s","object":"%s"}' "$pin" "$pin" "$pin" >meta
printf 'fixture' >driver
expect 88f7f332fff64db3dbae17972599abbb9cdfe37f3de01ee46aa6a497118e33fb vector-report meta bits driver observed
printf '\002' | dd of=observed bs=1 seek=2330 count=1 conv=notrunc 2>/dev/null
reject vector-report meta bits driver observed
printf '{}' >empty
for mode in inspect report emit features; do reject "$mode" empty; done
reject storage inventory empty
reject controls inventory empty
reject feature-report empty inventory empty
reject extract empty
printf '%s\n' 'flag_group checked CFINV stores, feature initialization, aliases, sample bytes and the six edits'
