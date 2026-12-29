#!/bin/sh
# Exercise plan generation without Lean. With CHECK_CONCRETE_LEAN=1,
# generate both proof objects and replay them in a separate environment.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 1 ]; then
    bin=$(cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
else
    bin=$(sh "$here/build.sh" "$work")
fi
export MAKOTO_CONCRETE_CHECKS="$bin"
cd "$work"

deny() {
    if "$@" >result 2>error; then
        echo "unexpected success with $*" >&2
        exit 1
    fi
    test ! -s result && test -s error
}

base=sha256:1111111111111111111111111111111111111111111111111111111111111111
first=sha256:2222222222222222222222222222222222222222222222222222222222222222
second=sha256:3333333333333333333333333333333333333333333333333333333333333333
cat >input <<EOF
{"base":"$base","goals":[
  {"name":"yes","id":"demo::pc0#s1.assert.1","ordinal":1,"digest":"$first"},
  {"name":"add","id":"demo::pc0#s1.assert.2","ordinal":2,"digest":"$second"}],
 "modules":["MakotoPkg.Goals"],"forbidden":["test.z","test.a"]}
EOF
"$bin" plan input 1 yes plan >selected
printf '%s\0%s\0%s\0' "$base" 'demo::pc0#s1.assert.1' "$first" | cmp - selected
grep -qF '"forbidden": ["test.a", "test.z"]' plan
deny "$bin" plan input 1 yes plan
deny "$bin" plan input 0 yes new
deny "$bin" plan input 1 add new
for edit in 's/"add"/"yes"/' 's/assert.2/assert.1/' 's/"ordinal":2/"ordinal":1/' \
    's/"test.z","test.a"//' 's/"MakotoPkg.Goals"/"MakotoPkg.Goals","MakotoPkg.\\u0047oals"/'
do
    sed "$edit" input >changed
    deny "$bin" plan changed 1 yes new
    test ! -e new
done
test "$("$bin" module MakotoPkg.Goals)" = MakotoPkg/Goals.lean
for name in .start End. a..b ../test x/y; do deny "$bin" module "$name"; done
: >empty
printf '{"axioms":[],"verdict":"accepted"}' >ok
printf '{"verdict":"rejected","reason":"kernel refused declaration"}' >refused
"$bin" verdict 0 ok empty | cmp - ok
"$bin" verdict 1 refused empty | cmp - refused
deny "$bin" verdict 1 ok empty
deny "$bin" verdict 0 refused empty
deny "$bin" verdict 2 refused empty
deny "$bin" verdict 0 empty empty
"$bin" snapshot input private
cmp input private
deny "$bin" snapshot empty private
cmp input private
mkdir crc
"$bin" models crc "$here/../../release/crc_full_read.lean.inc" crc
for name in basis goals one two; do
    hash=$(shasum -a 256 "crc/$name" | cut -d' ' -f1)
    grep -qxF "$hash  $name" "$here/crc.sha256"
done
deny "$bin" models crc empty crc
deny "$bin" models span empty crc
echo "Checked concrete plans, private copies, verdicts and CRC proof sources."
[ "${CHECK_CONCRETE_LEAN:-0}" = 1 ] || exit 0

run_concrete() { bash "$here/../concrete.sh" "$@"; }
run_concrete tools >tools.json
mkdir producer verifier
cat >Goals.lean <<'EOF'
namespace MakotoPkg.Goals
def G1 : Prop := True
def G2 : Prop := 2 + 2 = 4
end MakotoPkg.Goals
EOF
run_concrete compile tools.json producer MakotoPkg.Goals Goals.lean producer
for i in 1 2; do
    if [ "$i" = 1 ]; then name=yes term=True.intro; else name=add term=rfl; fi
    mkdir "proof-$i"
    printf 'import MakotoPkg.Goals\ntheorem MakotoEvidence.ev : MakotoPkg.Goals.G%s := %s\n' "$i" "$term" >Wrapper.lean
    run_concrete compile tools.json "proof-$i" Wrapper Wrapper.lean producer "proof-$i"
    run_concrete export tools.json producer "proof-$i/Wrapper.olean" "$i.a2" input "$i" "$name"
done
rm -rf producer proof-1 proof-2
run_concrete compile tools.json verifier MakotoPkg.Goals Goals.lean verifier
worker=$(run_concrete worker tools.json worker)
for i in 1 2; do
    if [ "$i" = 1 ]; then name=yes; else name=add; fi
    run_concrete admit tools.json "$worker" verifier input "$i" "$name" "$i.a2" "counts-$i" >reply
    grep -qF '"verdict":"accepted"' reply
    run_concrete decode tools.json input "$i" "$name" "$i.a2" | cmp - "counts-$i"
done
deny run_concrete admit tools.json "$worker" verifier input 1 yes 2.a2
grep -q W0103 error
sed 's/"True"/"Nat"/;s/"intro"/"zero"/' 1.a2 >wrong
run_concrete admit tools.json "$worker" verifier input 1 yes wrong >reply
grep -qF '"reason":"kernel refused declaration"' reply
grep -qF '"verdict":"rejected"' reply
sed 's/"MakotoPkg.Goals"//' input >missing
deny run_concrete admit tools.json "$worker" verifier missing 1 yes 1.a2
grep -qF 'different concrete verifier imports' error
sed 's/test.z/MakotoPkg.Goals.G1/' input >forbidden
deny run_concrete admit tools.json "$worker" verifier forbidden 1 yes 1.a2
grep -qF 'producer theorem in replay base' error
echo "Replayed two independent objects and refused the swapped, false and misbound proofs."
