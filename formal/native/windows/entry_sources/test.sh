#!/bin/sh
# Exercise the PE edits separately from the loader and the Lean prover.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    checker=$work/entry_sources
    sh "$here/../../toolchain.sh" "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" \
        "$here" "$checker" >&2
else
    checker=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
refuse() {
    status=0
    "$checker" "$1" >partial 2>error || status=$?
    test "$status" = 1 && test ! -s partial && grep -q 'invalid entry proof inputs' error || exit 1
}

cat >request <<'EOF'
{"mode":"controls","arch":"aarch64","output":"7472756520","status":0,
 "layout":{"bytes":"1122334455","entry":4097,"code":4096},
 "image":"0011223344557472756520577269746546696c6500"}
EOF
"$checker" request >arm
grep -Fx 'def wrongTarget := loadPE false 21 0x00656c694665746972572065757274554433221100' arm
grep -Fx 'def trapped := loadPE true 21 0x00656c694665746972572065757274d42000001100' arm
grep -Fx 'def wrongAPI := loadPE true 21 0x00656c6946726568744f2065757274554433221100' arm
grep -Fx 'def edited := loadPE true 21 0x00656c694665746972572065757254554433221100' arm
grep -Fx 'def truncated := loadPE true 20 0x656c694665746972572065757274554433221100' arm
grep -Fx '#guard observe edited {} == some ⟨[84, 114, 117, 101, 32], 0, [], []⟩' arm
sed 's/aarch64/x86_64/' request >intel
"$checker" intel >x86
grep -Fx 'def trapped := loadPE false 21 0x00656c694665746972572065757274554433cc1100' x86
for edit in '.arch="amd64"' '.status=256' '.output="54"' '.layout.entry=4095' \
            '.layout.entry+=1' '.layout.bytes=""' '.image+=.layout.bytes' \
            '.image+="7472756520"' '.image|=sub("747275";"747276")' '.image|=sub("5772";"5572")'; do
    jq "$edit" request >bad
    refuse bad
done

cat >log <<'EOF'
{"mode":"log","names":["entry","pair_1122"],"log":[
 "Except.ok 300","'entry' depends on axioms: [propext, Classical.choice, Quot.sound]",
 "Except.ok 0","'pair_1122' depends on axioms: [propext, Classical.choice, Quot.sound]",
 "'pair_suffix' depends on axioms: [propext, Classical.choice, Quot.sound]"]}
EOF
test "$("$checker" log)" = '{"entry":300,"pair_1122":0}'
for edit in '.log|=reverse' '.names|=reverse' '.log+=["extra"]' 'del(.log[-1])' \
            '.log[1]|=sub("propext";"sorryAx")' '.log[2]="Except.error halted"' \
            '.log[0]="Except.ok 01"' '.log[0]="Except.ok -1"'; do
    jq "$edit" log >bad
    refuse bad
done
cat >pair <<'EOF'
{"mode":"reference","name":"pair","pairs":["","00","112233"],
 "runs":[["","",16],["00","",249],["112233","",239]]}
EOF
test "$("$checker" pair)" = '["","00","112233"]'
echo '{"mode":"inputs","name":"octet","runs":[],"pairs":[]}' >octet
"$checker" octet >inputs
jq -e 'length==257 and .[0]=="" and .[1]=="00" and .[256]=="ff"' inputs >/dev/null
jq '{mode:"reference",name:"octet",pairs:[],runs:(to_entries |
    map([.value,"", (if .key==0 then 77 else (.key%256) end)]))}' inputs >runs
"$checker" runs >checked
cmp inputs checked
for source in pair runs; do
    for edit in 'del(.runs[-1])' '.runs[0][1]="00"' '.runs[1][2]+=1' '.runs|=reverse'; do
        jq "$edit" "$source" >bad
        refuse bad
    done
done
echo 'Checked both entry trap encodings, transfer edits, ordered proof logs and interpreter runs.'
