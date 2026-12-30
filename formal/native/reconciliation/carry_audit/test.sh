#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/carry_audit
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
reject() {
    rc=0
    "$bin" "$@" >output 2>errors || rc=$?
    test "$rc" = 1 && test ! -s output || exit 1
}
echo 'Lean (version 4.30.0, test)' >version
test "$("$bin" version .)" = 'Lean (version 4.30.0, test)'
echo 'Lean (version 4.30.1, test)' >version
reject version .
echo 'Lean (version 4.30.0, test)' >version
echo '[]' >edits
echo '{"A":"a","B":"b"}' >all
echo '["A","B"]' >full
echo '["A"]' >needed
reject bundle . all
"$bin" spec all >input
cmp input all
ln -s all link
reject spec link
reject handlers .
"$bin" handlers "$here/.." >verified
test "$("$bin" count verified)" = 12
reject closure all needed needed
test "$("$bin" closure all full needed)" = '{"A":"a"}'
reject join all all
reject modules . . yes no
for name in CarryBody CarryBodyProof CarryBodyCells CarryBodyChecked CarryBodyC \
            CarryBodySail CarryBodyObserved SailFields SailBranchExcSys SailControl \
            RetailDecode SailAddition; do
    echo "-- $name" >"$name.lean"
    echo "$name" >>completed
    echo "$name rechecked" >"$name.log"
done
"$bin" local . . >deps
"$bin" modules . . no no >ext
reject modules . . yes no
reject modules . . no yes
"$bin" join deps ext >files
test "$("$bin" count files)" = 12
"$bin" reports . files completed >logs
"$bin" axioms logs CarryBodyProof edits >packet
jq -e '. == ["CarryBody","CarryBodyProof rechecked\n",["signed","packing","arithmetic"]]' packet >/dev/null
reject axioms logs CarryBodySites edits
reject axioms logs CarryBodyControls edits
echo '{"M.N":"nested","A":"plain"}' >nested
printf 'A\nM.N\n' >names
: >A.log
printf 'checked\n' >M.N.log
"$bin" reports . nested names >nested-logs
jq -e '. == {"A":"","M.N":"checked\n"}' nested-logs >/dev/null
printf 'A\nA\n' >names
reject reports . nested names
printf 'A\n' >names
reject reports . nested names
printf 'A\nM.N\nA\n' >names
reject reports . nested names
printf 'A\nOther\n' >names
reject reports . nested names
printf 'A\nM.N\n' >names
rm M.N.log
reject reports . nested names
ln -s A.log M.N.log
reject reports . nested names
echo '{"a":"abc","b":"","c":"","d":"","e":"","f":""}' >parts
jq -n '{body:[1,2],finish:[],globals:[],startup:[]} as $p |
    {source:[0],zAddWithCarry:$p,zIsZero:$p,zinteger_subrange:$p}' >projection
"$bin" report . no >plain
jq -e '.controls == [] and .modules == 12 and .sail_rows == 1 and .site_replay == false and
    .c_rows.zIsZero.body == 2 and .sections_sha256.a ==
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"' plain >/dev/null
for name in CarryBodyControls CarryBodySites; do
    echo "-- $name" >"$name.lean"
    echo "$name" >>completed
    : >"$name.log"
done
"$bin" modules . . yes yes >ext
"$bin" join deps ext >files
test "$("$bin" count files)" = 14
"$bin" reports . files completed >logs
reject axioms logs CarryBodyControls edits
cp "$here/../body_programs/carry-edits.json" edits
"$bin" axioms logs CarryBodySites edits >packet
jq -e '.[2] == ["aluEq","sites","handlerEq","agreesHandler"]' packet >/dev/null
"$bin" axioms logs CarryBodyControls edits >packet
jq -e '.[2] | length == 17' packet >/dev/null
"$bin" report . yes >controlled
jq -e '.site_replay == true and (.controls | length == 17)' controlled >/dev/null
jq '.[1] = .[0]' edits >dup
reject labels dup
echo '[]' >parts
reject report . yes
echo 'Checked closure, replay logs, axiom requests and AddWithCarry reports.'
