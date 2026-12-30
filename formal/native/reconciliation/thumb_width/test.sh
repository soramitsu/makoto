#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/thumb_width
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$dir"
reject() {
    rc=0
    "$bin" "$@" >out 2>err || rc=$?
    test "$rc" = 1
    test ! -s out
    test "$(cat err)" = 'invalid Thumb width audit inputs'
}
same() {
    jq -cS . "$1" >canonical
    test "$(shasum -a 256 canonical | cut -d' ' -f1)" = "$2"
}
change() {
    jq -c "$2" "$1" >changed
    if cmp -s "$1" changed; then echo "inactive edit $2" >&2; exit 1; fi
}

cp "$here/../thumb_trials/plan.json" plan
gzip -dc "$here/observations.json.gz" >fixture
# The other four source files do not mention ThisInstrLength.
: >blank
for k in fetch instrs32 v8_base; do
    jq -rj ".sources[\"$k.sail\"]" fixture >"$k"
done
test "$("$bin" sail fetch v8_base instrs32 blank blank blank blank)" = 4
echo 'ThisInstrLength()' >extra
reject sail fetch v8_base instrs32 blank blank blank extra
sed 's/then 16 else 32/then 32 else 16/' fetch >bad
reject sail bad v8_base instrs32 blank blank blank blank
sed 's/== 32/== 16/g' v8_base >bad
reject sail fetch bad instrs32 blank blank blank blank
for profile in original wrapper extended; do
    for i in 0 1 2 3; do
        jq -rj ".models.${profile}[$i]" fixture >"$i"
    done
    "$bin" choices 0 1 2 3 >"$profile"
done
jq -cs '{original:.[0],wrapper:.[1],extended:.[2]}' original wrapper extended >choices
sed 's/z__T16, z__T32/z__T32, z__T16/' 0 >bad
reject choices bad 1 2 3
sed 's/zghz3262547, INT64_C(2)/zghz3262542, INT64_C(2)/' 0 >bad
reject choices bad 1 2 3
sed 's/zghz3262524, zghz3262525/zghz3262525, zghz3262524/' 3 >bad
reject choices 0 1 2 bad
sed 's/!= z__T16/== z__T16/' 1 >bad
reject choices 0 bad 2 3
sed 's/\.ztup1 = zil;/.ztup1 = zil; zil = UINT64_C(0);/' 2 >bad
reject choices 0 1 bad 3
echo 'Matched all four Sail uses, three width plans and eight source controls.'

jq -c '.manifest' fixture >manifest
jq -c '{model,runtime}' manifest >config
"$bin" manifest plan config manifest >members
jq -e --slurpfile files members '.files==$files[0]' manifest >/dev/null
for edit in '.cases.nop[0]=2' '.files["../other"]=.files.abc' '.runtime={}' '.fields|=reverse'; do
    change manifest "$edit"
    reject manifest plan config changed
done
jq -c '.rows' fixture >rows
"$bin" emit plan choices rows >measured
same measured 7fc88da9dce13d9d52b07c64ced818cffa2edb5b6a75e92723a3489c1e5a3066
jq -e '.summary.states==570 and .summary.trials==42 and .distinct==47 and (.targets|length)==9' measured >/dev/null
for edit in \
    'del(.extended.mov[-1])' \
    '.extended.mov[0].other=0' \
    'del(.extended.mov[0].pc)' \
    '.extended.mov[0].pc=false' \
    '.extended.mov[0].pc=-1' \
    '.extended.mov[0].pc=18446744073709551616' \
    '.wrapper.svc=.original.svc' \
    '.extended.mov[0].pc+=1' \
    '.extended.svc[12].esr1=1174405121'; do
    change rows "$edit"
    reject emit plan choices changed
done
change choices '.extended[0][0]=8'
reject emit plan changed rows
printf ' ' >>plan
reject emit plan choices rows
echo 'Matched all 570 states, both Lean modules and the profile differences.'

jq -rj '.axioms' measured >commands
jq -c '.targets' measured >targets
jq -rj '.axioms' fixture >axioms
jq -rj '.negative' fixture >negative
"$bin" review commands targets axioms negative >ledger
same ledger 092575a95f468a7042dabf9bb947496d1d2deb5cee3d67a33ceeeb270404010a
sed '1d' axioms >bad
reject review commands targets bad negative
sed '1s/propext/sorryAx/' axioms >bad
reject review commands targets bad negative
sed '1s/ThumbWrong.lean:69/ThumbWrong.lean:68/' negative >bad
reject review commands targets axioms bad
sed '1s/decide/rfl/' negative >bad
reject review commands targets axioms bad
echo 'Checked 49 axiom reports and nine false observations. Rejected four altered logs.'
