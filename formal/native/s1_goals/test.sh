#!/bin/sh
# Compare the projection with the reviewed selection fixtures. These run
# independently of the Windows archives and both source observers.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    driver=$work/target/debug/s1_goals
else
    driver=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
"$driver" --controls "$here/controls.json"
cat >transcript <<'JSON'
{
  "core":"digest",
  "bodies":[{"id":1,"name":"other"},{"id":2,"name":"caller"},
            {"id":7,"name":"assert"},{"id":8,"name":"test"}],
  "goals":[{"item":"test","kind":"function","id":"first"},
           {"item":"caller","kind":"function","id":"omitted"},
           {"item":"assert","kind":"lemma","id":"lemma"},
           {"item":"assert","kind":"function","id":"last"}]
}
JSON
echo '["first","omitted","last"]' >matched
gate='gate 2 4 2 0 2 2 10 1 7 8'
printf '%s\n' "$gate" >line
"$driver" --subset gate line transcript matched >row
jq -e '.=={core:"digest",slots:[7,8],functions:["assert","test"],
    released_ids:["first","last"],additional:0,bodies:4,refused:2,
    scalar_certified:true,mutations:10}' row >/dev/null
reject() {
    status=0
    "$driver" --subset gate "$@" >out 2>err || status=$?
    test "$status" = 1
    test ! -s out
    test -s err
}
i=0
for replacement in echo 1 5 3 1 1 1 5 0 1 2; do
    i=$((i+1))
    awk -v value="$replacement" -v i="$i" '{$i=value;print}' line >bad
    reject bad transcript matched
done
for replacement in 'reverse' '.[0:2]' '.+[.[0]]'; do
    jq "$replacement" matched >bad
    reject line transcript bad
done
for replacement in 'del(.goals[-1])' '.goals[1].id="first"' \
        '.bodies[0].id=7' '.bodies[1].name="test"'; do
    jq "$replacement" transcript >bad
    reject line bad matched
done
printf '%s\n' 'crypto 0 4 0 0 0 4 0 1' >line
"$driver" --subset crypto line transcript matched >row
jq -e '.scalar_certified==false and .slots==[] and .released_ids==[] and .mutations==0' row >/dev/null
printf '%s\n' 'mask 4 4 5 2 4 0 0 1 1 2 7 8' >line
"$driver" --subset mask line transcript matched >row
jq -e '.scalar_certified==false and .additional==2 and
       .released_ids==["first","omitted","last"]' row >/dev/null
echo 'Checked scalar, conditional and empty selections, release order and 18 refusals.'

# Frame two independent type hashes using jq and shasum. Include a
# non-ASCII binder and a line break in the second statement.
tag() {
    { printf 'makoto.%s.v1\0' "$1"; cat; } | shasum -a 256 | awk '{print "sha256:"$1}'
}
printf '{}\n' >program.data
printf 'prelude\n' >p.lean
core_id=$(tag core <program.data)
prelude=$(tag prelude <p.lean)
defs=$(printf 'definitions\n' | tag definitions)
left='(0 : Int) < (Makoto.Seq.len x2_b)'
right='∀ α,
    (0 : Int) < (Makoto.Seq.len x3_b)'
printf '\ntheorem site6 :\n%s := by\n\ntheorem site13 :\n%s := by\n' "$left" "$right" >released
goal() {
    jq -ncjS --arg defs "$defs" --arg prelude "$prelude" --arg statement "$1" \
        '{definitions:$defs,prelude:$prelude,rules:2,statement:$statement}' | tag goal
}
first=$(goal "$left")
second=$(goal "$right")
jq -n --arg defs "$defs" --arg core "$core_id" --arg prelude "$prelude" --arg a "$first" --arg b "$second" '
    {core:$core,prelude:$prelude,name:"gate",definitions:$defs,rules:2,
     goals:[{id:"main::draw#s6.bounds.1",goal:$a},{id:"main::draw#s13.bounds.1",goal:$b}]
        | map(. + {item:"main::draw",class:"bounds",kind:"function"})}' >observed
jq '{package:{name:"gate",kind:"bin"},codegen:{target:"aarch64-pc-windows-msvc"},
     core, definitions, toolchain:{prelude,ukehi_rules:.rules},assumptions:[],
     obligations:[.goals[]|{id,class,goal}]}' observed >ofuda
printf 'Refused 7 changes to the binding.\ngate main::draw %s %s\n' "$first" "$second" >expected
"$driver" --draw-controls program.data observed ofuda p.lean released >actual
cmp expected actual
"$driver" --draw program.data observed ofuda p.lean released >actual
tail -1 expected | cmp - actual
refuse_draw() {
    status=0
    "$driver" --draw program.data "$@" >out 2>err || status=$?
    test "$status" = 1
    test ! -s out
    test -s err
}
for edit in '.goals[0].item="main::other"' '.goals[1].kind="lemma"' '.name="echo"'; do
    jq "$edit" observed >bad
    refuse_draw bad ofuda p.lean released
done
sed 's/^theorem site6/theorem site7/' released >bad
refuse_draw observed ofuda p.lean bad
cat released released >bad
refuse_draw observed ofuda p.lean bad
refuse_draw observed ofuda program.data released
refuse_draw observed ofuda p.lean released extra
sed '1s/{/{"assumptions":[],/' ofuda >bad
refuse_draw observed bad p.lean released
echo 'Checked both draw statements, seven binding controls and eight malformed inputs.'

jq -n --arg a "$left" --arg b "$right" '{definitions:"definitions\n",claims:[$a,$b]}' >exact
jq '[.goals[].id]' observed >ids
"$driver" --statements gate program.data observed exact ofuda p.lean >bound
jq -e --slurpfile exact exact --slurpfile t observed \
    '. == [ $t[0].goals[0] + {raw:$exact[0].claims[0]}, $t[0].goals[1] + {raw:$exact[0].claims[1]} ]' \
    bound >/dev/null
"$driver" --statement-inventory observed exact >inventory
jq -e --slurpfile e exact --slurpfile t observed \
    '.definitions==$e[0].definitions and .statements==[range(2) as $i|[$t[0].goals[$i].id,$e[0].claims[$i]]]' \
    inventory >/dev/null
jq '.goals[1].id=.goals[0].id' observed >bad
if "$driver" --statement-inventory bad exact >out 2>err; then exit 1; fi
test ! -s out
test -s err
test "$("$driver" --statement-controls gate program.data observed exact ofuda p.lean ids)" = 8
for edit in '.[0]="missing"' '.[1]=.[0]' '.+["extra"]'; do
    jq "$edit" ids >bad
    if "$driver" --statement-controls gate program.data observed exact ofuda p.lean bad >out 2>err; then exit 1; fi
    test ! -s out
    test -s err
done
for edit in '.definitions+=" "' '.claims|=reverse' '.claims[0]+=" "' '.claims+=["extra"]' 'del(.claims[0])'; do
    jq "$edit" exact >bad
    if "$driver" --statements gate program.data observed bad ofuda p.lean >out 2>err; then exit 1; fi
    test ! -s out
    test -s err
done
echo 'Checked statement inventory, six context controls, both claims and eight altered inputs.'
