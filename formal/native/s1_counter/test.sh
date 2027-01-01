#!/usr/bin/env bash
# Tiny decoded programs exercise mutations and trace framing without a release.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ $# = 0 ]]; then
    bin=$(sh "$here/../../lean/audit/S1/service_build.sh" s1_counter "$work")
else
    bin=$(cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
fi
cd "$work"
refuse() {
    local rc=0
    "$bin" "$@" >partial 2>error || rc=$?
    [[ $rc = 1 && ! -s partial ]]
}

jq -cSj . >core <<'JSON'
{
  "entry":11,
  "fns":[null,null,null,null,null,
    {"requires":[true],"body":[{"kind":{"BoundsCheck":{"index":{"Const":{"Int":{"value":"0"}}}}}}]},
    {"body":[{"kind":{"RangeCheck":{"hi":{"Const":{"Int":{"value":"2"}}}}}}]},
    {"body":[null,null,null,null,null,null,{"kind":{"Call":{"callee":{"Fn":5}}}}]},
    {"body":[null,{"kind":{"BoundsCheck":{"index":{"Const":{"Int":{"value":"0"}}}}}}]},
    {"locals":[null,null,null,{"ty":{"Int":"U32"}}],"body":[
      {"kind":{"While":{"decreases":[1],"invariants":[true],
        "head":[{"kind":{"Let":{"rv":{"Binary":{"op":"Lt"}}}}}],
        "body":[{"kind":{"Call":{"args":[{"Value":{"Copy":1}}]}}},null,
                {"kind":{"Let":{"rv":{"Binary":{"rhs":{"Const":{"Int":{"value":"1"}}}}}}}},null]}}},
      {"kind":{"Return":{"value":{"Copy":3}}}}]},
    {"requires":[true],"ensures":[true],"body":[{"kind":{"Call":{"args":[{"Mut":{"local":3}}]}}},
      {"kind":{"Let":{"rv":{"Binary":{"op":"Sub"}}}}}]},
    {"body":[true]}]
}
JSON
"$bin" controls core >control
jq -e 'length==18 and (.["mutations/entry.json"]|fromjson|.entry==9)' control >/dev/null
jq -cSj '.entry=9' core >redundant
refuse controls redundant
jq -cS . core >trailing
refuse controls trailing
jq -cSj '.fns[9].body[0].kind.While.body += [{"kind":{"While":{"body":[null,
  {"kind":{"If":{"then_block":[null,{"kind":{"Break":{"depth":0}}}],
                     "else_block":[{"kind":{"Continue":{"depth":1}}}]}}}]}}}]' core >nested-core
jq -cSj '.fns[9].body[0].kind.While.body[-1] |= {"kind":{"If":{"cond":{"Copy":2},"then_block":[.]}}}' \
    nested-core >grouped-core

for folder in combined nested canonical/release; do
    mkdir -p "$folder"
    printf '%s' '{"rules":2,"goals":[{"id":"g","class":"post","statement":"α","digest":"h"}]}' >"$folder/inventory.json"
    : >"$folder/arith.ofuda"
    : >"$folder/definitions.txt"
done
cp core combined/core.json
cp nested-core nested/core.json
cp grouped-core canonical/release/core.json
mkdir rebase weights recognized
printf '%s' '[{"id":"g","statement":"α","digest":"h","selector":"direct","branches":[[["-1",2]]]}]' >trace
gzip -n -c trace >rebase/observed.json.gz
printf '[]' | gzip -n >weights/observed.json.gz
cp rebase/observed.json.gz nested-observed.json.gz
cp rebase/observed.json.gz recognized/observed.json.gz
"$bin" capture . recognized >packet
jq -e '.hashes["canonical/release"].generated["mutations/branch.json"]|length==64' packet >/dev/null
jq -c '.files' packet >files
"$bin" write files result
refuse write files result
printf '%s' 'α' >statement
printf '%s' '[["g","post","direct",1,[[["-1","2"]]]]]' >expected
for package in combined nested release; do
    cmp "result/$package/0.txt" statement
    cmp "result/$package/rows.json" expected
done
[[ $(find result -path '*/mutations/*.json' | wc -l) -eq 59 ]] || exit 1
for name in '../bad' 'mutations/../bad' 'arbitrary.json'; do
    jq -nc --arg key "$name" '{combined:{($key):"unexpected"}}' >bad
    refuse write bad elsewhere
done
for edit in '.[0].digest="wrong"' '.[0].statement="false"' '.[0].branches=[]' \
            '.[0].branches[0]+=[["1"]]' '.[0].branches[0][0][0]="-0"' '.[0].branches[0][0]=[]'; do
    jq -c "$edit" trace | gzip -n >rebase/observed.json.gz
    refuse capture . recognized
done
printf 'damaged' >rebase/observed.json.gz
refuse capture . recognized
echo 'Checked 59 Core edits, statement bytes, matrix widths, trace compression and output refusals.'

# Aggregate reports preserve the unquoted integer matrix format. The
# syntax-only input to Lean retains the original member order.
mkdir -p forward/Forward lengths/samples/{Flat,Single,Pair,Deep}
for case_name in Forward Flat Single Pair Deep; do
    folder=lengths/samples/$case_name
    if [[ $case_name == Forward ]]; then folder=forward/Forward; fi
    count=3
    if [[ $case_name == Single ]]; then count=1; fi
    jq -nc --argjson count "$count" '
        {rules:2,goals:[range($count) as $i | {id:"g\($i)",statement:"α",digest:"abc",class:"bounds"}]}' \
        >"$folder/inventory.json"
    jq -c '[.goals[] | . + {branches:[[["-1",2],["3","4"]]]}]' "$folder/inventory.json" >count-"$case_name".json
    printf 'definition' >"$folder/definitions.txt"
done
gzip -n -c count-Forward.json >forward/observed.json.gz
jq -n --slurpfile a count-Flat.json --slurpfile b count-Single.json '{Flat:$a[0],Single:$b[0],Pair:$a[0],Deep:$a[0]}' |
    gzip -n >lengths/observed.json.gz
"$bin" samples . >samples
jq -e '.files.Forward["g2.json"]=="[[[-1, 2], [3, 4]]]" and
    .files.Flat.g1=="α" and (.files.Single["syntax.json"] | fromjson | .goals[0] |
    has("statement") | not) and (.hashes.Deep["definitions.txt"] | length == 64)' samples >/dev/null
sed -i.bak 's/"abc"/"abd"/g' lengths/samples/Pair/inventory.json
refuse samples .
mv lengths/samples/Pair/inventory.json.bak lengths/samples/Pair/inventory.json
printf '[]' | gzip -n >forward/observed.json.gz
refuse samples .
echo 'Checked five aggregate captures, signed integer matrix bytes and statement removal.'
