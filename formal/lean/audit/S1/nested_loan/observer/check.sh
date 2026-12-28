#!/bin/sh
# Use live --save observations or the received archive, without rewriting it.
set -eu
test "$#" = 1 || { echo 'usage: check.sh BUNDLE' >&2; exit 2; }
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
base=$1/s1/nested
family=$1/s1/nested-indices
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if test -n "${S1_LOAN_OBSERVER:-}"; then
    driver=$S1_LOAN_OBSERVER
else
    "$here/build.sh" "$tmp"
    driver=$tmp/target/debug/s1_loans
fi
cfg=$here/pins.json
defs=$here/../Definitions.lean.inc
prelude=$here/../../../../Makoto/Prelude.lean
ref=$base/Series

reject() {
    if "$@" > "$tmp/refusal" 2>&1; then
        echo "unexpected acceptance of $*" >&2
        exit 1
    fi
    grep -q 'S1 nested loan observation or projection differs' "$tmp/refusal"
}

source_case() {
    "$driver" source "$1" "$here/../main.mkt" "$here/../dispatch.mkt.inc" "$here/../series.mkt.inc" > "$tmp/src"
    cmp "$tmp/src" "$2.mkt"
}

for n in Baseline Copy Empty Overlap PastEnd Dispatch Conflict Series Late; do
    source_case "$n" "$base/$n"
    "$driver" check "$n" "$cfg" "$base/$n.core.json" "$base/$n.inventory.json" "$defs" "$prelude"
done
cat "$here/../main.mkt" "$here/../main.mkt" > "$tmp/dup"
reject "$driver" source Baseline "$tmp/dup"
reject "$driver" check Series "$cfg" "$ref.core.json" "$base/Late.inventory.json" "$defs" "$prelude"
reject "$driver" check Series "$cfg" "$ref.core.json" "$ref.inventory.json" "$defs" "$defs"

set -- "$cfg" "$ref.core.json" "$ref.inventory.json" "$defs" "$prelude" "$ref.mkt"
"$driver" gate 6 "$@" "$base/Late.core.json" "$base/Late.inventory.json" > "$tmp/BorrowClaims.lean"
# Golden SHA-256 of the earlier independent BorrowClaims generator.
test "$(shasum -a 256 "$tmp/BorrowClaims.lean" | cut -d ' ' -f 1)" = \
    600033337ddc43062c14564ef94dd6358b7bac8f0f0e8830c72fb30231284690

order=$("$driver" indices series)
test "$(echo "$order" | paste -sd ' ' -)" = "1 0 2 3 4 5 6 7 10 255 65536 18446744073709551615"
for k in $order; do
    prefix=$family/Index$k
    source_case "$k" "$prefix"
    "$driver" index "$k" "$@" "$prefix.core.json" "$prefix.inventory.json"
done
late=$family/Index6
jq -cj '.fns[7].body[7].span.hi += 1' "$late.core.json" > "$tmp/core"
reject "$driver" index 6 "$@" "$tmp/core" "$late.inventory.json"
for edit in '.goals[11].claim[1][1]="5"' '.goals[12].hyps[17][2][1]="5"' \
            '.goals[1].statement += " "' '.goals[11].digest = .goals[12].digest'; do
    jq -cj "$edit" "$late.inventory.json" > "$tmp/inventory"
    reject "$driver" index 6 "$@" "$late.core.json" "$tmp/inventory"
done
report=$base/../../borrow-indices.json
jq -cj '.results[] | select(.index=="6") | .coverage' "$report" > "$tmp/coverage"
test "$("$driver" coverage 6 "$cfg" "$late.inventory.json" "$tmp/coverage")" = 15
for edit in 'reverse' '.[11].replayed = true' '.[8].evidence_profile = null' '.[3].class = ""'; do
    jq -cj "$edit" "$tmp/coverage" > "$tmp/changed"
    reject "$driver" coverage 6 "$cfg" "$late.inventory.json" "$tmp/changed"
done
echo "Checked nine pinned programs, 12 indexed variants and refusal controls."

# Digests from the original array and vector generators, in release order.
for repr in Arrays Vector; do
    for variant in Baseline Conflict Empty; do
        "$driver" region-source "$repr$variant" "$here/../../loan/main.mkt"
    done
done > "$tmp/regions"
test "$(shasum -a 256 "$tmp/regions" | cut -d ' ' -f 1)" = \
    7800252a772f1719cd0e6ed90236735ce704379f230e962cfc5dd0d435b6ae7e
reject "$driver" region-source VectorConflict "$tmp/regions"
reject "$driver" region-source ArraysEmpty "$tmp/regions"

# Historical success and open records include the original diagnostic.
"$driver" archive-rows 1 "$family/Index1.inventory.json" > "$tmp/closed"
"$driver" archive-rows 6 "$family/Index6.inventory.json" > "$tmp/open"
test "$(shasum -a 256 "$tmp/closed" | cut -d ' ' -f 1)" = \
    073959e2db56192aaca29d99d7be57affbcd7c27b61545b0798ebd0c8057c0c0
test "$(shasum -a 256 "$tmp/open" | cut -d ' ' -f 1)" = \
    f3ea2fd3950e54183572d627c98d1c96e31cdb97952ad18fb2f26a4e199b8b3f
reject "$driver" archive-rows 1 "$base/Baseline.inventory.json"

# Independent modules can finish in either order. A missing, duplicated
# or foreign module, a reordered verdict or a changed summary is invalid.
cat > "$tmp/plan" <<'JSON'
{"compiler":"abc","cases":[["Series",16,11808,[]],["Late",16,11808,["open"]]],
 "sources":["Makoto/V2.lean","Audit.lean"],"count":2,"general":5,"examples":14}
JSON
cat > "$tmp/log" <<'LOG'
Checking native releases with compiler SHA256 abc
   Compiling ignored
Series matched 16 obligations and 11808 Core bytes.
Verified native makoto-linear/4 release, 16 receipts and identical locked rebuild
Late matched 16 obligations and 11808 Core bytes.
Native release refused with open goals ['open']
Checking Audit
Checking Makoto.V2
Replayed all modules and audited the assumptions of 19 conclusions.
Checked 2 modules, 5 general and 14 example conclusions.
LOG
"$driver" archive-log gate "$tmp/plan" "$tmp/log"
for edit in 's/Checking Audit/Checking Makoto.V2/' '8d' 's/Makoto.V2/Other/' \
            's/19 conclusions/20 conclusions/' 's/16 receipts/15 receipts/' 's/open goals/goals/'; do
    sed "$edit" "$tmp/log" > "$tmp/changed"
    reject "$driver" archive-log gate "$tmp/plan" "$tmp/changed"
done
echo "Matched six region sources, historical coverage and replay log controls."

# 96 distinct synthetic bytes. Check every generated declaration and
# conclusion against the independent printer, then perturb the inputs.
jq -cn '[range(6) as $k | [$k,[range(16) as $i |
    ($k|tostring)+"0123456789abcdef"[$i:$i+1]]]]' > "$tmp/files"
tail=$here/templates/tagged.lean.in
"$driver" tag-sources evidence "$tmp/files" "$tail" > "$tmp/generated"
test "$(shasum -a 256 "$tmp/generated" | cut -d ' ' -f 1)" = \
    f273a0cba505994c38f512dddcfac08e924ae6b3e6c74814e0cc87ed5ed0044f
for edit in 'del(.[2])' '.[2][0]=0' 'del(.[5][1][15])' '.[1][1][11]="xx"'; do
    jq -c "$edit" "$tmp/files" > "$tmp/bad"
    reject "$driver" tag-sources evidence "$tmp/bad" "$tail"
done
jq -c '.names' "$tmp/generated" > "$tmp/names"
jq -cn '{modules:{},conclusions:[],indices:[range(6)|
    {index:.,receipts:[range(16)|{bytes:1,evidence:("sha256:"+"0"*64)}]}]}' > "$tmp/base"
"$driver" tag-report evidence "$tmp/base" "$tmp/names" > "$tmp/tags"
jq -e '.payload_bytes==96 and .framed_bytes==1920 and (.ordered_labels|length)==6' "$tmp/tags" > /dev/null
jq -c '.[106]=.[105]' "$tmp/names" > "$tmp/bad"
reject "$driver" tag-report evidence "$tmp/base" "$tmp/bad"
jq -c 'del(.indices[5].receipts[15])' "$tmp/base" > "$tmp/bad"
reject "$driver" tag-report evidence "$tmp/bad" "$tmp/names"
echo "Matched 96 synthetic witness labels, 107 audit targets and tag controls."
. "$here/certificate_checks.sh"

# The import closure retains first visit order. Repeated imports enter
# the graph twice but each module can enter a worker batch only once.
: > "$tmp/empty"
printf 'import Init\n' > "$tmp/Root.lean"
jq -cn --arg root "$tmp" '{
    root:$root, roots:["Final","Right"], files:{Root:($root+"/Root.lean")},
    generated:{Final:"import Left\nimport Right\n", Left:"import Root\nimport Root\n",Right:"import Root\n"}
}' > "$tmp/closure"
"$driver" replay closure "$tmp/closure" "$tmp/empty" > "$tmp/sources"
jq -e 'map(.[0])==["Final","Left","Root","Right"] and .[2][1]=="import Init\n"' "$tmp/sources" > /dev/null
jq -c 'del(.files.Root)' "$tmp/closure" > "$tmp/bad"
reject "$driver" replay closure "$tmp/bad" "$tmp/empty"
jq -c 'map([.[0],(if .[0]=="Final" then 1 else 0 end),.[1]]) + [["Unused",0,""]]' "$tmp/sources" > "$tmp/tasks"
test "$("$driver" replay waves "$tmp/tasks" "$tmp/empty")" = '[["Root","Unused"],["Left","Right"],["Final"]]'
"$driver" replay closed "$tmp/tasks" "$tmp/empty" > /dev/null
for edit in '.[2][1]=1' 'del(.[2])' '.+ [.[0]]'; do
    jq -c "$edit" "$tmp/tasks" > "$tmp/bad"
    reject "$driver" replay closed "$tmp/bad" "$tmp/empty"
done
jq -c '.[2][2]="import Left\n"' "$tmp/tasks" > "$tmp/bad"
reject "$driver" replay waves "$tmp/bad" "$tmp/empty"
printf 'Checking Root\nChecking Right\nChecking Left\nChecking Final\nChecking Unused\nReplayed 5 Lean modules.\n' > "$tmp/ok"
"$driver" replay check "$tmp/tasks" "$tmp/ok" > /dev/null
for edit in 's/Unused/Right/' 's/Unused/Other/' 's/Left/Temp/;s/Final/Left/;s/Temp/Final/' 's/5 Lean/4 Lean/'; do
    sed "$edit" "$tmp/ok" > "$tmp/bad"
    reject "$driver" replay check "$tmp/tasks" "$tmp/bad"
done
echo "Matched transitive imports, worker batches and replay order checks."
# The observer can report a fixed expected.profile. The original goal,
# direct DAG, selected columns and real certificate must agree exactly.
jq -cn --slurpfile plan "$here/observations.json" '
    {binders:["x"],hyps:["H"],statement:"H → A",id:"g",digest:"d"} as $goal |
    {binders:[["x","Int"]],hyps:["H"],statement:"H → A",claim:"A"} as $original |
    [[["-1","0","0","0","0"]]] as $branches |
    {slot:$plan[0].receipts[0],base:"b",definitions:"D",goal:$goal,
     trace:{id:"g",digest:"d",statement:"H → A",definitions:"D",goal:$original,
            expected:{base:"b",id:"g",goal:"d",profile:"makoto-linear/3"},
            weights:[[1]],selector:"direct",branches:$branches,
            calls:[{op:"contradiction",columns:5,weights:[1],cells:[1,1,0,0,0,0,0,0,0,0,0,0,0,0,0]}],
            dags:[{goal:$original,columns:[0,1,2,3],included:[false],branches:$branches}]}}' > "$tmp/trace"
printf '%s' '{"base":"b","goal":"d","id":"g","profile":"makoto-linear/4","translation":"direct","weights":[[1]]}' > "$tmp/receipt"
"$driver" observe row "$tmp/trace" "$tmp/receipt" > /dev/null
for edit in '.trace.id="other"' '.trace.expected.goal="wrong"' '.goal.binders=[]' \
            '.trace.dags[0].included=[true]' '.trace.dags[0].columns|=reverse' \
            '.trace.dags[0].branches=[]' '.trace.weights=[[0]]' '.trace.selector="bounds"'; do
    jq -c "$edit" "$tmp/trace" > "$tmp/bad"
    reject "$driver" observe row "$tmp/bad" "$tmp/receipt"
done
cat "$tmp/receipt" > "$tmp/bad"
printf ' ' >> "$tmp/bad"
reject "$driver" observe row "$tmp/trace" "$tmp/bad"

# Derive the changed bytes and independently recompute the two labels.
jq -cn '
    [range(1;17)|{id:("g"+tostring),evidence:("sha256:"+("0"*62)+("0"+tostring)[-2:])}] as $rows |
    {header:{obligations:$rows}, base:"b0", certificates:([$rows[] |
        {key:.evidence,value:{id:.id,base:"b1",prepared:true,weights:[[.id]]}}]|from_entries)}' > "$tmp/witnesses"
for pair in $(jq -r '.changes[]|join("=")' "$here/observations.json"); do
    name=${pair%=*}
    pos=${pair#*=}
    jq -Sc --arg name "$name" --argjson pos "$pos" '.+{name:$name,position:$pos}' "$tmp/witnesses" > "$tmp/edit"
    "$driver" observe edit "$tmp/edit" "$tmp/empty" > "$tmp/changed"
    evidence=$({ printf 'makoto.evidence.v1\0'; jq -jr '.data' "$tmp/changed"; } | shasum -a 256 | cut -d ' ' -f 1)
    manifest=$({ printf 'makoto.ofuda.v1\0'; jq -Scj '.header' "$tmp/changed"; } | shasum -a 256 | cut -d ' ' -f 1)
    jq -e --arg evidence "sha256:$evidence" --arg manifest "sha256:$manifest" --argjson pos "$pos" '
        .control.ofuda==$manifest and .control.evidence==$evidence and .control.exit==1
        and .header.obligations[$pos-1].evidence==$evidence
        and .control.goal==.header.obligations[$pos-1].id
        and [.control.errors[][0]]==["K0402","O0701","O0701","O0701"]' "$tmp/changed" > /dev/null
done
echo "Matched the receipt trace, direct DAG controls and both labels of all six changes."

# A multibyte statement, a placeholder inside the quoted statement and
# an ordered Ofuda fragment. Both hashes come from the independent printer.
jq -cn --rawfile header "$here/templates/linkHeader.lean.in" \
    --rawfile goal "$here/templates/linkGoal.lean.in" \
    --rawfile hash "$here/templates/linkHash.lean.in" \
    --rawfile fragment "$here/templates/linkFragment.lean.in" \
    '{templates:{Header:$header,Goal:$goal,Hash:$hash,Fragment:$fragment}}' > "$tmp/link"
cat > "$tmp/goal" <<'JSON'
{"index":1,"item":{"digest":"sha256:bdcaacf1969e7c4007d14d5df24cc4d2837a7336d7791ce636d6daabee99e4e0","statement":"∀ x : Int, x = x ∧ \"あ🌸 @7@\" = \"あ🌸 @7@\""},"manifest":{"definitions":"D","toolchain":{"prelude":"P"}},"position":17,"stem":""}
JSON
"$driver" link goal "$tmp/link" "$tmp/goal" > "$tmp/lean"
test "$(shasum -a 256 "$tmp/lean" | cut -d ' ' -f 1)" = \
    b7395de5d8bea2acacbbcc3242e0ab5d1ee2ba7894246d385a8874a86e477b79
for edit in '.item.statement += " "' '.manifest.definitions="E"' '.manifest.toolchain.prelude="Q"'; do
    jq -c "$edit" "$tmp/goal" > "$tmp/changed"
    reject "$driver" link goal "$tmp/link" "$tmp/changed"
done
printf '%s' '{"fields":{"a":1,"b":false,"c":[null,"string",7]},"index":"1","name":"Pre"}' > "$tmp/part"
"$driver" link fragment "$tmp/link" "$tmp/part" > "$tmp/lean"
test "$(shasum -a 256 "$tmp/lean" | cut -d ' ' -f 1)" = \
    7c7e87b51d8d6268a3f9c69a9f4c603b28199c9ee84d89437c25f0c3738faae6
for edit in '.fields=-1' '.fields.c[0]="é"' '.fields.a=-1'; do
    jq -c "$edit" "$tmp/part" > "$tmp/changed"
    reject "$driver" link fragment "$tmp/link" "$tmp/changed"
done
echo "Matched the identity proof statement and ordered serialization fragment."
