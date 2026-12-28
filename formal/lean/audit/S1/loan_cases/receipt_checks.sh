# Run from check.sh. One synthetic scalar goal exercises the aggregate
# carrier, a quantified premise, two signed limbs and a zero-weight row.
plan=$here/receipts.json
"$exe" receipts "$plan" "$here/Audit.lean.in" > audit
matches audit c7e55fd0da1457908e9c77d1c1ba2da402167ffb8d5899f09908813016188f0e
for edit in 'del(.modules[1])' '.targets[0]=.targets[1]' '.check=.controls'; do
    jq "$edit" "$plan" > bad
    reject receipts bad "$here/Audit.lean.in"
done
mkdir arith.evidence
key=0000000000000000000000000000000000000000000000000000000000000000
jq -nc --arg key "sha256:$key" '{base:"B",obligations:[range(27)|{evidence:$key}]}' > arith.ofuda
jq -nc '{goals:[range(27)|{id:"proof",digest:"D",binders:["x","p"],carriers:["Int",["list","Int"]],
    hyps:[1,2],statement:"∀ x p, x > 0 → (∀ n, n = n) → x > 0"}]}' > inventory.json
printf 'defs\n' > definitions.txt
jq -ncS '[range(27)|{kernel:"K",id:"proof",digest:"D",selector:"direct",definitions:"defs\n",
    expected:{base:"B",goal:"D",id:"proof",profile:"makoto-linear/3"},
    statement:"∀ x p, x > 0 → (∀ n, n = n) → x > 0",
    goal:{binders:[["x","Int"],["p","List MakotoPkg.m_main.T_Pair"]],hyps:["x > 0","∀ n, n = n"],
          statement:"∀ x p, x > 0 → (∀ n, n = n) → x > 0",claim:"x > 0"},
    weights:[[7,0]],branches:[[["-18446744073709551617","2","0"],["1","0","1"]]],
    calls:[{op:"contradiction",columns:3,cells:[1,1,1,0,2,0,0,0,0],weights:[7]}]}
    |.dags=[{goal,branches,included:[true,false],columns:[0,1]}]]' > traces
printf '%s' '{"base":"B","goal":"D","id":"proof","profile":"makoto-linear/4","translation":"direct","weights":[[7,0]]}' > arith.evidence/"$key"
"$exe" literal_suffix inventory.json "$here/ReceiptClaims.lean.in" > literal
matches literal a52bb5e980b83ece1fe9285760f61e7e64aa43729d0243ca6c319ee02203d6e9
jq 'del(.goals[1])' inventory.json > bad
reject literal_suffix bad "$here/ReceiptClaims.lean.in"
replay=$here/ReceiptReplay.lean.in
row=$here/ReceiptRow.lean.in
"$exe" issued arith.ofuda inventory.json definitions.txt traces arith.evidence "$replay" "$row" > observed
matches observed 4f4c8bc822b501abba5c96e30a0547cfb53538f022ab465eaa7ad799c0b57223
for edit in 'del(.[1])' '.[0].kernel="P"' '.[17].expected.profile="makoto-linear/4"' \
    '.[26].selector="other"' '.[16].id="missing"' '.[16].definitions="changed"' \
    '.[16].calls[0].cells[1]=0' '.[16].calls[0].weights=[1]' '.[16].calls[0].columns=2' \
    '.[16].dags[0].included[1]=true' '.[16].dags[0].columns=[1,0]' \
    '.[16].goal.claim="false"|.[16].dags[0].goal=.[16].goal' \
    '.[16].goal.binders[1][1]="Int"|.[16].dags[0].goal=.[16].goal' \
    'del(.[16].branches[0][1][0])|.[16].dags[0].branches=.[16].branches' \
    '.[16].branches[0][1][1]="-0"|.[16].dags[0].branches=.[16].branches' \
    '.[16].branches[0][1][1]="170141183460469231731687303715884105728"|.[16].dags[0].branches=.[16].branches'; do
    jq -cS "$edit" traces > bad
    reject issued arith.ofuda inventory.json definitions.txt bad arith.evidence "$replay" "$row"
done
# The smaller release keeps the scalar part of each row. Authenticate
# its combined evidence key as well as comparing the exact file bytes.
"$exe" weights "$here/weights.json" "$here/Audit.lean.in" > weight_audit
"$exe" walk "$here/weights.json" "$here/Weights.lean.in" >> weight_audit
matches weight_audit 518626921548f00325bc88bdbb1d52bf39dc1624d1780b0c5979d9a40248c386
tag=$({ printf 'makoto.evidence.v1\000'; cat arith.evidence/"$key"; } | shasum -a 256 | cut -d' ' -f1)
cp arith.evidence/"$key" arith.evidence/"$tag"
jq -c --arg tag "sha256:$tag" '.obligations=.obligations[:24] | .obligations[].evidence=$tag' arith.ofuda > combined
jq -c '.goals=.goals[:24]' inventory.json > all
jq -cS '.[:8]|map(.branches[0][1][0]="0"|.dags[0].branches=.branches)' traces > suffix
jq -cS 'map({kernel,branches:[[.branches[0][0][:2]]]})' suffix > prior
template=$here/WeightRow.lean.in
"$exe" project combined all definitions.txt suffix arith.evidence "$template" prior > weights
jq -e 'length==8 and all(.[];
   .[0].branches==[{columns:3,projected_columns:2,rows:2,projected:1,dropped:[1],selected:1}])
   and (.[0][1]|contains("namespace Row17")) and (.[7][1]|contains("namespace Row24"))' weights > /dev/null
for edit in '.[1].kernel="changed"' '.[5].branches[0][0][0]="0"' 'del(.[2].branches[0][0])'; do
    jq -cS "$edit" prior > bad
    reject project combined all definitions.txt suffix arith.evidence "$template" bad
done
jq -cS '.[0].branches[0][1][0]="1"|.[0].dags[0].branches=.[0].branches' suffix > bad
reject project combined all definitions.txt bad arith.evidence "$template" prior
jq -c '.obligations=.obligations[:24]' arith.ofuda > bad
reject project bad all definitions.txt suffix arith.evidence "$template" prior
echo 'Matched all eight scalar projections. Rejected changed rows, evidence keys and reference traces.'
printf '\n' >> arith.evidence/"$key"
reject issued arith.ofuda inventory.json definitions.txt traces arith.evidence "$replay" "$row"
jq '(.modules|map({key:.,value:"file"})|from_entries) as $files |
    {inputs:{modules:$files},logs:($files|map_values([])),assumptions:["Audited 77 theorem declarations."]}' "$plan" > report
jq '.inputs' report > expected
test "$("$exe" record "$plan" expected report)" = ok
reject archive "$plan" expected report
for edit in '.inputs.bad=0' '.assumptions=[]' 'del(.logs.LoanNestedClaims)'; do
    jq "$edit" report > bad
    reject record "$plan" expected bad
done
echo 'Matched literal statements, signed matrix replay and 77 audit targets. Rejected altered receipts and calls.'
