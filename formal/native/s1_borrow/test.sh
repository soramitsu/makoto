#!/usr/bin/env bash
# No release credentials, archived executable or Lean installation needed.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
s1=$here/../../lean/audit/S1
model=$s1/nested_loan/observer
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [[ $# == 0 ]]; then
    bin=$(sh "$s1/service_build.sh" s1_borrow "$tmp/build")
else
    bin=$(cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
fi
cd "$tmp"
reject() {
    local rc=0
    "$bin" "$@" >partial 2>message || rc=$?
    [[ $rc == 1 && ! -s partial && -s message ]]
}

"$bin" identities "$model/observations.json" >actual
jq -cjS '{compiler,harness}' "$model/observations.json" >expected
cmp expected actual
"$bin" config "$model" >cert
"$bin" link-config "$model" >links
jq -e '(.templates|length)==7 and .templates.Index != null' cert >/dev/null
jq -e '(.templates|length)==14 and .templates.Goal != null' links >/dev/null
reject config .

# Exactly one release/verify event is required. Progress events do not
# identify the output, and a second release must never replace the first.
printf '%s' '{"artifact":"a","kind":"release","obligations":16,"ofuda":"b","reviewed":false}' >expected
printf '%s\n' '{"kind":"progress"}' >events
jq -c '. + {elapsed:1}' expected >>events
"$bin" release events >actual
cmp expected actual
reject verify events
cat events events >duplicated
reject release duplicated
printf '%s' '{"errors":[["K0402","changed proof"]],"goal":"obligation"}' >expected
echo '{"kind":"diagnostic","severity":"error","code":"K0402","message":"changed proof"}' >events
[[ $("$bin" diagnostics expected events) == obligation ]] || exit 1
sed 's/K0402/K9999/' events >wrong
reject diagnostics expected wrong
echo '{"kind":"verify","outcome":"accepted"}' >>events
reject diagnostics expected events

mkdir job
echo '{"v":1}' >job/0.json
echo '{"v":2}' >job/1.json
printf '%s' '[{"v":1},{"v":2}]' >expected
"$bin" array job 2 >actual
cmp expected actual
reject array job 3
gzip -n -9 -c expected >stream
"$bin" gzip stream expected Linux >linux.gz
"$bin" gzip stream expected Darwin >darwin.gz
for member in linux.gz darwin.gz; do
    "$bin" expand "$member" >raw
    cmp raw expected
done
reject gzip stream actual.missing Linux
reject gzip stream job/1.json Darwin
head -c 18 stream >short.gz
reject expand short.gz

# Require signed rows, exact host invocations and witness weights to
# agree before sharing the four kernel reductions across the six cases.
jq -ncS '[range(6) | {base:"b",rows:[range(16) | {cert:{weights:[[1]]},
    calls:[{weights:[1]}],matrices:[[[1]]],data:"00",goal:{hyps:[1]}}]}]' |
    tr -d '\n' >cases
"$bin" common job cases >hyps
[[ $(cat hyps) == '[1]' ]] || exit 1
"$bin" generate job cases >tags
jq -e 'length==6 and .[5][0]==5 and (.[5][1]|length)==16' tags >/dev/null
jq -e '.group==3 and (.rows|length)==16' job/3.runs >/dev/null
for change in '.[4].rows[5].cert.weights[0][0]=2' '.[3].rows[3].matrices[0][0][0]=2' \
              '.[1].rows[0].calls=[]' 'del(.[5])' 'del(.[4].rows[8])'; do
    mkdir changed
    jq -cjS "$change" cases >bad
    reject common changed bad
    rmdir changed
done

# Keep the order of stages independent of alphabetical import order.
mkdir tree tree/Makoto
printf 'B\nA\n' >stages
printf '%s' '{"Makoto.Test":"def sample := 4\n"}' >job/B
printf '%s' '{"Case":"import Makoto.Test\n"}' >job/A
printf 'def sample := 4\n' >tree/Makoto/Test.lean
printf 'import Makoto.Test\n' >tree/Case.lean
"$bin" groups job stages >actual
printf '%s' '[["Makoto.Test",0,"def sample := 4\n"],["Case",1,"import Makoto.Test\n"]]' >expected
cmp expected actual
"$bin" inventory job stages >expected
"$bin" compare job stages tree >actual
cmp expected actual
echo '-- changed' >>tree/Case.lean
reject compare job stages tree
cp job/A job/B
reject inventory job stages
printf '%s' '{"../Case":"bad"}' >job/B
reject groups job stages

"$bin" vm "$model/observations.json" >vm-entries
"$bin" labels "$model/observations.json" >vm-labels
[[ $(wc -l <vm-labels) -eq 6 ]] || exit 1
cut -d' ' -f2 vm-entries >actual
cmp vm-labels actual
jq 'del(.ofuda[0])' "$model/observations.json" >short
reject vm short
jq '.ofuda[0]="A"' "$model/observations.json" >short
reject labels short
printf '%s' '{"stages":{"raw_parts":{},"prefix":{}},"names":[]}' >job/link-output
reject stages job

# Only the matching version, replay log and optional report may remain.
mkdir proof
printf '%s' '{"payload_bytes":17}' >job/tag-summary
printf '%s' '["Test.one"]' >job/tag-names
printf '%s' '{}' >job/tag-inventory
printf 'Lean (version 4.30.0, fixture)\n' >proof/version.log
echo tested >proof/modules.log
"$bin" tag-report job proof >proof/report.json
jq -e '.conclusions==["Test.one"] and (.files|keys)==["modules.log","version.log"]' proof/report.json >/dev/null
touch proof/extra
reject tag-report job proof
rm proof/extra
echo 'Lean (version 4.29.0, fixture)' >proof/version.log
reject tag-report job proof
for cmd in borrow_certificate borrow_certificate_link; do
    script=$s1/nested_loan/$cmd.sh
    bash "$script" --help >/dev/null
    if bash "$script" --bundle . --jobs 3 >/dev/null 2>&1; then exit 1; fi
    if bash "$script" --bundle . --replay --save nowhere >/dev/null 2>&1; then exit 1; fi
done
# Flat has one collapsed bounds row and two direct rows. Keep the direct
# matrices unchanged and request independent replay for every host call.
mkdir -p sample/arith.evidence sample-job
printf 'defs' >sample/definitions.txt
for mode in bounds direct; do
    jq -cnSj --arg mode "$mode" '{id:"g",goal:"d",weights:[[1]],translation:$mode}' >ticket
    key=$({ printf 'makoto.evidence.v1\000'; cat ticket; } | shasum -a 256 | cut -d' ' -f1)
    cp ticket "sample/arith.evidence/$key"
    printf 'sha256:%s' "$key" >"$mode.key"
done
jq -cnSj --rawfile b bounds.key --rawfile d direct.key \
    '{base:"B",obligations:[{evidence:$b},{evidence:$d},{evidence:$d}]}' >sample/arith.ofuda
jq -cnSj '{goals:[range(3)|{id:"g",digest:"d",statement:"True",binders:["x"]}]}' >sample/inventory.json
jq -cnSj '[range(3) as $i |
    (if $i==0 then [[["-1"]]] else [[["2","-3"]]] end) as $m |
    {goal:{statement:"True",binders:[["x","Int"]]},id:"g",digest:"d",definitions:"defs",
     statement:"True",expected:{},selector:(if $i==0 then "bounds" else "direct" end),
     branches:$m,calls:[{row:$i}],dags:[{branches:$m}],weights:[[1]],kernel:{version:1}}]' >flat
printf '{"version":1}' >sample-job/expected-kernel
cp flat sample-job/observed
"$bin" samples sample-job sample "$model/observations.json" Flat >selectors
[[ $(cat selectors) == '[["g","bounds"],["g","direct"],["g","direct"]]' ]] || exit 1
[[ $(cat sample-job/calls) == 3 && -e sample-job/0.packet && ! -e sample-job/1.packet ]] || exit 1
[[ $(cat sample-job/1.matrix) == '{"rows":[[2,-3]],"weights":[1]}' ]] || exit 1
[[ $(cat sample-job/2.expected) == '{"row":2}' ]] || exit 1
for change in '.[0].kernel.version=2' '.[0].digest="wrong"' '.[1].dags[0].branches=[]' \
    '.[1].weights=[[2]]' '.[2].goal.binders[0][0]="y"' '.[2].calls=[]' 'del(.[2])'; do
    dst=$(mktemp -d "$tmp/trial.XXXXXXXX")
    cp sample-job/expected-kernel "$dst/"
    jq -cSj "$change" flat >"$dst/observed"
    reject samples "$dst" sample "$model/observations.json" Flat
done
audit=$s1/loan_lengths.sh
bash "$audit" --help >/dev/null
for option in --summaries --export-sources=src --compiler=missing; do
    if bash "$audit" --bundle . --artifacts . --forward --report out "$option" >/dev/null 2>&1; then exit 1; fi
    [[ ! -e out && ! -e src ]] || exit 1
done
echo 'Checked nested-loan events, gzip, shared reductions, proof inventories, report files and refusals.'
