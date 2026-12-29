# Sourced by check.sh. Exercise every forwarding operation on 256 inputs.
jq -cn '[range(5) as $s | range(256) as $x |
    [range(22)|($x+89*.)%256] as $start |
    [$s+5, [3,3,11,17,35][$s], 0, $start,
     ($start | if $s!=1 then .[10]=101 else . end |
               if $s!=0 then .[15]=197 else . end |
               if $s>=2 then .[2]=79 else . end)]]' > operations
matches operations 875e43b72346dbc4aedefc83a74f19fec744db1cb6db6cba5a8e7ab1f5cabe90
"$exe" effects operations > ordered
matches ordered 11f16ccdab5ae0f1481caa507e63faa20dad0e429b554a2033dbe4c8b7f2663b
for edit in 'del(.[0])' '.[257][0]=5' '.[512][1]+=1' '.[768][2]=1' \
            '.[100][3][3]+=1' '.[355][4][10]=101' '.[1279][4][2]=80'; do
    jq -c "$edit" operations > bad
    reject effects bad
done

# The return call uses the congruence selector. All expected issuer
# references in the shared length proof must change together.
printf 'start\n' > header
printf 'collapsed .bounds\n' > direct
printf 'witness4 ran4 witness4 firstUpper firstUpper collapsed .bounds\n' > returned
"$exe" forwarding header direct direct returned > proof
{
    cat header direct direct
    echo 'witness12 ran12 witness12 (finalWrite 1) (finalWrite 1) collapsed .congruence'
    echo 'end Makoto.S1.Loans.Nested.Borrow.Lengths.ForwardExample'
} > expected
cmp expected proof
sed 's/witness4/missing/' returned > bad
reject forwarding header direct direct bad
reject forwarding header direct header returned

# Bind a synthetic summary to the exact Core and witness bytes. Check both
# positive hypothesis paths, a direct length and the alias through a call.
mkdir evidence
printf '{}' > core
printf '3' > index
tagged() {
    { printf 'makoto.%s.v1\000' "$1"; cat "$2"; } | shasum -a 256 | cut -d' ' -f1
}
core_id=sha256:$(tagged core core)
for mode in bounds congruence; do
    jq -cn --arg mode "$mode" '{translation:$mode,weights:[[1]]}' > cert
    key=$(tagged evidence cert)
    mv cert "evidence/$key"
    jq -cn --arg core "$core_id" --arg evidence "sha256:$key" \
      '{core:$core,obligations:[range(16)|{id:"x",goal:"G",evidence:$evidence}]}' > manifest
    jq -cn --arg core "$core_id" --arg mode "$mode" '
        def len($i): ["app","Makoto.Seq.len",[["proj",["var",$i],"a"]]];
        (if $mode=="bounds" then 0 else 1 end) as $root |
        {core:$core,goals:[range(16)|{id:"x",digest:"G",binders:["x","y"],statement:"True",
         hyps:[["and",["eq",["var",0],["var",1]],["eq",len($root),["int","6"]]]],
         claim:["lt",["int","1"],len(0)]}]}' > inventory
    set -- "$here/Summary.lean.in" "$here/Ticket.lean.in"
    "$exe" summary index core inventory manifest evidence "$@" > proof
    grep -Fq 'Sequence.Certificates.Index3.accepted14' proof
    test "$(grep -Fc "collapsed .$mode" proof)" -eq 7
    case $mode in
        bounds) grep -Fq 'rw [h1.2]' proof ;;
        congruence) grep -Fq 'rw [h1.1,h1.2]' proof ;;
    esac
    for edit in '.goals[3].id="wrong"' '.goals[4].hyps=[]' '.goals[6].hyps+=.goals[6].hyps' \
                '.goals[10].claim[0]="gt"' '.goals[11].digest=""' 'del(.goals[12])'; do
        jq -c "$edit" inventory > bad
        reject summary index core bad manifest evidence "$@"
    done
    jq -c '.obligations[13].evidence="../escape"' manifest > bad
    reject summary index core inventory bad evidence "$@"
    printf '[]' > bad
    reject summary index bad inventory manifest evidence "$@"
    printf ' ' >> "evidence/$key"
    reject summary index core inventory manifest evidence "$@"
done

# Exercise the same file boundaries as a sample packet. The small Core
# value is for testing emission only. It is not a proof of this program.
mkdir -p Single/arith.evidence
cp core Single/core.json
: > Single/definitions.txt
jq -cSj --arg hash "$core_id" '{
  base:$hash, goal:$hash, id:"x", profile:"makoto-linear/4", translation:"bounds", weights:[[1]]
}' manifest > token
ref=$(tagged evidence token)
cp token "Single/arith.evidence/$ref"
jq -cSj --arg hash "$core_id" --arg ref "sha256:$ref" \
    '{core:$hash,obligations:[{id:"x",goal:$hash,evidence:$ref}]}' manifest > Single/arith.ofuda
jq -cSj --arg hash "$core_id" '
    .goals=[.goals[0]] | .goals[0].digest=$hash |
    .goals[0].hyps=[["eq",.goals[0].claim[2],["int","6"]]]' inventory > sample.json
cp sample.json Single/inventory.json
"$exe" lengths Single Single "$here" > Single.lean
matches Single.lean 7c681098bae531fa50d7ae08e69d0aecc3473e0932ddb93787512c58165ea280
reject lengths Deep Single "$here"
reject lengths Unknown Single "$here"
for edit in '.core="stale"' '.goals[0].id="bad"' '.goals[0].hyps=[]' \
    '.goals[0].claim[2][1]="wrong"' '.goals[0].hyps+=.goals[0].hyps'; do
    jq -cSj "$edit" sample.json > Single/inventory.json
    reject lengths Single Single "$here"
done
cp sample.json Single/inventory.json
printf ' ' >>"Single/arith.evidence/$ref"
reject lengths Single Single "$here"
"$exe" length-edits "$here/lengths/Single.mkt" Single > mutations
matches mutations 0e490805d126c1c8179f7f7a3dacae136c2192222fd3bcd17e7b566e44cf7ac1
"$exe" length-edits "$here/../LoanForward.mkt" Forward > mutations
matches mutations 516057b740816afc0b26233f028ee864baa42a3467c11febfda0760cbdbe8d33
reject length-edits "$here/lengths/Single.mkt" Forward
cat "$here/../LoanForward.mkt" "$here/../LoanForward.mkt" > twice
reject length-edits twice Forward

for stage in summaries forward; do
    plan=$here/$stage.json
    "$exe" "$stage" "$plan" "$here/Audit.lean.in" > audit
    "$exe" walk "$plan" "$here/Semantic.lean.in" > sweep
    case $stage in
        summaries)
            matches audit 7aec060bf6753bbe74b3b90bb30fe98458f0cb7802afd6436a9a9223bc2b36f9
            matches sweep b06a600dca379723076258f1dfc51b111d5b9ef835bb248d83ae1f8d8d107d5f ;;
        forward)
            matches audit c46e3f58b7c928e00ca782f495e54540fe3e6201c572411977a92be30685bd2c
            matches sweep 8d1f85b47b65487707f98bb5a7ebf7a7635d7f1e4134817bd2afa064818bc2e2 ;;
    esac
    jq 'del(.exclude[0])' "$plan" > bad
    reject walk bad "$here/Semantic.lean.in"
    jq -c '{extension:(.modules|map({key:.,value:"sha"})|from_entries)}' "$plan" > inputs
    jq -c '{inputs:., replay:(.extension|map_values([])),
        assumptions:["Audited 1 theorem declarations."],
        dependencies:["Visited 2 declarations. Excluded 12 dependencies. Control detected."]}' inputs > report
    "$exe" record "$plan" inputs report > verdict
    reject archive "$plan" inputs report
    for edit in '.assumptions=[]' '.dependencies[0]="Visited 2 declarations."' \
                '.replay|=map_values(["warning"])' '.inputs.extension={}'; do
        jq -c "$edit" report > bad
        reject record "$plan" inputs bad
    done
done
