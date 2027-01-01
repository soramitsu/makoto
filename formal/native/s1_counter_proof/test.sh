#!/usr/bin/env bash
# Exercise report and source binding without any historical release bytes.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
s1=$here/../../lean/audit/S1
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ $# = 0 ]]; then
    bin=$(sh "$s1/service_build.sh" s1_counter_proof "$work/build")
else
    bin=$(cd "$(dirname "$1")" && pwd -P)/$(basename "$1")
fi
cd "$work"
reject() {
    local rc=0
    "$bin" "$@" >partial 2>error || rc=$?
    [[ $rc = 1 && ! -s partial ]]
}

plan=$s1/loan_cases/unified.json
mkdir job logs
echo '{"Parent":"theorem parent : True := trivial\n"}' >pool
"$bin" assemble "$plan" "$s1" pool job >job/all
printf '%s\n' Parent CounterMatrices CounterMatrixSource CounterMatrixPacket Unified >job/closure
[[ $("$bin" partition job) = "1 4" ]] || exit 1
jq -ce 'keys == ["Parent"]' job/prior >/dev/null
echo '{"Unified":"foreign"}' >collision
mkdir duplicate missing
reject assemble "$plan" "$s1" collision duplicate
cp job/{all,proof} missing/
sed '/^CounterMatrixPacket$/d' job/closure >missing/closure
reject partition missing
echo 'Parent' >>missing/closure
reject partition missing

# Preserve VM order for two-digit ordinals, even when the checked JSON
# object writer sorts release names lexicographically.
jq -nc '[range(37) as $i | ["pkg\($i)", "/evidence tree/\($i)"]]' >job/folders
"$bin" folders job/folders >paths
[[ $(wc -l <paths) = *37 && $(sed -n '11p' paths) = '/evidence tree/10' ]] || exit 1
for edit in '.[4][0] = .[2][0]' '.[4][1] += "\n"' 'del(.[1])'; do
    jq "$edit" job/folders >bad
    reject folders bad
done
jq -nc '
  {proof:{CounterMatrices:"a",CounterMatrixSource:"b",CounterMatrixPacket:"c",Unified:"d"},
   packages:([range(37) as $i |
      {key:"pkg\($i)",value:{
        core:"core\($i)", ofuda:"manifest\($i)", accepted:($i<34),
        route:(if $i<12 then "scalar" elif $i<29 then "ownership" else "aggregate" end),
        functions:(3+(if $i<3 then 1 else 0 end)),
        receipts:(7+(if $i>=23 then 1 else 0 end)),
        payloads:([range(if $i>=23 then 8 else 7 end) as $j |
          {key:"item\($j)",value:"file\((if $j<7 then $i*7+$j else $i end)%245)"}] | from_entries)
      }}]|from_entries)}' >input
cp input job/inputs
jq -c '.proof | map_values([])' input >logs/replay
printf 'Audited unified\nAudited matrices\n' >logs/assumptions
printf 'Verified one\nVerified two\nVerified three\n' >logs/dependencies
jq -r '.packages[] | "\(if .accepted then .route else "mixed" end) \(.receipts) \(.functions) 4 rejected edits"' input >logs/controls
"$bin" body "$plan" job logs >report
jq -e '.verdicts.pkg34 == "mixed 8 3 4 rejected edits" and (.verdicts | length) == 37' report > /dev/null
digest=$(shasum -a 256 report | cut -d' ' -f1)
jq --arg pin "$digest" '.pin = $pin' "$plan" >sample
[[ $("$bin" verify sample job report) = "$digest" ]] || exit 1
echo >>report
reject verify sample job report
for edit in '.packages.pkg8.core = .packages.pkg7.core' \
            '.packages.pkg8.ofuda = .packages.pkg7.ofuda' \
            '.packages.pkg0.payloads.item0 = "extra"' \
            '.packages.pkg33.accepted = false' \
            '.packages.pkg4.route = "ownership"'; do
    jq "$edit" input >job/inputs
    reject body "$plan" job logs
done
cp input job/inputs
cp logs/controls saved
sed '1d' saved >logs/controls
reject body "$plan" job logs
sed '1s/scalar/aggregate/' saved >logs/controls
reject body "$plan" job logs
cp saved logs/controls
echo "Verified extra" >>logs/dependencies
reject body "$plan" job logs
echo 'Matched unified proof members and VM order. Rejected collisions, changed packages, observations and replay logs.'

# The aggregate contains two partly overlapping parent closures. An
# identical import is allowed, a different definition never is.
echo '{"Parent":"theorem parent : True := trivial\n","Other":"import Parent\n"}' >more
"$bin" merge pool more >combined
jq -e 'keys == ["Other","Parent"]' combined >/dev/null
echo '{"Parent":"changed"}' >conflict
reject merge pool conflict
mkdir aggregate
"$bin" assemble "$s1/loan_cases/aggregate.json" "$s1" combined aggregate >aggregate/all
jq -r 'keys[]' aggregate/all >aggregate/closure
[[ $("$bin" partition aggregate) = "2 12" ]] || exit 1

# OpenLoans requires the complete parent. A generated example must never
# replace a static module, add a new name or hide an unused parent.
plan=$s1/loan_cases/open_loans.json
mkdir loans bad-loans
jq '(.modules - .proofs) | map({key:.,value:"import Parent\n"}) | from_entries' "$plan" >loans/generated
"$bin" assemble "$plan" "$s1" pool loans >loans/all
jq -r 'keys[]' loans/all >loans/closure
[[ $("$bin" partition loans) = "1 24" ]] || exit 1
for edit in 'del(.OpenLoansCase0)' '.OpenLoans = "import Parent"' '.Other = "unused"'; do
    jq "$edit" loans/generated >bad-loans/generated
    reject assemble "$plan" "$s1" pool bad-loans
done
cp loans/{all,proof} bad-loans/
grep -vx Parent loans/closure >bad-loans/closure
reject partition bad-loans

# Exercise the release reader with synthetic packets, including spaces
# in the path and out-of-order scan results.
mkdir census
printf 'Second\0First\0' >census/fixtures
printf 'nested/path\0' >census/dispatch
echo '{"fixtures":{"First":1,"Second":1},"dispatch":{"nested/path":1}}' >small
for name in 'a tree/First' 'a tree/Second' 'b/nested/path'; do
    mkdir -p "$name/arith.evidence"
    echo "$name" >"$name/core.json"
    echo manifest >"$name/arith.ofuda"
    echo receipt >"$name/arith.evidence/new"
done
"$bin" census small census 'a tree' b >commands
[[ $(head -1 commands) = fixtures/First ]] || exit 1
jq -e '.fixtures[0] == ["First","a tree/First",["new"]]' census/listing >/dev/null
for changed in extra absent repeat receipt; do
    mkdir "$changed"
    cp census/{fixtures,dispatch} "$changed/"
    case $changed in
        extra) printf 'Other\0' >>"$changed/fixtures" ;;
        absent) printf 'First\0' >"$changed/fixtures" ;;
        repeat) printf 'First\0First\0' >"$changed/fixtures" ;;
        receipt) touch b/nested/path/arith.evidence/extra ;;
    esac
    reject census small "$changed" 'a tree' b
done

# Verify route, declaration, receipt and distinct-payload totals. The
# three dispatch exclusions have their own disjoint count requirements.
jq -nc '[range(37) as $i |
    [(if $i<12 then "scalar/p\($i)" elif $i<29 then "loans/p\($i)"
      elif $i<34 then "dispatch/p\($i)" else
        ["dispatch/combined","dispatch/nested","dispatch/canonical/release"][$i-34] end),
     "packets/\($i)"]]' >releases
for ((i=0; i<37; i++)); do
    folder=packets/$i
    mkdir -p "$folder/arith.evidence"
    printf '%s' "$i" >"$folder/arith.ofuda"
    if (( i < 34 )); then
        functions=$((2 + (i < 25)))
        receipts=$((5 + (i < 23)))
    else
        functions=7
        receipts=$((26 + (i > 34)))
    fi
    jq -nc --arg id "$i" --argjson n "$functions" '{id:$id,fns:[range($n+5)]}' >"$folder/core.json"
    for ((j=0; j<receipts; j++)); do
        if (( i < 34 )); then payload=$(((5*i+j)%165))
        else payload=$((200 + i*30 + j))
        fi
        echo "$payload" >"$folder/arith.evidence/$j"
    done
done
"$bin" inventory releases >inventory
jq -e 'length == 37 and ([.[] | select(.accepted)] | length) == 34 and
    ([.[].receipts] | add) == 273 and ([.[].functions] | add) == 114' inventory >/dev/null
cp packets/0/core.json packets/1/core.json
reject inventory releases
echo 'Matched ownership and aggregate imports, checked package inventories and refused conflicting sources.'
