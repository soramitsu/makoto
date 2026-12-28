#!/bin/sh
set -eu

here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/binding_tables
else
    bin=$1
fi
cd "$temp"
reject() {
    if "$bin" "$@" >out 2>err || [ -s out ]; then
        echo "Unexpected acceptance of $*" >&2
        exit 1
    fi
    grep -q 'invalid binding table' err
}
matches() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}
# Expected file hashes come from the independent Python drivers.
jq -cn '([range(662)|[.,.%216,0,["datasize","pairs","a","aa"][.%4]]]
    +[range(59)|[.,.,1,"position"]])' > requests
cat >programs <<'LEAN'
def u0 : Formula := .base a44 (by rfl)
def u1 : Formula := .helper ExecutionHelpers.rule7
def u2 : Formula := .scalar Scalar.Corpus.shape82
def u3 : Formula := .scalar Scalar.Corpus.shape34
def u4 : Formula := .base a205 (by rfl)
def u5 : Formula := .base a236 (by rfl)
def u6 : Formula := .base a251 (by rfl)
LEAN
awk 'BEGIN {
   for(i=0;i<31;i++) printf "def u%d : Formula := .writes ExecutionWrites.t%d\n",i+7,i
   for(i=0;i<4817;i++) printf "  ([],[u%d,u%d]),\n",i%38,(i+1)%38
}' >>programs
cat >shapes <<'LEAN'
def shape82 : Shape := ⟨.any, fun e allowed => number 123 (by decide)⟩
def shape34 : Shape := ⟨.any, fun e allowed => number (f allowed) (by decide)⟩
LEAN
w=$here/witnesses.json
t=$here/ArgumentRows.lean.in
"$bin" arguments requests programs shapes "$w" "$t" > actual
matches actual 2044ce0574ca73448a9b16777e83c13b926fe5d4f00a854eb269fbe9589480c5
for edit in 'del(.[-1])' '.[0]=.[1]' '.[0][1]=4817' '.[0][2]=2' '.[0][3]="bad name"' '.[0][0]=-1'; do
    jq -c "$edit" requests > bad
    reject arguments bad programs shapes "$w" "$t"
done
for edit in 's/rule7/rule8/' 's/base a44/base a45/' 's/t30$/t29/' '$d' 's/u37 :/u36 :/'; do
    sed "$edit" programs > bad
    reject arguments requests bad shapes "$w" "$t"
done
sed 's/shape34/shape33/' shapes > bad
reject arguments requests programs bad "$w" "$t"
echo 'Matched 721 arguments and rejected altered programs, calls and scalar definitions.'

jq -n '{values:["Constraint_NONE","Constraint_Nop","Constraint_Allowed"],
    rules:([range(6)|{key:("Unpredictable_"+tostring),value:"Constraint_Allowed"}]|from_entries),
    fallback:"Constraint_NONE"}' > policy
awk 'BEGIN {for(i=0;i<7;i++) printf "%s(\"zUnpredictable_%d\",0)",i?",":"",i;print ""}' > decode
awk 'BEGIN {for(j=0;j<2;j++){
    for(i=1;i<6;i++)printf "%s(\"zUnpredictable_%d\",0)",(i>1?",":""),i; print ""}}' > execute
jq -r '.[0]' "$here/choice.json" >>execute
"$bin" policy policy decode execute "$here/choice.json" > actual
head -n 1 actual > rows
matches rows fb1e1bb1500f8753e01c2d588f063f8a3100bb4fad550e36fc11492b3fe69cf2
size=$(sed -n 2p actual)
tail -n +3 actual | head -c "$size" > dec
tail -n +3 actual | tail -c "+$((size+1))" > exe
matches dec 5dd8b4dcc02fd0295c6b61ebeaf22c0ac4c1b6a6633e9986dc80b4dd1f31beb2
matches exe d7be6c88e741e2f1cec58d31d432fa51d56c166d202deb5e1aa446dadd2aa0b1
for edit in '1s/_1/_0/' 's/_1/_2/g' 's/_5/_8/g' 's/theorem chosen/theorem other/' '1d'; do
    sed "$edit" execute > bad
    reject policy policy decode bad "$here/choice.json"
done
jq 'del(.rules.Unpredictable_1)' policy > bad
reject policy bad decode execute "$here/choice.json"
echo 'Matched independent decoder and execution replies and rejected conflicting choices.'
