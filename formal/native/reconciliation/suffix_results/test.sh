#!/bin/sh
# Use recorded Z3 replies and a sparse ARM64 fixture. Never execute image bytes.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/suffix_results
else
    bin=$(CDPATH="" cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
reject() {
    if "$bin" "$@" >out 2>err; then echo "unexpected success $*" >&2; exit 1; fi
    test ! -s out
}
change() {
    jq -c "$1" replies >changed
    reject report 1 changed image batch raw
}
cd "$dir"
gzip -dc "$here/fixtures/code.gz" >code
head -c 6108 code >raw
tail -c 1688 code >"batch"
printf 'scalar result fixture' >image
cp "$here/fixtures/observations.json" replies
"$bin" controls >plan
"$bin" plan 0 raw >plain
cmp plain plan
test "$(digest plan)" = b8f7fc9febce15250869f4b903edf33eddd74327958ca7423568959fe48c9c2a
"$bin" plan 1 raw >edits
test "$(digest edits)" = b121136614ef67079576a87d89c2da69510a3b3387b55f312706a12c3f91eabd
jq -e '(.claims|length)==16 and (.edits|length)==10 and (.carry|length)==2' edits >/dev/null
"$bin" report 1 replies image batch raw >actual
printf '\n' >>actual
cmp "$here/fixtures/report.json" actual
jq -c '.[7]=[]' replies >unmutated
"$bin" report 0 unmutated image batch raw >plain
jq -c 'del(.mutations)' actual >expected
printf '\n' >>plain
cmp expected plain
reject report 1 unmutated image batch raw
reject report 0 replies image batch raw
reject plan 2 raw
reject plan 1 batch
reject report 1 replies image image raw

# A stale edit or an unrelated verdict must never count as a rejection.
jq -r '.edits[][1]' edits | while read -r pc; do
    cp raw stale
    printf '\377' | dd of=stale bs=1 seek="$((4*pc))" conv=notrunc 2>/dev/null
    reject plan 1 stale
    test "$(cat err)" = 'stale result control'
    reject report 1 replies image batch stale
done
change '.[7][0][2]=false'
test "$(cat err)" = 'accepted scalar result mutation at 52'
change '.[7][9][3]=false'
test "$(cat err)" = 'counterexample before changed word'
change '.[7]|=reverse'
change '.[7][4][0]=0'
change '.[7][4][1]=1457'
change '.[7]+=.[7][0:1]'
change '.[4]|=reverse'
change '.[5][0][2][0]="unknown"'
change '.[5][10][2][1]="sat"'
change 'del(.[5][11][2][2])'
change '.[5][9][0]=1012'
change '.[5][15][0]=91'
change '.[6].paths["957->957"]+=1'
change '.[6].feasible_paths["91->91"]=0'
change '.[6].checked+=1'
change '.[6].unreachable-=1'
change '.[0]="unknown"'
change '.[3]=""'

# Check both universal carry identities independently where Z3 is installed.
if command -v z3 >/dev/null; then
    {
        echo '(set-logic QF_BV)'
        echo '(declare-const x (_ BitVec 64))'
        echo '(declare-const y (_ BitVec 64))'
        jq -r '.carry[][0]' plan | while read -r assertion; do
            echo '(push 1)'
            printf '%s\n' "$assertion" | sed 's/^(assert /(assert (not /;s/$/)/'
            echo '(check-sat)'
            echo '(pop 1)'
        done
    } >carry.smt2
    z3 carry.smt2 >proved
    printf 'unsat\nunsat\n' >expected
    cmp expected proved
fi
echo 'Checked 16 scalar result templates, 20 recorded verdicts and ten edits.'
