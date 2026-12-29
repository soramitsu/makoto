#!/bin/sh
# Portable checks with small input fragments. No archived compiler or Lean required.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
s1=$here/../../lean/audit/S1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
bin=${1:-}
if [ -z "$bin" ]; then bin=$(sh "$s1/service_build.sh" s1_scalar "$tmp"); fi
t=$here/templates
reject() {
    if "$bin" "$@" >"$tmp/unexpected" 2>"$tmp/error"; then
        echo "Unexpected scalar acceptance in $1" >&2
        exit 1
    fi
    test ! -s "$tmp/unexpected"
    grep -q '^Invalid scalar receipt proof inputs' "$tmp/error"
}
: >"$tmp/empty"
printf abc >"$tmp/text"
test "$("$bin" chunks "$tmp/text")" = 'List.flatten [[97, 98, 99]]'
test "$("$bin" chunks "$tmp/empty")" = 'List.flatten []'
reject receipt "$tmp/text" 'sha256:ab'
reject modules entry
reject compiler "$tmp/text"

# Direct wire replay requires an exact cache pair. Only short replay
# tolerates a wholly absent unrelated prerequisite. Neither mode may
# use a cached receipt proof.
cache=$tmp/prior
fresh=$tmp/live
job=$tmp/direct
mkdir "$cache" "$fresh" "$job"
printf 'P P.lean\nCoreVCNativeGoal0 CoreVCNativeGoal0.lean\n' >"$job/order"
printf 'import Init\n' >"$fresh/P.lean"
printf 'import P\n' >"$fresh/CoreVCNativeGoal0.lean"
cp "$fresh"/*.lean "$cache/"
printf 'stale' >"$cache/CoreVCNativeGoal0.olean"
expected=$s1/render/fixtures/direct.json
reject direct-plan short "$cache" "$fresh" "$job" "$expected"
rm "$cache/P.lean"
reject direct-plan long "$cache" "$fresh" "$job" "$expected"
printf 'object' >"$cache/P.olean"
reject direct-plan short "$cache" "$fresh" "$job" "$expected"
printf 'changed' >"$cache/P.lean"
reject direct-plan short "$cache" "$fresh" "$job" "$expected"
cp "$fresh/P.lean" "$cache/"
"$bin" direct-plan long "$cache" "$fresh" "$job" "$expected" >"$job/jobs"
cmp "$cache/P.olean" "$fresh/P.olean"
test ! -e "$fresh/CoreVCNativeGoal0.olean"
test "$(cat "$job/jobs")" = 'CoreVCNativeGoal0 CoreVCNativeGoal0.lean CoreVCNativeGoal0.olean'
test "$("$bin" direct-report long "$job" "$expected")" = 'Kernel-rechecked 1 modules, reused 1 prerequisite modules.'
reject direct-publish "$tmp/text" "$tmp/text"
reject direct-roots invalid
test "$("$bin" direct-count "$t/minimum.json")" = 4
printf 'Makoto.S1.CoreVC.Calls.Distance' >"$job/witness"
test "$("$bin" direct-witness minimum "$job/witness")" = Makoto.S1.CoreVC.Calls.Sample
reject direct-witness minimum "$tmp/text"
reject direct-split "$tmp/empty" "$job" 0
printf '["inputs","goal"]' >"$job/split"
test "$("$bin" direct-split "$job/split" "$job" 0)" = goal
test "$(cat "$job/CoreVCNativeInputs0.lean")" = inputs
reject direct-split "$job/split" "$job" 0

# The counterexample depends on the goal, its ordinal, and the exact number
# of binders. Fake rendered terms suffice to check the packet boundaries.
example=$tmp/mixed
mkdir -p "$example/terms"
printf '{}' >"$example/core.json"
goal='{"id":"main::count#s4.precondition.1","binders":[1,2,3,4,5,6]}'
printf '{"goals":[{},{},{},%s]}' "$goal" >"$example/inventory.json"
"$bin" joined-terms "$example" "$example/terms" >"$example/render"
printf 'observed\n0\n1\n2\n3\n' >"$example/want"
cmp "$example/want" "$example/render"
grep -q '"mode":"core-inventory"' "$example/terms/observed.request"
grep -q '"mode":"core-row"' "$example/terms/3.request"
printf 'dummy' >"$example/terms/observed.term"
printf 'term' >"$example/terms/3.term"
printf 'term' >"$example/terms/2.term"
"$bin" joined-packet "$t" Strict "$example" "$example/terms" >"$example/refusal"
grep -Fq 'observed.goals[3]? = some bad' "$example/refusal"
for edit in 's/precondition/other/' 's/,6]/]/' 's/{},//'; do
    sed "$edit" "$example/inventory.json" >"$example/terms/inventory"
    reject joined-packet "$t" Strict "$example" "$example/terms"
done
reject joined-packet "$t" Unknown "$example" "$example/terms"

# Preserve the declaration order, even when the input numbers are sparse.
printf '%s\n' '{"mixedSource":{"binders":[[17,"Int"],[8,"Bool"]],"hyps":[true]}}' >"$tmp/trace"
printf '%s\n' '(.var 8)' '(.var 17)' >"$tmp/terms"
printf '[256,4096]' >"$tmp/limits"
"$bin" candidate "$t" 7 "$tmp/trace" "$tmp/terms" "$tmp/limits" >"$tmp/candidate"
grep -Fq 'Mixed.estimate Goal7.goal ws' "$tmp/candidate"
grep -Fq '[(0,.int), (1,.bool)]' "$tmp/candidate"
grep -Fq '[(.var 1)]' "$tmp/candidate"
grep -Fq 'wanted : RawGround.Raw := (.var 0)' "$tmp/candidate"
for edit in 's/17/8/' 's/Bool/Real/' 's/17/10/'; do
    sed "$edit" "$tmp/trace" >"$tmp/bad"
    reject candidate "$t" 7 "$tmp/bad" "$tmp/terms" "$tmp/limits"
done
reject candidate "$t" 7 "$tmp/trace" "$tmp/empty" "$tmp/limits"

# The manifest gives declaration order and the evidence directory gives
# lexical order. Each file must occur exactly once.
a=$(printf '%064d' 1)
b=$(printf '%064d' 2)
cat >"$tmp/doc" <<EOF
{"core":"sha256:$a","obligations":[{"id":"z","class":"a","evidence":"sha256:$b"},{"id":"f","class":"b","evidence":"sha256:$a"}]}
EOF
printf '{"count":2,"namespace":"Scalar"}' >"$tmp/config"
printf '%s\000%s\000' "$b" "$a" >"$tmp/names"
"$bin" published "$t" "$tmp/doc" "$tmp/config" "$tmp/names" >"$tmp/release"
grep -Fq "(\"$a\",proof1.bytes), (\"$b\",proof0.bytes)" "$tmp/release"
printf '%s\000%s\000' "$a" "$b" >"$tmp/names"
"$bin" published "$t" "$tmp/doc" "$tmp/config" "$tmp/names" >"$tmp/sorted"
cmp "$tmp/sorted" "$tmp/release"
printf '%s\000%s\000' "$a" "$a" >"$tmp/bad"
reject published "$t" "$tmp/doc" "$tmp/config" "$tmp/bad"
printf '%s\000%s' "$a" "$b" >"$tmp/bad"
reject published "$t" "$tmp/doc" "$tmp/config" "$tmp/bad"
printf 'extra\000' >>"$tmp/names"
reject published "$t" "$tmp/doc" "$tmp/config" "$tmp/names"

# Exercise the same staging and report assembly as a replay. Transcripts are
# controlled inputs. No generated proof or executable is trusted by this test.
tree=$tmp/tree
work=$tmp/work
mkdir -p "$tree/shared"
for table in minimum distance loop rec; do
    mkdir -p "$tree/$table" "$work/$table"
    printf 'proof %s\n' "$table" >"$work/$table/verified.lean"
    printf 'one\n\ntwo\n' >"$tree/$table/CoreVCNativePacket.log"
    echo ' audit ' >"$tree/$table/CoreVCNativePacket.audit"
    echo ' controls ' >"$tree/$table/CoreVCNativeExercise.result"
done
S1_SCALAR=$bin sh "$here/phase.sh" verified "$tree" "$work" 2 stage
for file in "$tree"/shared/*.lean; do echo 'checked' >"${file%.lean}.log"; done
printf '{"sources":{"a":"hash"},"reports":{}}' >"$tmp/cold"
"$bin" append verified "$tree" "$tmp/cold" "$tmp/cold" >"$tmp/report"
grep -q '"imports": 1' "$tmp/report"
test "$(grep -c '"audit": "audit"' "$tmp/report")" = 4
test "$(grep -c '"result": "controls"' "$tmp/report")" = 4
reject append automatic "$tree" "$tmp/report" "$tmp/cold"
reject validate verified "$tree" "$tmp/report" "$tmp/cold"
reject append verified "$tree" "$tmp/doc" "$tmp/cold"
echo changed >>"$tree/loop/CoreVCNativeExercise.lean"
reject append verified "$tree" "$tmp/cold" "$tmp/cold"
reject entry "$t" "$s1/entry_loop" "$tmp/doc" "$tmp"
reject entry-validate "$tree" "$tmp/report" "$tmp/doc"
echo 'Checked scalar proof generation, file order, nested report inputs and rejection controls.'
