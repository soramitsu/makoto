#!/bin/sh
# Compare every step between the native readers with the requests and
# messages of the retired Python driver for one synthetic decoder and one
# synthetic routine. Needs jq.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
# sh can end with status 0 at an unset variable. Only a complete run
# sets the marker.
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/body_observations
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
names=$here/../decode_programs
cd "$here/fixtures"
n=0
same() {
    want=$1
    shift
    "$bin" "$@" >"$tmp/out"
    cmp "$want" "$tmp/out" >&2
    n=$((n+1))
}
refuse() {
    reason=$1
    shift
    status=0
    "$bin" "$@" >"$tmp/out" 2>"$tmp/err" || status=$?
    test "$status" = 1
    test ! -s "$tmp/out"
    test "$(cat "$tmp/err")" = "$reason"
    n=$((n+1))
}

same select.json select found.json sites.json
same paths.json paths "$names/enums.json" selected.json pairs.json
same collect.json collect targets.json selected.json answers.json pairs.json
same report.json report found.json pairs.json collected.json effects.json
same schedule.json controls edits.json targets.json found.json pairs.json collected.json
jq -c '.[4]' effects.json >"$tmp/nodes"
same "$tmp/nodes" nodes effects.json
"$bin" requests pairs.json collected.json >"$tmp/request"
jq -e --slurpfile a pairs.json --slurpfile b collected.json '. == [$a[0][1],$b[0][1]]' "$tmp/request" >/dev/null
refuse 'incomplete decode' forms collected.json
refuse '' paths "$names/enums.json" selected.json answers.json
sed 's/return result;/return result/' pairs.json >"$tmp/pairs"
refuse "expected ;, found ['}', '<end>']" paths "$names/enums.json" selected.json "$tmp/pairs"

# The edits of the definitions and their messages.
"$bin" kinds controls.json >"$tmp/kinds"
test "$(tr '\n' ' ' <"$tmp/kinds")" = 'decoder decoder decoder execution execution '
"$bin" trial "$names/enums.json" controls.json 0 >"$tmp/trial0"
"$bin" trial "$names/enums.json" controls.json 2 >"$tmp/trial2"
cat "$tmp/trial0" "$tmp/trial2" | jq -sc . | cmp trials.json - >&2
refuse 'unconsumed function text' trial "$names/enums.json" controls.json 1
refuse '' trial "$names/enums.json" controls.json 3
{
    printf '%s\n' "unequal execution requests ('execute_aarch64_instrs_branch_conditional_cond', (2, 18446744073708503040)) ('x', (2,))" 'next line' >"$tmp/reason"
    "$bin" refused controls.json 0 "$tmp/reason"
    printf 'unconsumed function text\n' >"$tmp/reason"
    "$bin" refused controls.json 1 "$tmp/reason"
    printf ' unsatisfied decoder precondition\ninvalid decoder formula, request or guard table\n' >"$tmp/reason"
    "$bin" refused controls.json 2 "$tmp/reason"
    "$bin" outcomes controls.json outcomes.json
} >"$tmp/messages"
cmp refusals.txt "$tmp/messages" >&2
"$bin" executions targets.json controls.json >"$tmp/request"
jq -e --slurpfile c controls.json '. == [$c[0][3:][] | [1,.[4],.[2],true,[]]]' "$tmp/request" >/dev/null
sed 's/"symbolic difference in branch"/[]/' outcomes.json >"$tmp/states"
refuse 'accepted edit swapped edges' outcomes controls.json "$tmp/states"
: >"$tmp/reason"
test "$("$bin" explained "$tmp/reason")" = '"invalid Core inputs"'

# Trees of single definitions agree with those of the paths.
jq -j '.[0][0][1][1]' pairs.json >"$tmp/c"
"$bin" statements "$tmp/c" >"$tmp/steps"
jq -c '.[2][0][1][2]' paths.json | cmp - "$tmp/steps" >&2
jq -c '[[true,.[0][0][1][1]],[false,.[0][0][1][0]]]' pairs.json >"$tmp/sources"
"$bin" forest "$tmp/sources" >"$tmp/steps"
jq -c '[.[2][0][1][2],.[2][0][0][2]]' paths.json | cmp - "$tmp/steps" >&2

# Bundles and local modules.
printf '%s\n' '{"HiddenRegisters":"def x := [(0x1, 0x2)]\ndef sites : List := [(0x10, 0x5400000f),\n (0x14, 0xffffffff)]"}' >"$tmp/base"
echo '[[16,1409286159],[20,4294967295]]' >"$tmp/want"
same "$tmp/want" sites "$tmp/base"
echo '{"SailTest":"table"}' >"$tmp/base"
echo true >"$tmp/want"
same "$tmp/want" tables found.json "$tmp/base"
echo '{"SailTest":"other"}' >"$tmp/base"
refuse 'trajectory uses different table SailTest' tables found.json "$tmp/base"
echo '{"Other":"table"}' >"$tmp/base"
refuse 'trajectory uses different table SailTest' tables found.json "$tmp/base"
printf 'function f' >"$tmp/sail"
refuse 'changed Sail definitions' extract found.json targets.json "$tmp/sail" "$tmp/c" sites.json
local=$here/..
echo '{"A":"1"}' >"$tmp/a"
echo '{"B":"2"}' >"$tmp/b"
"$bin" sources "$local" "$tmp/a" "$tmp/b" >"$tmp/files"
jq -e 'keys == ["A","B","BodyPlan","BodyPrimitives","BodySites","BodyTrajectory"]' "$tmp/files" >/dev/null
jq -j .BodySites "$tmp/files" | cmp - "$local/BodySites.lean" >&2
refuse '' sources "$local" "$tmp/a" "$tmp/a"
"$bin" effects "$local" "$tmp/a" "$tmp/b" >"$tmp/files"
jq -e 'length == 14 and .ConditionObserved == "{\"B\":\"2\"}\n" and .A == "1"' "$tmp/files" >/dev/null
jq -j .ConditionProof "$tmp/files" | cmp - "$local/ConditionProof.lean" >&2
refuse 'different body sources' with-bodies "$local" "$tmp/a" "$tmp/b"
refuse 'different effect proofs' with-effects "$local" "$tmp/a" "$tmp/b"
ln -s "$tmp/b" "$tmp/link"
mkfifo "$tmp/pipe"
for name in link pipe missing; do
    refuse '' with-bodies "$local" "$tmp/a" "$tmp/$name"
done
echo '{"A":"1","B":"2"}' >"$tmp/files"
echo 2 >"$tmp/want"
echo '["A","B"]' >"$tmp/names"
same "$tmp/want" complete "$tmp/files" "$tmp/names" 'unused module'
refuse 'unused module' complete "$tmp/a" "$tmp/names" 'unused module'
cp "$tmp/a" "$tmp/want"
same "$tmp/want" base-reports "$tmp/files" "$tmp/a"
refuse '' base-reports "$tmp/a" "$tmp/files"
refuse 'different effect reports' conclusions "$tmp/files" "$tmp/a"

# Small helpers of the controls.
"$bin" marked "$tmp/a" '"1"' >"$tmp/out"
test "$(cat "$tmp/out")" = '{"A":Z1"}'
refuse '' marked "$tmp/a" '"2"'
echo '{"f":[1,4]}' >"$tmp/index"
printf 'xabcx' >"$tmp/model"
test "$("$bin" definition "$tmp/model" "$tmp/index" f)" = abc
refuse '' definition "$tmp/model" "$tmp/index" g
"$bin" arguments answers.json >"$tmp/arguments"
test "$(cut -c1-60 "$tmp/arguments")" = '[["execute_aarch64_instrs_branch_conditional_cond",[1,4]],["'
grep -q ',\[2,18446744073709551612\]' "$tmp/arguments"
status=0
"$bin" >"$tmp/out" 2>/dev/null || status=$?
test "$status" = 2
echo "Compared the driver steps for one decoder and one routine, with $n exact answers and refusals."
finished=yes
