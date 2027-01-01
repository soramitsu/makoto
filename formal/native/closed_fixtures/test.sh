#!/bin/bash
# Compare the closed fixture observer with answers recorded from the Python
# programs it replaces. fixture/library.gz is a linked Norito library,
# fixture/core.json.gz its Core signatures and fixture/text.gz a library
# whose Text routines have the framed form. fixture/expected lists a digest
# of each report with sorted keys, or the reason for a refusal. This check
# does not run Lean. verify.sh does.
set -euo pipefail
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)
native=$(cd "$here/.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/closed-fixtures.XXXXXXXX")
finished=
trap 'rm -rf "$work"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
work=$(cd "$work" && pwd -P)
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
MAKOTO_IMAGE_READER=${MAKOTO_IMAGE_READER:-$(literal_build image)}
MAKOTO_CLOSED_FIXTURES=${MAKOTO_CLOSED_FIXTURES:-$(literal_build closed_fixtures)}
MAKOTO_LITERAL_MACHINE=${MAKOTO_LITERAL_MACHINE:-$(literal_build release/literal_machine)}
MAKOTO_IMAGE_CONTROLS=${MAKOTO_IMAGE_CONTROLS:-$(literal_build image_controls)}
MAKOTO_INVENTORY=${MAKOTO_INVENTORY:-$(literal_build inventory)}
MAKOTO_TEXT_LOANS=${MAKOTO_TEXT_LOANS:-$(literal_build release/text_loans)}
MAKOTO_TEXT_OBJECT=${MAKOTO_TEXT_OBJECT:-$(literal_build text_object)}
export MAKOTO_IMAGE_READER MAKOTO_CLOSED_FIXTURES MAKOTO_LITERAL_MACHINE MAKOTO_IMAGE_CONTROLS
export MAKOTO_INVENTORY MAKOTO_TEXT_LOANS MAKOTO_TEXT_OBJECT
fixtures=$MAKOTO_CLOSED_FIXTURES
cd "$work"
for name in library core.json text; do gzip -dc "$here/fixture/$name.gz" >"$name"; done
fail() { echo "$1" >&2; exit 1; }
tab=$(printf '\t')
: >seen
hash() { shasum -a 256 | cut -d' ' -f1; }

# tables IMAGE: the ranges and index that the observer reads
tables() {
    "$MAKOTO_IMAGE_READER" ranges "$1" core.json >"$1.ranges"
    "$MAKOTO_IMAGE_READER" index "$1" >"$1.index"
}
# observe MODE MODEL CORE IMAGE AVAILABLE ARGUMENT...
observe() {
    local mode=$1 model=$2 core=$3 image=$4 available=$5
    shift 5
    "$fixtures" "$mode" "$model" "$core" "$image" "$image.ranges" "$image.index" "$available" "$@"
}
# check LABEL FORM COMMAND...: one report on standard output, or a refusal.
# FORM selects how the original's report is written.
check() {
    local label=$1 form=$2 status=0 value
    shift 2
    "$@" >out 2>err || status=$?
    case $status in
        0)
            case $form in
                units) value=$(jq -acjS '{rows,source}' out | hash) ;;
                report) value=$(jq -acjS . out | hash) ;;
                code)
                    value=$(jq -acjS . out | hash)
                    value="$value $(hash <code)" ;;
                text) value=$(tr -d '\n' <out) ;;
            esac ;;
        1|3)
            [ ! -s out ] || fail "partial report for $label"
            [ -s err ] || fail "no reason for $label"
            value="refused: $(paste -sd'~' err | sed 's/~/ \/ /g')" ;;
        *) cat err >&2; fail "$label ended with status $status" ;;
    esac
    printf '%s\t%s\n' "$label" "$value" >>seen
}
# change IMAGE NAME INDEX WORD OUTPUT: replace one instruction
change() {
    local id offset word=$(($4))
    id=$(number "$2")
    offset=$(jq --argjson id "$id" --argjson i "$3" '[.[]|select(.[0]==$id and $i*4<.[3])][0][2]+4*$i' "$1.ranges")
    cp "$1" "$5"
    replace "$offset" "$word" "$5"
    tables "$5"
}
replace() {
    # shellcheck disable=SC2059
    printf "$(printf '\\%03o\\%03o\\%03o\\%03o' $(($2&255)) $(($2>>8&255)) $(($2>>16&255)) $(($2>>24&255)))" |
        dd of="$3" bs=1 seek="$1" conv=notrunc 2>/dev/null
}
number() {
    jq -r --arg name "$1" '.fns|to_entries[]|select(.value.name|.module+"::"+.name==$name)|.key' core.json
}

tables library
tables text
jq -c '.fns|map(.name)' core.json >helpers
cached=$("$MAKOTO_LITERAL_MACHINE" symbol helpers)
model() { if [ "$1" = cached ]; then echo "$cached"; else echo "$1"; fi; }
jq -c --slurpfile ranges library.ranges \
    '[.fns[$ranges[0][][0]].name|.module+"::"+.name]' core.json >all
jq -c .loans "$here/cases.json" >loans
jq -r '.core+.package|sort[]' "$here/cases.json" >names

# Every fixture, with and without the package's calling conventions, and
# with only the callees that lend storage.
while read -r name; do
    jq -nc --arg name "$name" '[$name]' >one
    for kind in plain package cached; do
        check "unit $kind $name" units observe units "$(model "$kind")" core.json library all one
    done
done <names
while read -r name; do
    jq -nc --arg name "$name" '[$name]' >one
    check "few $name" units observe units "$cached" core.json library loans one
done <names

# Changed instructions and changed signatures of the callees
while read -r name index word kind; do
    change library "$name" "$index" "$word" changed
    jq -nc --arg name "$name" '[$name]' >one
    check "change $name $index $word $kind" units observe units "$(model "$kind")" core.json changed all one
done <"$here/fixture/changes"
while IFS=$tab read -r callee name edit; do
    jq -c ".fns[$(number "$callee")]|=({}+.|$edit)" core.json >edited.json
    jq -nc --arg name "$name" '[$name]' >one
    check "edit $name $callee $edit" units observe units "$cached" edited.json library all one
done <"$here/fixture/edits"

# Complete observations of the release fixtures
trace() { bash "$native/fixture_trace.sh" "$@"; }
check closed code trace closed library core.json code
check literal code trace literal library core.json code
base() { jq --argjson id "$1" '.[]|select(.[0]==$id)|.[1]' library.ranges; }
while read -r name; do
    id=$(number "$name")
    echo "[[$id,$(base "$id")]]" >request
    check "steps $name" report trace units library core.json request
done <names
id=$(number "$(head -n 1 names)")
echo "[[$id,$(($(base "$id")+4))]]" >request
check 'steps moved' report trace units library core.json request
while read -r id pc index word; do
    read -r address offset size <<<"$(jq -r --argjson id "$id" '.[]|select(.[0]==$id)|"\(.[1]) \(.[2]) \(.[3])"' library.ranges)"
    cp library changed
    replace "$((offset+4*index))" "$((word))" changed
    { echo "[$address,$pc]"; head -c "$((offset+size))" changed | tail -c "$size"; } >request
    check "slot $id $pc $index $word" text trace changed library core.json request
done <"$here/fixture/slots"

# rejects STATUS COMMAND...: a reason, and no report
rejects() {
    local expected=$1 status=0
    shift
    "$@" >out 2>err || status=$?
    [ "$status" = "$expected" ] && [ ! -s out ] && [ -s err ] || fail "accepted malformed input: $*"
}

# The Text routines, whose loans another checker projects
text() { bash "$native/fixture_trace.sh" text "$1" core.json; }
check text report text text
owner=text::owns_validated_bytes_and_preserves_failures
count=0
while read -r index word; do
    change text "$owner" "$index" "$word" changed
    cp changed "changed-$count"
    count=$((count+1))
    check "text-change $index $word" report text changed
done <"$here/fixture/texts"
# Three changed images keep their diagnostics, and the last one counts how
# often its changed instruction is reached.
word=0x54000089
change text payload::byte_and_string_payloads 6 "$word" changed-visits
check "changes 6 $word" text trace changes text core.json "$((word))" changed-0 changed-1 changed-2 changed-visits
check 'changes text' text trace changes text core.json "$((word))" changed-0 text changed-2 changed-visits
# A file that is no image breaks the observer. That is not a refused change.
rejects 1 trace changes text core.json "$((word))" changed-0 names changed-2 changed-visits
check mutations text bash "$native/core_closed.sh" mutations library core.json

# Argument registers of callees with one narrow argument
jq -c "$(cat "$here/fixture/probes")" core.json >edited.json
observe arguments plain edited.json library all "$here/fixture/arguments" >out ||
    fail 'refused the recorded argument registers'
jq -c '.[0].cases[0][1]|=not' "$here/fixture/arguments" >wrong
status=0
observe arguments plain edited.json library all wrong >out 2>err || status=$?
[ "$status" = 1 ] && [ ! -s out ] && [ "$(cat err)" = 'wrong physical ABI for i8 argument 0x0' ] ||
    fail 'accepted a changed argument register'

if [ -n "${CLOSED_FIXTURES_RECORD:-}" ]; then
    cp seen "$CLOSED_FIXTURES_RECORD"
else
    diff "$here/fixture/expected" seen || fail 'an observation differs from the recorded one'
    # The comparison itself has to notice a changed digest.
    sed '1s/[0-9]/x/' seen >wrong
    if cmp -s "$here/fixture/expected" wrong; then fail 'accepted a changed digest'; fi
fi

# reason TEXT: the last refusal has this reason
reason() { [ "$(tail -n 1 err)" = "$1" ] || fail "refused for another reason: $(tail -n 1 err)"; }
# Two functions with one listed name do not replace a missing one.
jq -c '(.fns[]|select(.name=={module:"payload",name:"scalar_payloads"}).name.name)="prefix_canonicality"' \
    core.json >edited.json
echo '["payload::prefix_canonicality"]' >one
observe units package edited.json library all one >out || fail 'refused two functions with one name'
[ "$(jq '.rows|length' out)" = 2 ] || fail 'the names do not have two functions'
echo '["payload::prefix_canonicality","payload::scalar_payloads"]' >one
rejects 3 observe units package edited.json library all one
reason 'missing closed Unit candidate'
# A later function at the formatter's address hides its name.
formatter=$(number literal::format)
alias=$(number text::length)
jq -c --argjson from "$formatter" --argjson to "$alias" \
    '.fns[$from] as $f|.fns[$to]|=(.name as $name|$f|.name=$name)' core.json >edited.json
cp library changed
# Its table slot and the value of its symbol
for place in 66768 101232; do
    word=$(od -An -tu4 -j "$place" -N 4 changed | tr -d ' ')
    [ "$word" = "$(base "$alias")" ] || fail "the fixture has no function address at $place"
    replace "$place" "$(base "$formatter")" changed
done
tables changed
echo '["literal::literal_roundtrip_and_capacity"]' >one
rejects 3 observe units "$cached" edited.json changed all one
reason "literal::literal_roundtrip_and_capacity has no supported return: ['missing verified cached literal formatter']"
id=$(number literal::literal_roundtrip_and_capacity)
echo "[[$id,$(base "$id")]]" >request
rejects 1 observe steps "$cached" edited.json changed - request

# An observer that prints nothing has failed, although its status is 0.
printf '#!/bin/sh\n' >silent
chmod +x silent
rejects 1 env MAKOTO_CLOSED_FIXTURES="$work/silent" bash "$native/core_closed.sh" checked library core.json proved all record
reason 'empty closed fixture report'

# An absent fixture is refused, and malformed inputs end without a report.
echo '["payload::absent"]' >one
rejects 3 observe units plain core.json library all one
echo '["payload::scalar_payloads"' >one
rejects 1 observe units plain core.json library all one
echo '["payload::scalar_payloads"]' >one
rejects 1 observe units other core.json library all one
echo '{}' >edited.json
rejects 1 observe units plain edited.json library all one
echo '[]' >library.ranges
rejects 3 observe units plain core.json library all one
for call in 'closed library core.json' 'text library core.json code' 'other library core.json code'; do
    status=0
    # shellcheck disable=SC2086
    bash "$native/fixture_trace.sh" $call >out 2>err || status=$?
    [ "$status" = 2 ] && [ ! -s out ] || fail "accepted $call"
done
echo "Matched $(grep -vc "${tab}refused: " seen) reports and $(grep -c "${tab}refused: " seen) refusals."
finished=yes
