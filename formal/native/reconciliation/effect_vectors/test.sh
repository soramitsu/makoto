#!/bin/sh
# Compare the vector effect tables with the results of the Python host on
# seven recorded targets. effect_vector.sh supplies the pinned Arm input.
# usage: test.sh [BINARY]
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/effect_vectors.XXXXXX")
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/effect_vectors
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P)/$(basename "$1")
fi
mkdir "$tmp/data"
cp -R "$here/fixtures/." "$tmp/data/"
cd "$tmp/data"
echo null >none.json
printf requests >requests

accepted=0
refused=0
expect() {
    want=expected/$1
    shift
    "$bin" "$@" >out
    cmp out "$want" || { echo "Different reply for $*" >&2; exit 1; }
    accepted=$((accepted+1))
}
# same FILE ARGUMENT... compares the JSON values.
same() {
    want=expected/$1
    shift
    "$bin" "$@" >out
    [ "$(jq -cS . out)" = "$(jq -cS . "$want")" ] || { echo "Different reply for $*" >&2; exit 1; }
    accepted=$((accepted+1))
}
# summary NAME ARGUMENT... compares the tables and the report line.
summary() {
    want=expected/$1
    shift
    "$bin" "$@" >out
    [ "$(wc -l <out)" -eq 2 ] || { echo "Different reply for $*" >&2; exit 1; }
    sed -n 1p out | cmp - "$want.tables" || { echo "Different tables for $*" >&2; exit 1; }
    [ "$(sed -n 2p out | jq -cS .)" = "$(jq -cS . "$want.report")" ] ||
        { echo "Different report for $*" >&2; exit 1; }
    accepted=$((accepted+1))
}
# refuse REASON ARGUMENT...
refuse() {
    reason=$1
    shift
    if "$bin" "$@" >out 2>err || [ -s out ]; then
        echo "Unexpected acceptance of $*" >&2
        exit 1
    fi
    [ "$(cat err)" = "$reason" ] || { cat err >&2; echo "Expected $reason" >&2; exit 1; }
    refused=$((refused+1))
}
# edited FILE FILTER writes the changed document to edit.json.
edited() { jq -c "$2" "$1" >edit.json; if cmp -s edit.json "$1"; then echo "Unchanged $2" >&2; exit 1; fi; }
invalid='invalid vector effect tables'

expect keys candidates plan.json declarations.json signatures.json
bind() { "$1" "$2" bind plan.json signatures.json expected/keys labels.json sites.json census.json programs.json positions.json; }
bind expect calls
expect rows rows expected/keys signatures.json declarations.json c.json sail.lines c.lines projected.json
"$bin" edits expected/keys declarations.json c.json >edits
[ "$(shasum -a 256 edits | cut -d' ' -f1)" = "$(cat expected/edits.sha256)" ] || { echo 'Different edits' >&2; exit 1; }
same controls verdict 'accepted mutation ' edits changed.lines sail.lines
summary summary summary ids.json expected/rows expected/calls expected/controls
for kind in predicate remaining; do
    if [ "$kind" = predicate ]; then catalog=catalog.json; else catalog=none.json; fi
    expect "$kind.keys" select "$kind" plan.json targets.json signatures.json declarations.json "$catalog" base.sail model.c
    expect "$kind.rows" stage-rows "expected/$kind.keys" signatures.json declarations.json c.json \
        "$kind.sources" "$kind.generated"
    # The bodies are the source and C texts with two flags for each target.
    jq -c -n --slurpfile keys "expected/$kind.keys" --slurpfile flags "expected/$kind.flags" \
        --slurpfile source declarations.json --slurpfile code c.json '[$keys[0],$flags[0]]|transpose|
        map(.[0] as $k|[$source[0][$k][4],$code[0][$k]]+.[1])' >"expected/$kind.bodies"
    same "$kind.bodies" stage-bodies "expected/$kind.keys" declarations.json c.json "expected/$kind.rows" "$catalog"
    same "$kind.controls" verdict 'unnoticed ' "$kind.edits" "$kind.changed" "$kind.sources"
    summary "$kind" stage-summary "$kind" "$kind.ids" "expected/$kind.rows" "$kind.calls" "$kind.controls" \
        "$kind.labels" requests
done
expect ordinary ordinary expected/remaining.rows remaining.calls programs.json

edited plan.json '.signatures+=1'
refuse 'changed execution universe' candidates edit.json declarations.json signatures.json
edited plan.json '.candidates+=1'
refuse 'changed vector candidate family' candidates edit.json declarations.json signatures.json
edited plan.json '.deferred+=["ZERO"]'
refuse 'changed vector candidate family' candidates edit.json declarations.json signatures.json
edited signatures.json 'with_entries(.key|=if contains("FADD") then "zother" else . end)'
refuse "$invalid" candidates plan.json declarations.json edit.json
edited declarations.json 'map_values(.[4]|=sub("foreach";"for_each"))'
refuse 'changed vector candidate family' candidates plan.json edit.json signatures.json

# bound FILE REASON binds the calls with one changed input.
bound() {
    set -- "$1" "$2" plan.json signatures.json expected/keys labels.json sites.json census.json programs.json positions.json
    changed=$1
    reason=$2
    shift 2
    for name do
        [ "$name" != "$changed" ] || name=edit.json
        set -- "$@" "$name"
        shift
    done
    refuse "$reason" bind "$@"
}
first=$(jq -r '.[0][1]' expected/calls)
for name in calls decoders programs positions; do
    edited plan.json ".$name+=1"
    bound plan.json 'changed vector call domain'
done
edited labels.json 'del(.[0])'
bound labels.json "$invalid"
edited labels.json '.[0][1]=1'
bound labels.json 'changed vector call domain'
edited sites.json '.[0][0]=1'
bound sites.json "binding $first"
edited census.json ".$first.target=\"zother\""
bound census.json "binding $first"
edited positions.json ".rows[.calls.$first[0]][0][1]=192"
bound positions.json "binding $first"
edited positions.json ".rows[.calls.$first[0]][0][0]=\"variable\""
bound positions.json "binding $first"
edited programs.json 'map(.[1]+=[0])'
bound programs.json "binding $first"

target=$(jq -r '.[0]' expected/keys)
edited c.json ".$target|=\"zDecodePredCount(\"+."
refuse "different vector operation $target" rows expected/keys signatures.json declarations.json edit.json \
    sail.lines c.lines projected.json
sed 1d sail.lines >edit.lines
refuse "$invalid" rows expected/keys signatures.json declarations.json c.json edit.lines c.lines projected.json
edited declarations.json 'map_values(.[4]|=sub("Elem_set";"Elem_put"))'
refuse 'empty mutation' edits expected/keys edit.json c.json
edited c.json 'map_values(sub("have_exception";"had_exception"))'
refuse 'empty mutation' edits expected/keys declarations.json edit.json

# An edit with the same transfer must be reported by its label.
label=$(sed -n 1p edits | jq -r '.[2]')
{ sed -n 1p sail.lines; sed 1d changed.lines; } >edit.lines
refuse "accepted mutation $label" verdict 'accepted mutation ' edits edit.lines sail.lines
sed 1d changed.lines >edit.lines
refuse "$invalid" verdict 'accepted mutation ' edits edit.lines sail.lines
for kind in predicate remaining; do
    { sed -n 1p "$kind.sources"; sed 1d "$kind.changed"; } >edit.lines
    refuse "unnoticed $(sed -n 1p "$kind.edits" | jq -r '.[2]')" verdict 'unnoticed ' "$kind.edits" edit.lines "$kind.sources"
    jq -c '.[0]=(if .[0]=="other" then "another" else "other" end)' "$kind.generated" >edit.lines
    refuse "different transfer $(jq -r '.[0]' "expected/$kind.keys")" stage-rows "expected/$kind.keys" \
        signatures.json declarations.json c.json "$kind.sources" edit.lines
done
sed 's/Cmp_/Cmq_/' base.sail >edit.sail
refuse 'Sail comparison order' select predicate plan.json targets.json signatures.json declarations.json \
    catalog.json edit.sail model.c
sed 's/zCmp_/zCmq_/' model.c >edit.c
refuse 'C comparison order' select predicate plan.json targets.json signatures.json declarations.json \
    catalog.json base.sail edit.c
jq -c -s 'add' targets.json expected/remaining.keys >edit.json
refuse 'overlapping vector families' select remaining plan.json edit.json signatures.json declarations.json \
    none.json base.sail model.c
refuse "$invalid" unknown plan.json declarations.json signatures.json
refuse "$invalid"
echo "Matched $accepted tables and refused $refused changed inputs."
finished=yes
