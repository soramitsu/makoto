#!/bin/sh
# Compare the effect graph tables with the results of the Python host on
# seven recorded targets. effect_graph.sh supplies the pinned Arm input.
# usage: test.sh [BINARY]
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/effect_tables.XXXXXX")
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/effect_tables
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P)/$(basename "$1")
fi
cp "$here"/fixtures/*.json "$here"/fixtures/*.trees "$tmp/"
cd "$tmp"
echo '{"model":"M","signatures":"S","join":"J"}' >ids.json
echo '{"model":"M"}' >short.json
jq -c .targets "$here/fixtures/expected/evidence" >targets.json
jq -c .graphs "$here/fixtures/expected/evidence" >graphs.json
cp "$here/fixtures/expected/words" words.json
cp "$here/fixtures/expected/evidence" evidence.json
cp "$here/fixtures/expected/remaining" remaining.json

accepted=0
refused=0
expect() {
    want=$here/fixtures/expected/$1
    shift
    "$bin" "$@" >out
    cmp out "$want" || { echo "Different reply for $*" >&2; exit 1; }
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
invalid='invalid effect tables'

"$bin" coverage plan.json labels.json signatures.json >out
[ "$(cat out)" = covered ]
expect words vocabulary plan.json signatures.json sail.trees c.trees
expect evidence evidence signatures.json sail.trees projection.json
expect graph graph plan.json ids.json labels.json words.json evidence.json header.json
expect remaining remaining plan.json signatures.json targets.json prior.json
expect sources sources remaining.json targets.json graphs.json
expect values values plan.json short.json traces.json comparison.json programs.json controls.json
expect casts casts c.trees

edited labels.json 'del(.[0])'
refuse coverage coverage plan.json edit.json signatures.json
edited labels.json '.[0][2]="zother"'
refuse coverage coverage plan.json edit.json signatures.json
edited labels.json 'map(.[2]="zexecute_aarch32_instrs_BX_Op_A_txt")'
refuse coverage coverage plan.json edit.json signatures.json
edited labels.json '.[0][2]=1'
refuse "$invalid" coverage plan.json edit.json signatures.json
for name in operations writes; do
    edited plan.json ".$name+=1"
    refuse 'unexpected operation vocabulary' vocabulary edit.json signatures.json sail.trees c.trees
done
sed 1d c.trees >edit.trees
refuse "$invalid" vocabulary plan.json signatures.json sail.trees edit.trees
sed 's/"BXWritePC"/"BXWritePD"/' sail.trees >edit.trees
refuse 'unexpected operation vocabulary' vocabulary plan.json signatures.json edit.trees c.trees
for name in graphs folds pending nodes; do
    edited plan.json ".$name+=1"
    refuse coverage graph edit.json ids.json labels.json words.json evidence.json header.json
done
edited prior.json '.+["zother"]'
refuse 'prior coverage' remaining plan.json signatures.json targets.json edit.json
edited prior.json '[]'
refuse 'prior coverage' remaining plan.json signatures.json targets.json edit.json
edited targets.json 'del(.zexecute_aarch32_instrs_BX_Op_A_txt)'
refuse 'prior coverage' remaining plan.json signatures.json edit.json prior.json
refuse "$invalid" sources remaining.json edit.json graphs.json
edited targets.json 'map_values(99)'
refuse "$invalid" sources remaining.json edit.json graphs.json
edited comparison.json '.[4]+=[1]'
refuse 'different coverage' values plan.json short.json traces.json edit.json programs.json controls.json
edited plan.json '.pairs+=1'
refuse 'different coverage' values edit.json short.json traces.json comparison.json programs.json controls.json
echo '[1,2' >edit.json
refuse "$invalid" values plan.json short.json traces.json comparison.json programs.json edit.json

# The folded guard of ASR reads one bounded parameter.
fold=$(jq -r '.reductions[0][0]' evidence.json)
line=$(jq -r --arg key "$fold" 'keys|index($key)+1' signatures.json)
name=$(jq -r '.reductions[0][1]|keys[0]' evidence.json)
edited signatures.json "del(.$fold.finite.$name)"
refuse 'guard without parameter bounds' evidence edit.json sail.trees projection.json
shadow() {
    sed -n "${line}p" sail.trees | jq -c "$1" >changed
    awk -v n="$line" 'FNR==NR {new=$0; next} FNR==n {print new; next} {print}' changed sail.trees >edit.trees
    ! cmp -s edit.trees sail.trees
}
shadow "[[\"assign\",\"$name\",[\"int\",1],false]]+."
refuse 'mutable parameter' evidence signatures.json edit.trees projection.json
shadow "[[\"let\",\"$name\",[\"int\",1]]]+."
refuse 'mutable parameter' evidence signatures.json edit.trees projection.json
shadow "[[\"each\",\"$name\",[\"int\",0],[\"int\",1],[]]]+."
refuse 'mutable parameter' evidence signatures.json edit.trees projection.json
shadow "[[\"tuple\",[\"$name\",\"other\"],[\"unit\"]]]+."
refuse 'tuple shadow' evidence signatures.json edit.trees projection.json
refuse "$invalid" unknown plan.json signatures.json prior.json
refuse "$invalid"
echo "Matched $accepted tables and refused $refused changed inputs."
finished=yes
