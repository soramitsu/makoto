#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" -eq 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin=$work/target/debug/core_controls
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
"$bin" plan > requests.json
jq -e '.replay|length==2' requests.json >/dev/null
jq -e '.invalid|length==3' requests.json >/dev/null
jq '.name={module:"payload",name:"copy_bytes"} |
    {fns:[.,{name:{module:"payload",name:"fits"},body:[{kind:{Let:{rv:{Binary:{op:"Le"}}}}}]}]}' \
    "$here/../copy_loop/function.json" > core
"$bin" strict core > changed
jq -cS '.fns[1].body[0].kind.Let.rv.Binary.op="Lt"' core > want
jq -cS . changed > got
cmp want got
"$bin" destination core > changed
jq -cS '.fns[0] | .body[1].kind.While.body[4].kind.Assign.place.proj[0].Index=8' core > want
jq -cS . changed > got
cmp want got
jq -n '{image_sha256:("a"*64),proof_directory:"proofs-abc_123",entries:[{name:"sha2::rotate_right",id:12}]}' > report
"$bin" archive report > replay
test "$(head -1 replay)" = proofs-abc_123/CoreNative12/refutation.lrat
tail -n +2 replay | jq -e --slurpfile ref report '. == ($ref[0]|.image_sha256="0"*64)' >/dev/null
refuse() {
    rc=0
    "$bin" "$@" > partial 2> error || rc=$?
    test "$rc" = 1
    test ! -s partial
    test -s error
}
refuse strict got
jq '.fns+=.fns' core > duplicate
refuse destination duplicate
refuse strict duplicate
jq '.fns[1].body[0].kind.Let.rv.Binary.op="Lt"' core > stale
refuse strict stale
jq '.fns[0].body[1].kind.While.body[4].kind.Assign.place.proj[0].Index=8' core > stale
refuse destination stale
for change in '.proof_directory="proofs-../x"' '.entries+=.entries' '.entries[0].id=true' \
    '.entries[0].name="different"' '.image_sha256="0"*64' 'del(.entries)'; do
    jq "$change" report > changed
    refuse archive changed
done
while read -r kind message; do
    printf '{"kind":"%s","status":1,"published":false,"label":"control"}' "$kind" > obs
    printf '%s\n' "$message" > log
    test "$("$bin" verdict obs log)" = "Rejected control"
    jq '.status=0' obs > changed
    refuse verdict changed log
    jq '.published=true' obs > changed
    refuse verdict changed log
    if [ "$kind" != rup ]; then
        echo "unrelated build failure" > other
        refuse verdict obs other
    fi
done <<'CASES'
image Unsupported: unknown instruction
image `grind` failed
image unsolved goals
image counterexample
image tactic 'bv_decide' failed
copy unexpected Core byte access or loop update
empty SAT solver produced invalid LRAT: offset 0: unexpected end of input
empty proof contains no empty clause
rup-empty proof contains no empty clause
identity replay artifact identity mismatch
rup invalid DIMACS or RUP evidence
CASES
echo "Checked source changes, archived proof identity, refusal diagnostics and publication status."
