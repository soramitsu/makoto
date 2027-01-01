#!/usr/bin/env bash
# Keep the archived observer output independent of both readers.
set -euo pipefail
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/direct-sequence-test.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [[ -z ${DIRECT_SEQUENCE:-} ]]; then
    cp -R "$here"/{Kamotsu.toml,src} "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    export DIRECT_SEQUENCE="$work/target/debug/direct_sequence"
fi

inventory=$here/fixture/inventory.json
graphs=$here/fixture/graphs.jsonl
"$DIRECT_SEQUENCE" plain "$inventory" "$graphs" "$work/cases" > "$work/report"
cmp "$here/fixture/cases.jsonl" "$work/cases"
bash "$here/../direct_constructor_sequence.sh" --inventory "$inventory" --graphs "$graphs" --mutations
reject() {
    if "$DIRECT_SEQUENCE" plain "$1" "$2" "$work/unexpected" > "$work/out" 2> "$work/err"; then
        echo "Unexpectedly accepted $1 with $2" >&2
        exit 1
    fi
    [[ ! -e $work/unexpected && ! -s $work/out ]] || exit 1
    grep -Fq 'Failed sequence inventory' "$work/err"
}

sed 's/main::compare/main::changed/' "$inventory" > "$work/id"
sed 's/"columns":\[0,1\]/"columns":[1,0]/' "$inventory" > "$work/columns"
sed 's/"supportedPremises":\[false,false,true\]/"supportedPremises":[false,true,true]/' "$inventory" > "$work/mask"
sed 's/\[4,true\]/[4,false]/' "$graphs" > "$work/sign"
sed 's/\[0,true\],\[1,true\]/[0,true],[0,true]/' "$graphs" > "$work/fact"
sed 's/\["atom",\["-1","-1","1"\]\]/["atom",["0","-1","1"]]/' "$graphs" > "$work/intercept"
sed 's/\["atom",\["-1","-1","1"\]\]/["atom",["-1","-2","1"]]/' "$graphs" > "$work/coefficient"
head -n 1 "$graphs" > "$work/missing"
cat "$graphs" "$graphs" > "$work/extra"
for name in id columns mask; do reject "$work/$name" "$graphs"; done
for name in sign fact intercept coefficient missing extra; do reject "$inventory" "$work/$name"; done
