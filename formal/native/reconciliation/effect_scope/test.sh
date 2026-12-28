#!/bin/sh
# Expected bytes come from the earlier independent trace reader.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/effect_scope
else
    bin=$1
fi
cd "$tmp"
reject() {
    if "$bin" "$@" > out 2> err || [ -s out ]; then
        echo "unexpected acceptance of $*" >&2
        exit 1
    fi
    grep -q 'invalid execution' err
}
matches() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}
"$bin" scope "$here/scope.json" > scope
matches scope f69a53ad2bf4697d460978f1bdbce0c440ab535e1aa4f42ee8458e8fccd4e203
"$bin" compare "$here/comparison.json" > comparison
matches comparison 0369723d97ad4cfc4015eaa6840a6224b7cde46e1c26e84a650bc82455c8d780
# Reject the original four controls and 26 more invalid traces.
jq -c '.[] | [[1,.[1]]]' "$here/rejects.json" > cases
jq -c '.[] | [[2,.[1]]]' "$here/invalid.json" >> cases
test "$(wc -l < cases)" -eq 30
while IFS= read -r record; do
    printf '%s\n' "$record" > bad
    reject scope bad
done < cases
for edit in \
    '.[0][2][3][0][1][1]=1' \
    '.[0][1][4][1][2]="unknown"' \
    '.[0][1][7]=[["?"]]' \
    '.[0][0][7]+=[["fault"]]' \
    '.[0][1][0]=.[0][0][0]' \
    '.[1][0]=[]'; do
    jq -c "$edit" "$here/comparison.json" > bad
    reject compare bad
done
# Edits must change the first occurrence only, preserving the rest.
jq -c '[.[] | [ (.[2]+"/"+.[2]), .[2], .[3] ]]' "$here/edits.json" > edits
jq -c '[.[] | .[3]+"/"+.[2]]' "$here/edits.json" > wanted
"$bin" edits edits > changed
cmp wanted changed
for edit in '.[0][1]="absent"' '.[0][2]=.[0][1]'; do
    jq -c "$edit" edits > bad
    reject edits bad
done
echo 'Matched 12 traces, action and cast tables, nine source edits and 38 refusals.'
