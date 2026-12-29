#!/bin/sh
# Full populations with synthetic identifiers and independent expected files.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/joint.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    reader=$tmp/target/debug/joint_projection
else
    reader=$(CDPATH='' cd "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
refuse() {
    if "$reader" "$@" > failed 2> err || [ -s failed ]; then
        echo "unexpected output for $*" >&2
        exit 1
    fi
    grep -q 'invalid joint execution projection' err
}
digest() { shasum -a 256 "$1" | cut -d' ' -f1; }
jq -cn '[range(3909)|["zd"+tostring,0]]' > headers
jq -cn '[range(11235)|["zd0",.,"ze"+(.%2573|tostring)]]' > calls
jq -cnS '[range(2573)|{key:("ze"+tostring),value:(if .<64 then "DecodePredCount()" else "" end)}]|from_entries' > texts
jq -nr '(range(3909)|"unit zd\(.)() {\n}"),(range(2573)|"unit ze\(.)() {\n}")' > fixed
{ printf 'unit zother() {\n}\n'; cat fixed; } > joint
{ cat fixed; printf 'unit zextra() {\n}\n'; } > policy
pin=$(digest policy)
catalog() {
    "$reader" catalog headers calls texts fixed joint policy "$pin"
}
catalog > projection
head -1 projection > hashes
test "$(digest hashes)" = cb6c522f12fde798d09ff7862c19b8c9f3c94ff81265f7a0f58189bac4191683
tail -1 projection > partition
jq -e '.[0].ze2=="unit ze2() {\n}" and (.[0]|length)==2573 and (.[1]|length)==64 and (.[2]|length)==2509' partition >/dev/null
sed 's/zd38()/zd42()/' joint > changed
refuse catalog headers calls texts fixed changed policy "$pin"
sed 's/ze11()/ze11(int x)/' fixed > changed
refuse catalog headers calls texts changed joint policy "$pin"
refuse catalog headers calls texts fixed joint policy "$(digest joint)"
jq -c '.[0]=.[1]' headers > changed
refuse catalog changed calls texts fixed joint policy "$pin"
jq -c 'map(if .[2]=="ze0" then .[2]="ze1" else . end)' calls > changed
refuse catalog headers changed texts fixed joint policy "$pin"
jq -c '.ze0=""' texts > changed
refuse catalog headers calls changed fixed joint policy "$pin"

echo '{"build":"b","counts":"c","graph":"g","labels":"l","policy":"p","signatures":"s","values":"v"}' > parents
jq -cnS '[range(2573)|{key:("ze"+tostring),value:(.%933)}]|from_entries' > targets
jq -cn '[range(933)|[.]]' > graphs
echo '[]' > empty
echo '{}' > omitted
echo '["w"]' > writes
jq -cn '[range(64)]' > earlier
jq -sc . graphs targets empty empty omitted writes earlier > graph
jq -cn '[range(11235)|.%2573%933]' > sites
jq -cnS '[range(64;2573)|{key:("ze"+tostring),value:[[.],0]}]|from_entries' > pairs
jq -cS 'map_values(.[0])' pairs > expected
echo '["s","t"]' > symbols
echo '["x"]' > actions
jq -cn '[range(11059)]' > indices
jq -sc '.+[1500,5678]' symbols actions indices > values
echo 'def statement := 1' > module
cp module prior
report() {
    "$@" report parents hashes calls graph pairs values module graphs targets empty empty omitted writes earlier sites expected symbols actions indices prior
}
report "$reader" > actual
jq -cnS --arg digest "$(digest hashes)" --slurpfile pins parents \
    '$pins[0]+{actions:1,decoders:3909,definitions:$digest,earlier:64,graphs:933,programs:1500,sites:11235,symbols:2,targets:2573,terms:5678,valuePairs:2509}' > expected-report
cmp actual expected-report
for part in graphs targets empty omitted writes earlier sites expected symbols actions indices prior; do
    cp "$part" saved
    printf '\n' >> "$part"
    report refuse
    mv saved "$part"
done
sed -i.bak 's/,1500,5678/,1499,5678/' values
report refuse
echo 'Matched 6,482 definitions, 11,235 sites, graph, count and value tables.'
