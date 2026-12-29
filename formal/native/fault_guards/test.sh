#!/bin/sh
# Exercise both callee identity conventions on a tiny independent Core.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/fault-guards.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    tool=$tmp/target/debug/fault_guards
else
    tool=$(realpath "$1")
fi
cd "$tmp"
reject() {
    if "$tool" "$@" >output 2>error || [ -s output ]; then
        echo "unexpected result for $*" >&2
        exit 1
    fi
    grep -q 'invalid diagnostic proof inputs' error
}
cat >core <<'JSON'
{"fns":[{"name":{"module":"mod","name":"run"},"ret":"Unit","params":[],
 "locals":[{"name":"x","ty":{"Int":"U8"}}],
 "body":[{"site":1,"span":[1,2],"kind":{"Call":{"callee":{"Fn":0},"invariants":[],"decreases":null}}}]}]}
JSON
surface() {
    printf '{"body":[{"kind":{"Call":{"callee":{"Fn":%s}}},"site":1}],"locals":[{"Int":"U8"}],"params":[],"ret":"Unit"}' "$1" |
        shasum -a 256 | cut -d' ' -f1
}
printf '[["mod::run","%s","%s"]]' "$(surface 0)" "$(surface '"mod::run"')" >expected
"$tool" shapes core >observed
cmp expected observed
jq '.fns[0].body[0].span = null | .fns[0].locals[0].name = "y"' core >edited
"$tool" shapes edited >observed
cmp expected observed
jq '.fns[0].body[0].site = 2' core >edited
"$tool" shapes edited >observed
if cmp -s expected observed; then exit 1; fi
jq '.fns[0].body[0].kind.Call.callee.Fn = 1' core >edited
reject shapes edited
jq 'del(.fns[0].locals[0].ty)' core >edited
reject shapes edited
echo '{"functions":{},"symbols":{}}' >fields
echo '[]' >incoming
printf '\000\000\000\000' >raw
for f in "$here"/templates/*.lean.in; do
    jq -Rs --arg key "$(basename "$f" .lean.in)" '{($key):.}' "$f"
done | jq -sc add >templates
reject entries core fields raw raw fields "$here/entries.json" templates
reject selection core fields raw "$here/selection.json" templates
reject local core fields raw "$here/local.json" incoming templates
reject live core fields raw "$here/live.json" incoming "$here/entries.json"
echo 'Checked numeric and named Core fingerprints and incomplete guard inputs'
