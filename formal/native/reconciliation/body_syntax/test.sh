#!/bin/sh
# Read each request and compare the tree or refusal with the answer of the
# retired Python reader.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/body_syntax
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$tmp"
requests=$here/fixtures/requests.json
jq -c '.[]' "$here/fixtures/answers.json" >want
"$bin" batch "$requests" >answers
jq -c '.[]' answers >got
diff want got >&2

# The other command line prints one tree, or its refusal on stderr.
printf '%s' '{ goto end; end: ; }' >text
test "$("$bin" code c text)" = '[["jump",1]]'
printf '%s' 'a @ 0b1' >text
test "$("$bin" expression sail text)" = '["@",["var","a"],["lit","0b1"]]'
refuse() {
    code=0
    "$bin" "$@" >out 2>err || code=$?
    test "$code" = 1 && test ! -s out
}
refuse expression c text
test "$(cat err)" = 'trailing source text'
refuse other sail text
refuse tokens lean text
for bad in '[["tokens","c"]]' '[["tokens","lean",""]]' '[["tokens","c",1]]' '[' '{}'; do
    printf '%s' "$bad" >text
    refuse batch text
done
echo "Compared $(wc -l <want | tr -d ' ') readings, $(grep -c '^\[false' want) of them refusals."
