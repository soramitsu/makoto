#!/bin/sh
# Read each request and compare the tree or refusal with the answer of the
# retired Python reader.
set -eu
# bash clears set -e in command substitutions unless it runs in POSIX mode.
[ -z "${BASH_VERSION:-}" ] || set -o posix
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
total=$(wc -l <want | tr -d ' ')
refused=$(grep -c '^\[false' want)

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

# A dialect rewrites the words first. The first two trees were read by
# HelperReader in memory_single.py, for a record field and for the lbits
# that a helper returns.
cat >text <<'END'
[["block","sail","{ accdesc.read = op == x; }",[["accdesc . ?","accdesc.?"]]],
 ["block","c","{ COPY(lbits)((*(&zcb)), za); }",[["( * ( & ? ) )","& ?"]]],
 ["tokens","c","a b a b c a",[["a ?","_?"],["c","d"]]],
 ["tokens","c","a ` b",[["a","b"]]]]
END
"$bin" batch text >got
cat >want <<'END'
[[true,[["assign","accdesc.read",["==",["var","op"],["var","x"]],false]]],[true,[["eval",["call","COPY:lbits",[["ref","zcb"],["var","za"]]]]]],[true,["_b","_b","d","a"]],[false,"unsupported token near ` b"]]
END
diff want got >&2
printf '%s' '[["tokens","c","a",[["a"]]]]' >text
refuse batch text
printf '%s' '[["tokens","c","a b",[["a ?","? ?"]]]]' >text
refuse batch text
refuse tokens lean text
for bad in '[["tokens","c"]]' '[["tokens","lean",""]]' '[["tokens","c",1]]' '[' '{}'; do
    printf '%s' "$bad" >text
    refuse batch text
done
echo "Compared $total readings, $refused of them refusals, and four with edited words."
finished=yes
