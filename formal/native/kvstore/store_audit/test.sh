#!/bin/sh
# Synthetic data tests receipt binding only. No proof is claimed here.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if test "$#" = 0; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin="$work/target/debug/store_audit"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
printf 'image\n' >image
cat >certificate <<'JSON'
{"package":{"name":"kvstore","kind":"bin"},"assumptions":[],"partial":[],
 "summary":{"total":2031,"assumed":0,"open":0,"proved":2031},
 "codegen":{"recipe":{"id":"cc-macos-arm64/1"},"generated_c":"c"},
 "core":"source","sources":{"tree":"tree"},
 "toolchain":{"saniwa_profile":"makoto-linear/4"}}
JSON
digest() {
    { printf 'makoto.%s.v1\000' "$1"; cat "$2"; } | shasum -a 256 | cut -d' ' -f1
}
printf '{"kind":"verify","outcome":"accepted","artifact":"sha256:%s","ofuda":"sha256:%s"}\n' \
    "$(digest artifact image)" "$(digest ofuda certificate)" >verify
printf '{"kind":"status"}\n' >log
cat verify >>log
"$bin" receipt certificate image log >binding
jq -e '.core=="source" and .generated_c=="c" and .source_tree=="tree"' binding >/dev/null
reject() {
    rc=0
    "$bin" "$@" >out 2>error || rc=$?
    if test "$rc" != 1 || test -s out || ! grep -q 'invalid store audit inputs' error; then
        echo "unexpected result for $*" >&2
        exit 1
    fi
}
cat verify verify >twice
reject receipt certificate image twice
head -n 1 log >absent
reject receipt certificate image absent
sed 's/accepted/rejected/' log >refused
reject receipt certificate image refused
sed 's/{"kind":"verify"/{"kind":"other","kind":"verify"/' log >duplicate
reject receipt certificate image duplicate
printf 'other' >other
reject receipt certificate other log
printf '\n' >>certificate
reject receipt certificate image log
sed 's/2031/2030/g' certificate >changed
reject receipt changed image log
grep -q 'incomplete source proof' error

# Reordering JSON keys is harmless. Changing a numeric token to a
# boolean, adding a second spelling of the same name or changing Core
# must fail, even if the UTF-8 text would parse with a permissive reader.
echo '[{"n":1}]' >runs
echo '{"runs":[{"n":1}],"generated_c":"c","core":"source"}' >data
"$bin" traces binding runs data >series
test "$("$bin" get series '["runs",0,"n"]')" = 1
test "$("$bin" text series '["core"]')" = source
sed 's/:1}/:true}/' data >boolean
reject traces binding runs boolean
sed 's/"core":"source"/"core":"other"/' data >different
reject traces binding runs different
echo '{"core":"old","\u0063ore":"source","generated_c":"c","runs":[{"n":1}]}' >keys
reject traces binding runs keys
reject text series '["runs",1]'
reject body data
printf 'def foo := 1\n\nexample : True := by trivial\n' >generated
printf 'example : True := by trivial\n' >wanted
"$bin" body generated >source
cmp source wanted
echo "Checked receipt and trace binding, generated sources and 12 refusals"
