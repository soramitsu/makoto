#!/bin/sh
# Core-trace edits and private image counterexamples. Changed images are never launched.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if test "$#" = 0; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    bin="$work/target/debug/read_controls"
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$work"
deny() {
    if "$bin" "$@" >out 2>err || test -s out; then
        echo "accepted invalid $*" >&2
        exit 1
    fi
    grep -q 'invalid read control' err
}
# The golden digest covers the exact ten JSON texts and the labels
# captured from the independent trace editor.
"$bin" traces "$here/traces.json" >cases
test "$(shasum -a 256 cases | cut -d' ' -f1)" = a6aaa1ae16573e8aa0a96b1aee97a3684492b239968ccc9f1e96dcaab0dc5677
jq 'del(.runs[-1])' "$here/traces.json" >short
deny traces short
"$bin" check "$here/traces.json" "$here/observed.json" >labels
jq -e '.==["ignored read error","key error as miss","wrong byte comparison","value error as miss"]' labels >/dev/null

# Sparse bytes for the original branches, comparison and result tag.
echo '{"base":0,"offset":0,"main":0,"show":1024,"constants":[1536]}' >layout
xxd -r >image <<'HEX'
000002ac: a010 0036
0000049c: 0b00 0014
000005a8: 3f9d 0171
00000600: 0100 0000 0000 0000
HEX
for i in 0 1 2 3; do
    case "$i" in
        0) patch='000002ac: a010 0037'; failure=21 ;;
        1) patch='0000049c: 5200 0014'; failure=21 ;;
        2) patch='000005a8: 3f99 0171'; failure=null ;;
        3) patch='00000600: 00'; failure=17 ;;
    esac
    cp image expected
    echo "$patch" | xxd -r - expected
    "$bin" "$i" layout image >actual
    { echo "$failure"; cat expected; } | cmp - actual
    deny "$i" layout expected
    for mutation in 'allocations=7' 'status=7' 'stdout=[]'; do
        jq -cS ".[$i].$mutation" "$here/observed.json" >wrong
        deny check "$here/traces.json" wrong
    done
done
echo "read_controls passed"
