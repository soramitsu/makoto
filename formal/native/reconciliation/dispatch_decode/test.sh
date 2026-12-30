#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$dir/"
    "${KAMOTSU:-kamotsu}" --package "$dir" build >&2
    bin=$dir/target/debug/dispatch_decode
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
cd "$dir"
reject() {
    status=0
    "$bin" "$@" >out 2>err || status=$?
    [ "$status" = 1 ] && [ ! -s out ] && [ "$(cat err)" = "invalid C dispatch" ] || {
        echo "unexpected result for $label" >&2
        exit 1
    }
}
sample=$here/sample.c
expected=$here/expected.json
"$bin" model "$sample" >out
jq -cS . out >actual
jq -cS . "$expected" | cmp actual -
for group in A64 A64_Empty A64_Demo; do
    # Reuse only the function bounds recorded by the prior reader.
    jq -jRrs --arg g "$group" --slurpfile e "$expected" \
        '$e[0][$g][1] as $p | .[$p[0]:$p[1]]' "$sample" >unit
    "$bin" unit "$group" unit >out
    jq -cS . out >actual
    jq -cS --arg g "$group" '.[$g][0]' "$expected" | cmp actual -
    label="wrong group $group"
    reject unit Wrong unit
    printf '\nextra();\n' >>unit
    label="trailing statement $group"
    reject unit "$group" unit
done
n=0
while IFS='|' read -r label before after; do
    awk -v before="$before" -v after="$after" '
        !done && (i = index($0, before)) {
            $0 = substr($0, 1, i-1) after substr($0, i+length(before))
            done = 1
        }
        { print }
        END { if (!done) exit 1 }
    ' "$sample" >changed
    reject model changed
    n=$((n+1))
done <"$here/edits.txt"
[ "$n" -eq 29 ]
label='nonlocal scratch'
cat "$sample" >changed
printf '\n/* zghz32 */\n' >>changed
reject model changed
# A different legal bit is observable. Its value must reach the
# independent Sail comparison unchanged.
sed 's/zbits != UINT64_C(0b1)/zbits != UINT64_C(0b0)/' "$sample" >changed
"$bin" model changed >out
jq -cS . out >actual
jq -cS '.A64_Demo[0][0][0].invalid=[[2,0]]' "$expected" | cmp actual -
echo 'Three C dispatch definitions, two routes, nested guard, both throws and scratch scopes matched'
echo 'Thirty model edits and six single-function edits rejected. One changed bit preserved.'
