#!/bin/sh
# Historical scanners and Lean emitters supplied the independent fixture bytes.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/word_checks
else
    bin=$1
fi
cd "$tmp"
reject() {
    if "$bin" "$@" > out 2> err || [ -s out ]; then
        echo "unexpected acceptance of $*" >&2
        exit 1
    fi
    grep -q 'invalid conversion' err
}
matches() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}
"$bin" runtime "$here/runtime.json" "$here/Runtime.lean.in" > runtime
matches runtime 8ecacf9d871eb096e47dab6c716d88f723505c706a8536005b6f53db8141e4ac
"$bin" widths "$here/widths.json" "$here/Widths.lean.in" > widths
matches widths c05468326e2e928fbbbbf1dd0be09bb8ea540651f8062a6cf857b41d6651a734
test "$("$bin" choices "$here/choices.json")" = true
for edit in \
    '.[0] |= sub("__UNKNOWN_integer";"other")' \
    '.[1].zCPYSizzeChoice |= sub("INT64_C\\(0\\)";"INT64_C(1)")' \
    '.[1].zSETSizzeChoice |= sub("tmp";"changed")' \
    '.[1].zCPYSizzeChoice |= sub("out";"changed")' \
    '.[1].zSETSizzeChoice |= sub("goto";"break")'; do
    jq -c "$edit" "$here/choices.json" > bad
    reject choices bad
done
for edit in \
    '.[0][0][1][0][0][0]="other"' \
    '.[1] += [["cutoff"]]' \
    '.[1]=[]' \
    '.[2][0][2]="zed: bits(9)"' \
    '.[2][0][1].parameters[0][2]="bits(64)"' \
    '.[2][2][3] |= sub("32";"65")'; do
    jq -c "$edit" "$here/runtime.json" > bad
    reject runtime bad "$here/Runtime.lean.in"
done
for edit in \
    '.[0][3]=""' \
    '.[0][4][0][1][2][2][1]="false"' \
    '.[0][4][1][1][2][0][1]="0b01"' \
    '.[0][4][3][1][2][0][2][1]="30"' \
    '.[0][4][8][1][2][0][1]="zUnknown"' \
    '.[1][2]="x:bits(9)"' \
    '.[2][1].parameters[2][0]="other"' \
    '.[2][5][0][3][0][3][0][2]=64' \
    '.[3][5][0][3][3][2]="other"' \
    '.[3][5][0][3][3][3][0][1][1]=1' \
    '.[2][5] += .[2][5]'; do
    jq -c "$edit" "$here/widths.json" > bad
    reject widths bad "$here/Widths.lean.in"
done
echo 'Matched masks, conversions, size choices, width evidence, Lean source and 22 refusals.'
