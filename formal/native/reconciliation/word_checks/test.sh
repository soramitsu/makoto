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

# Controlled populations reproduce both complete report formats. Repeat
# actual terms from the small fixtures, retaining two guarded conversions.
jq -c '.[0][0][1] = [range(353) as $i | .[0][0][1][0]]
    | .[2][0][3] = ((.[2][0][3]*1124) + "CONVERT_OF(lbits, fbits)(za, UINT64_C(32), true);")
    | .[2][1][3] *= 2096' "$here/runtime.json" > words
jq -c '[.[0],.[2],.[3]] | .[0][3] *= 458
    | .[0][4] = [range(458) as $i | .[0][4][]]' "$here/widths.json" > producers
"$bin" runtime-report words "$here/Runtime.lean.in" "$here/choices.json" > masks
"$bin" widths-report producers "$here/Widths.lean.in" > sizes
matches masks c793b6554474703e6e28063f46e08e1fe1d651b3ff1be17b81c90df635df446f
matches sizes 28ced21c3cadb5c91ff0bf8d5548d7d9ff791b877e37692966ae73b4df3b45f1
reject runtime-report "$here/runtime.json" "$here/Runtime.lean.in" "$here/choices.json"
reject widths-report "$here/widths.json" "$here/Widths.lean.in"
for edit in '.[0][0][1] |= .[1:]' '.[2][1][3]=""' '.[2][0][2]=""'; do
    jq -c "$edit" words > bad
    reject runtime-report bad "$here/Runtime.lean.in" "$here/choices.json"
done
jq -c '.[0]=""' "$here/choices.json" > bad
reject runtime-report words "$here/Runtime.lean.in" bad
# Keep the total fixed while replacing one guarded producer.
jq -c --slurpfile f "$here/widths.json" '.[1]=$f[0][1]' producers > bad
reject widths-report bad "$here/Widths.lean.in"
jq -c '.[0][3] *= 2 | .[0][4] += .[0][4]' producers > bad
reject widths-report bad "$here/Widths.lean.in"
echo 'Matched mask and width reports, size choices, Lean source and 30 refusals.'
