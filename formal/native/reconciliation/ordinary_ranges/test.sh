#!/bin/sh
set -eu

here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/ordinary_ranges
else
    bin=$1
fi
cd "$temp"
reject() {
    if "$bin" "$@" >out 2>err || [ -s out ]; then
        echo "Unexpected acceptance of $*" >&2
        exit 1
    fi
    grep -q 'invalid ordinary range' err
}
matches() {
    test "$(shasum -a 256 "$1" | cut -d' ' -f1)" = "$2"
}
# Expected file hashes come from the independent Python drivers.
jq -cn '[range(95)|[.,["moveP","extend","recip","rsqrt","divide"][.%5],.,[],
        [["b0","b5","b6","b7","b8"][.%5],"b3",["b2","b32","b58","b14","b16"][.%5],
        ["b69","b130","b131","b132"][.%4],"b1",["b58","b14"][.%2]]]]' > rows
set -- "$here/Ticket.lean.in" "$here/evidence.json" "$here/RemainingRangeRows.lean.in"
"$bin" rows "$@" > module
matches module 7b8ff4f60030ea53c5bf038e42b9d86562c08150cbf891e0658b927b8847f8f8
for edit in 'del(.[0])' '.[1][0]=0' '.[0][2]=4817' '.[2][3]=["p1"]' '.[0][4][1]="s21"' \
            '.[0][4][0]="b1"' '.[2][4][2]="b1"' '.[0][4][3]="b1"' '.[1][4][5]="b1"'; do
    jq -c "$edit" rows > bad
    reject bad "$@"
done
echo 'Matched 95 range proofs and rejected changed operands, order and histories.'
