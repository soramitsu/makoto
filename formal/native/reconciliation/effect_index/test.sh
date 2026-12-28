#!/bin/sh
set -eu

here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/effect_index
else
    bin=$1
fi
cd "$temp"
jq -cn -f "$here/fixture.jq" > packet
# Each item is a single-line JSON document, as in an authenticated packet.
jq -c '.[]' packet | awk '{print > ("arg" NR)}'
check_inventory() {
    "$bin" arg1 arg2 arg3 arg4 arg5 arg6 arg7 arg8 arg9 arg10 arg11 arg12 \
        arg13 arg14 arg15 arg16 arg17 arg18 arg19 arg20 arg21 arg22
}
check_inventory > actual
# Digest of the original summary lines, separator and complete CSV.
test "$(shasum -a 256 actual | cut -d' ' -f1)" = 6f01e59e9f46c015528a8e82306383d2a863d46bb44d1c3daf0a45061af0671c
test "$(wc -l < actual | tr -d ' ')" = 2583
reject() {
    mv "$1" clean
    jq -c "$2" clean > "$1"
    if check_inventory >out 2>err || [ -s out ]; then
        echo "unexpected acceptance of $1 $2" >&2
        exit 1
    fi
    grep -q 'invalid effect inventory' err
    mv clean "$1"
}
reject arg3 '.[0][1]=100000'
reject arg1 'del(.z0)'
reject arg2 '.d0.target=100000'
reject arg2 '.d0.calls[0][0]=[]'
reject arg2 '.d0.calls[0][1]=[]'
reject arg4 'del(.[-1])'
reject arg5 'del(.z0)'
reject arg7 'del(.z64)'
reject arg8 'del(.[1])'
reject arg9 'del(.[1])'
reject arg10 '.[0][2]=100000'
reject arg13 'del(.[0])'
reject arg20 '.[0][1][2]=[]'
reject arg22 '.[1][0]=100000'
reject arg3 '.[0] as $x | .[0]=.[1] | .[1]=$x'
reject arg15 '. += ["z0"]'
echo "Matched all 2,573 rows and eight family totals, rejected 16 inventory changes"
