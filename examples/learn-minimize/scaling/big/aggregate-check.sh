#!/bin/sh
# Keep parameter types in the checkpoint and flatten coordinates for search.
set -eu
if [ "$#" -ne 2 ] || [ ! -x "$1" ] || [ ! -x "$2" ]; then
    echo "usage: $0 SEARCH_EXECUTABLE INSPECT_EXECUTABLE" >&2
    exit 2
fi
search=$1 inspect=$2
examples=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-aggregate.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

run() {
    "$search" "$@" </dev/null > "$tmp/out"
}
expect() {
    if ! grep -Fq "$1" "$tmp/$2"; then
        echo "Missing $1 in $2" >&2
        cat "$tmp/$2" >&2
        exit 1
    fi
}
report() {
    "$inspect" learn --inspect "$1" --json > "$tmp/report"
    expect "\"item\":\"$2\"" report
    expect "\"input_types\":[\"$3\"]" report
    expect "\"output_type\":\"$4\"" report
    cat "$examples/$5.mkt" "$examples/$5.spec.mkt" > "$tmp/source"
    if [ "$2" = codec::decode ]; then cat "$examples/$5.proof.mkt" >> "$tmp/source"; fi
    if command -v sha256sum >/dev/null 2>&1; then
        digest=$(sha256sum < "$tmp/source")
    else
        digest=$(shasum -a 256 < "$tmp/source")
    fi
    expect "\"teacher_model\":\"selfhost-source-sha256:${digest%% *}\"" report
}
refuse() {
    code=$1
    shift
    status=0
    "$search" "$@" --save "$tmp/rejected" </dev/null > "$tmp/out" 2> "$tmp/error" || status=$?
    if [ "$status" -ne "$code" ] || [ ! -s "$tmp/error" ] || [ -s "$tmp/out" ] || [ -e "$tmp/rejected" ]; then
        echo "Expected refusal $code without output for $*, got $status" >&2
        cat "$tmp/error" >&2
        exit 1
    fi
}

meter=meter::score
pixels=pixels::opaque
codec=codec::decode
inputs="$tmp/rows"

# Pixel fields are red then green. The weights in meter.spec.mkt are 3 and 5.
run --item "$meter" --bounds '[[0,0],[0,0]]' --at-most 7 --save "$tmp/black"
expect '"best":{"input":["0","0"],"value":"7"}' out
report "$tmp/black" "$meter" Pixel u16 learn-general/src/meter
printf '%s\n' '[[0,1],[1,0],[255,255]]' > "$inputs"
run --item "$meter" --inputs "$inputs" --probes 1 --save "$tmp/partial"
run --item "$meter" --inputs "$inputs" --resume "$tmp/partial" --save "$tmp/pool"
expect '"best":{"input":["1","0"],"value":"10","index":1}' out
expect '"evaluations":2,"reused":1,"outside_domain":0,"rechecks":1,"stop":"exhausted"' out
report "$tmp/pool" "$meter" Pixel u16 learn-general/src/meter
expect '"index":0,"input":["0","1"],"value":"12"' report
expect '"index":2,"input":["255","255"],"value":"2047"' report
run --item "$meter" --inputs "$inputs" --save "$tmp/whole"
cmp "$tmp/pool" "$tmp/whole"

# The shared array argument has three byte coordinates. The source example
# packs 17,34,51 as 0xff112233, and white is the largest u32.
run --bounds '[[17,17],[34,34],[51,51]]' --item "$pixels" --save "$tmp/rgb"
expect '"best":{"input":["17","34","51"],"value":"4279312947"}' out
report "$tmp/rgb" "$pixels" '[u8; 3]' u32 metal-map/src/pixels
run --item "$pixels" --resume "$tmp/rgb" --at-most 4279312947
expect '"evaluations":0,"reused":1,"outside_domain":0,"rechecks":1,"stop":"target"' out
printf '%s\n' '[[255,255,255],[0,0,0]]' > "$inputs"
run --item "$pixels" --inputs "$inputs" --save "$tmp/colors"
expect '"best":{"input":["0","0","0"],"value":"4278190080","index":1}' out
report "$tmp/colors" "$pixels" '[u8; 3]' u32 metal-map/src/pixels
expect '"index":0,"input":["255","255","255"],"value":"4294967295"' report

# The value array in codec.spec.mkt is little-endian. Swapping the bytes
# changes the cost from 0x1234 to 0x3412.
printf '%s\n' '[[18,52],[52,18]]' > "$inputs"
run --item "$codec" --inputs "$inputs" --save "$tmp/bytes"
expect '"best":{"input":["52","18"],"value":"4660","index":1}' out
report "$tmp/bytes" "$codec" '[u8; 2]' u16 codec/src/codec
expect '"index":0,"input":["18","52"],"value":"13330"' report
run --item "$codec" --bounds '[[null,null],[null,null]]' --probes 1 --save "$tmp/box"
report "$tmp/box" "$codec" '[u8; 2]' u16 codec/src/codec
expect '"domain":{"kind":"box","max":["255","255"],"min":["0","0"]}' report

# The inspector can read these internally consistent files. Only the
# runner knows the expected function, type identity and flattened width.
for edit in 's/"\[u8; 3\]"/"u8","u8","u8"/' 's/"\[u8; 3\]"/"\&[u8; 3]"/' \
    's/"\[u8; 3\]"/"[u8; 2]"/' 's/"17","34","51"/"17","34"/g' \
    's/"u32"/"u64"/' 's/pixels::opaque/pixels::other/' 's/selfhost-source-sha256:/selfhost-source-sha256:0/'; do
    sed "$edit" "$tmp/rgb" > "$tmp/changed"
    if cmp -s "$tmp/changed" "$tmp/rgb"; then echo "Missed mutation $edit" >&2; exit 1; fi
    "$inspect" learn --inspect "$tmp/changed" --json > "$tmp/report"
    refuse 1 --item "$pixels" --resume "$tmp/changed"
done
sed 's/"Pixel"/"u8","u8"/' "$tmp/black" > "$tmp/changed"
refuse 1 --item "$meter" --resume "$tmp/changed"
# Both signatures expand to two u8 coordinates and have the same output type.
refuse 1 --item "$meter" --inputs "$inputs" --resume "$tmp/bytes"

refuse 2 --item "$pixels" --bounds '[[0,255],[0,255]]'
refuse 2 --item "$meter" --bounds '[[0,255],[0,256]]'
refuse 2 --item "$codec" --bounds '[[-1,null],[0,255]]'
refuse 2 --item "$codec" --at-most 65536
for bad in '[[1,2,3],[4,5]]' '[[1,2,3],[1,2,3,4]]' '[[1,2,3],[[4,5,6]]]' \
    '[[1,2,3],[1,2,256]]' '[[1,2,3],["+01","02",3]]'; do
    printf '%s\n' "$bad" > "$inputs"
    refuse 1 --probes 1 --item "$pixels" --inputs "$inputs"
done
printf '%s\n' '[[1,2],[{"red":3,"green":4}]]' > "$inputs"
refuse 1 --item "$meter" --inputs "$inputs"
echo 'Copy record, shared array, value array and saved aggregate identity checks passed.'
