#!/bin/sh
# Search original byte sequences and independently read the saved indices.
set -eu
if [ "$#" -ne 2 ] || [ ! -x "$1" ] || [ ! -x "$2" ]; then
    echo "usage: $0 SEARCH_EXECUTABLE INSPECT_EXECUTABLE" >&2
    exit 2
fi
search=$1 inspect=$2
examples=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-sequence.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
inputs=$tmp/rows
run() {
    "$search" --item samples::energy --inputs "$inputs" "$@" </dev/null > "$tmp/out"
}
expect() {
    if ! grep -Fq "$1" "$tmp/$2"; then
        echo "Missing $1 in $2" >&2
        head -c 2048 "$tmp/$2" >&2
        exit 1
    fi
}
refuse() {
    code=$1
    shift
    status=0
    "$search" --item samples::energy "$@" --save "$tmp/rejected" </dev/null > "$tmp/out" 2> "$tmp/error" || status=$?
    if [ "$status" -ne "$code" ] || [ ! -s "$tmp/error" ] || [ -s "$tmp/out" ] || [ -e "$tmp/rejected" ]; then
        echo "Expected refusal $code without output for $*, got $status" >&2
        cat "$tmp/error" >&2
        exit 1
    fi
}

# An empty frame has cost zero. The companion's two-byte example costs 769.
printf '%s\n' '[[],[]]' > "$inputs"
run
expect '"best":{"input":null,"value":"0","index":' out
expect '"stop":"type-minimum"' out
printf '%s\n' '[[0,255],[255,255]]' > "$inputs"
run --at-most 769
expect '"best":{"input":null,"value":"769","index":0}' out
expect '"stop":"target"' out
printf '%s\n' '[[255,230],[0],[1,1,1]]' > "$inputs"
run
expect '"best":{"input":null,"value":"2","index":1}' out

# Repeat the five-row command fixture. Whitespace does not change the
# digest, which covers "makoto.source.v1\0" followed by the compact JSON.
printf '%s\n' '[[255,230],[3],[4],[1,1,1],[9,9]]' > "$inputs"
run --probes 2 --save "$tmp/part"
expect '"evaluations":2,"reused":0,"outside_domain":0,"rechecks":0,"stop":"budget"' out
printf '%s\n' ' [ [255, 230], [3], [4], [1,1,1], [9,9] ] ' > "$inputs"
run --probes 2 --resume "$tmp/part" --save "$tmp/part"
expect '"evaluations":2,"reused":2,"outside_domain":0,"rechecks":1,"stop":"budget"' out
run --probes 2 --resume "$tmp/part" --save "$tmp/part"
expect '"evaluations":1,"reused":4,"outside_domain":0,"rechecks":1,"stop":"exhausted"' out
expect '"best":{"input":null,"value":"11","index":1}' out
expect '"spans":["2","254","229","229","254","2","482"]' out
run --save "$tmp/whole"
cmp "$tmp/part" "$tmp/whole"
"$inspect" learn --inspect "$tmp/whole" --json > "$tmp/report"
expect '"item":"samples::energy"' report
expect '"input_types":["[u8]"]' report
expect '"output_type":"u32"' report
cat "$examples/learn-shapes/src/samples.mkt" "$examples/learn-shapes/src/samples.spec.mkt" > "$tmp/source"
if command -v sha256sum >/dev/null 2>&1; then
    digest=$(sha256sum < "$tmp/source")
else
    digest=$(shasum -a 256 < "$tmp/source")
fi
expect "\"teacher_model\":\"selfhost-source-sha256:${digest%% *}\"" report
expect '"digest":"sha256:6b7beca1bc83c28862f0baa8366af3f9402459ed984dc50919a17fa1f6188b67"' report
expect '"kind":"sequence","rows":5' report
expect '"feature_min":[0,0,0,0,0,0,0]' report
expect '"features":["length","first","last","min","max","nonzero","sum"]' report
for pair in 0:1459 1:11 2:14 3:15 4:58; do
    expect "{\"index\":${pair%:*},\"value\":\"${pair#*:}\"}" report
done
run --at-most 11 --resume "$tmp/part"
expect '"evaluations":0,"reused":5,"outside_domain":0,"rechecks":1,"stop":"target"' out

# Refuse a false minimum on remeasurement, even when it meets a target.
# Reject incorrect metadata and fabricated input fields on encoded rows.
for edit in 's/"value":"11"/"value":"10"/' 's/"value":"1459"/"value":"4294967296"/' \
    's/"index":0/"index":1/' 's/"index":3/"index":5/' 's/"index":4/"index":4,"input":["9","9"]/' \
    's/"nonzero"/"other"/' 's/"feature_min":\[0/"feature_min":[1/' \
    's/"\[u8\]"/"u8"/' 's/selfhost-source-sha256:[0-9a-f]*/selfhost-source-sha256:00/'; do
    sed "$edit" "$tmp/whole" > "$tmp/changed"
    if cmp -s "$tmp/whole" "$tmp/changed"; then echo "Missed mutation $edit" >&2; exit 1; fi
    refuse 1 --inputs "$inputs" --at-most 11 --resume "$tmp/changed"
done

# All rows have the same seven features and cost. Preserve all three
# indices, including the exact duplicate. Reordering still changes identity.
printf '%s\n' '[[8,1,2,7],[8,2,1,7],[8,1,2,7]]' > "$inputs"
run --probes 1 --save "$tmp/tied"
run --resume "$tmp/tied" --save "$tmp/tied"
expect '"evaluations":2,"reused":1,"outside_domain":0,"rechecks":1,"stop":"exhausted"' out
expect '"spans":["0","0","0","0","0","0","0"]' out
"$inspect" learn --inspect "$tmp/tied" --json > "$tmp/report"
for i in 0 1 2; do expect "{\"index\":$i,\"value\":\"62\"}" report; done
printf '%s\n' '[[8,2,1,7],[8,1,2,7],[8,1,2,7]]' > "$inputs"
refuse 1 --inputs "$inputs" --resume "$tmp/tied"
refuse 2 --resume "$tmp/tied"
refuse 2 --bounds '[[0,255]]'
refuse 2 --inputs "$inputs" --bounds '[[0,255]]'
refuse 2 --inputs "$inputs" --at-most 4294967296

# Validate the entire pool even with a single probe. Elements are JSON
# integers in 0..255, including in rows beyond the first measurement.
for bad in '{}' '[]' '[[0]]' '[[0],1]' '[[0],[-1]]' '[[0],[256]]' '[[0],["1"]]' \
    '[[0],[true]]' '[[0],[null]]' '[[0],[1.0]]' '[[0],[1e0]]' '[[0],[[1]]]'; do
    printf '%s\n' "$bad" > "$inputs"
    refuse 1 --inputs "$inputs" --probes 1
done

# Hit both sides of the row count, per-sequence and total element caps.
awk 'BEGIN { printf "[[0]"; for (i=1; i<4096; i++) printf ",[0]"; print "]" }' > "$inputs"
run --probes 1
expect '"value":"2"' out
sed 's/]$/,[0]]/' "$inputs" > "$tmp/too-many"
refuse 1 --inputs "$tmp/too-many" --probes 1
awk 'BEGIN { printf "[[0],[0"; for (i=1; i<4097; i++) printf ",0"; print "]]" }' > "$inputs"
refuse 1 --inputs "$inputs" --probes 1
awk 'BEGIN {
    printf "["
    for (i=0; i<64; i++) {
        if (i) printf ","
        printf "[255"
        for (j=1; j<4096; j++) printf ",255"
        printf "]"
    }
    print "]"
}' > "$inputs"
run --probes 1
expect '"value":"3141632"' out
sed 's/]$/,[0]]/' "$inputs" > "$tmp/too-many"
refuse 1 --inputs "$tmp/too-many" --probes 1

# Keep the candidate JSON valid at the 16 MiB snapshot limit and beyond.
dd if=/dev/zero bs=1048576 count=16 2>/dev/null | LC_ALL=C tr '\000' ' ' > "$inputs"
printf '[[0],[1]]' | dd of="$inputs" conv=notrunc 2>/dev/null
[ "$(wc -c < "$inputs")" -eq 16777216 ]
run
expect '"best":{"input":null,"value":"2","index":0}' out
printf ' ' >> "$inputs"
refuse 1 --inputs "$inputs"
echo 'Sequence features, original indices, resume, limits and refusal checks passed.'
