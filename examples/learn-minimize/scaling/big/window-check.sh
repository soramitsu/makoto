#!/bin/sh
# Check signed window costs and the seven sequence features independently.
set -eu
if [ "$#" -ne 2 ] || [ ! -x "$1" ] || [ ! -x "$2" ]; then
    echo "usage: $0 SEARCH_EXECUTABLE INSPECT_EXECUTABLE" >&2
    exit 2
fi
search=$1 inspect=$2
examples=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-window.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
rows=$tmp/readings
run() {
    "$search" --item window::drift --inputs "$rows" "$@" </dev/null > "$tmp/out"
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
    "$search" --item window::drift "$@" --save "$tmp/rejected" </dev/null > "$tmp/out" 2> "$tmp/error" || status=$?
    if [ "$status" -ne "$code" ] || [ ! -s "$tmp/error" ] || [ -s "$tmp/out" ] || [ -e "$tmp/rejected" ]; then
        echo "Expected refusal $code without output for $*, got $status" >&2
        cat "$tmp/error" >&2
        exit 1
    fi
}

# The four companion examples and both directions across the full i8
# range. The last two rows set the sum extrema at -317 and 208.
printf '%s\n' '[[],[7],[8,4,3],[0,2,5],[-128,127],[127,-128],[-90,-127,0,-100],[100,8,100]]' > "$rows"
run --save "$tmp/whole"
expect '"best":{"input":null,"value":"-255","index":5}' out
expect '"evaluations":8,"reused":0,"outside_domain":0,"rechecks":0,"stop":"exhausted"' out
expect '"spans":["4","255","255","136","127","3","525"]' out
"$inspect" learn --inspect "$tmp/whole" --json > "$tmp/report"
expect '"item":"window::drift"' report
expect '"input_types":["Vec<i8>"]' report
expect '"output_type":"i16"' report
expect '"kind":"sequence","rows":8' report
expect '"features":["length","first","last","min","max","nonzero","sum"]' report
expect '"feature_min":[0,-128,-128,-128,-128,0,-524288]' report
# SHA-256 over "makoto.source.v1\0" followed by the compact input list.
expect '"digest":"sha256:4719818f0148fb3bbdbba5f6b5071c9054fa83da264acd539c2ccbb74403e811"' report
cat "$examples/learn-recursive/src/window.mkt" "$examples/learn-recursive/src/window.spec.mkt" > "$tmp/source"
if command -v sha256sum >/dev/null 2>&1; then
    digest=$(sha256sum < "$tmp/source")
else
    digest=$(shasum -a 256 < "$tmp/source")
fi
expect "\"teacher_model\":\"selfhost-source-sha256:${digest%% *}\"" report
for pair in 0:0 1:0 2:-5 3:5 4:255 5:-255 6:-10 7:0; do
    expect "{\"index\":${pair%:*},\"value\":\"${pair#*:}\"}" report
done

# Splitting the search and reformatting the same rows preserves the log.
run --probes 3 --save "$tmp/part"
expect '"evaluations":3,"reused":0,"outside_domain":0,"rechecks":0,"stop":"budget"' out
printf '%s\n' ' [ [], [7], [8,4,3], [0,2,5], [-128, 127], [127, -128], [-90,-127,0,-100], [100,8,100] ] ' > "$rows"
run --resume "$tmp/part" --save "$tmp/part"
expect '"evaluations":5,"reused":3,"outside_domain":0,"rechecks":1,"stop":"exhausted"' out
cmp "$tmp/part" "$tmp/whole"
run --resume "$tmp/whole" --at-most -255
expect '"evaluations":0,"reused":8,"outside_domain":0,"rechecks":1,"stop":"target"' out
expect '"at_most":"-255","target_met":true' out
# The i16 minimum is a legal target beyond the reach of any i8 pair.
status=0
run --at-most -32768 || status=$?
[ "$status" -eq 1 ]
expect '"best":{"input":null,"value":"-255","index":5}' out
expect '"stop":"exhausted"' out
expect '"at_most":"-32768","target_met":false' out

# A forged minimum meets the target on paper. Require a fresh measurement
# and reject observations outside i16, even when they would never win.
for edit in 's/"value":"-255"/"value":"-256"/' 's/"value":"255"/"value":"32768"/' \
    's/"value":"-5"/"value":"-32769"/' 's/-524288/-524287/' 's/Vec<i8>/[i8]/' 's/"i16"/"u16"/'; do
    sed "$edit" "$tmp/whole" > "$tmp/edited"
    if cmp -s "$tmp/whole" "$tmp/edited"; then echo "Missed mutation $edit" >&2; exit 1; fi
    refuse 1 --inputs "$rows" --resume "$tmp/edited" --at-most -255
done

# Distinct rows with identical reductions and costs keep separate indices.
printf '%s\n' '[[3,-5,1,-2],[3,1,-5,-2],[3,-5,1,-2]]' > "$rows"
run --save "$tmp/ties"
expect '"spans":["0","0","0","0","0","0","0"]' out
"$inspect" learn --inspect "$tmp/ties" --json > "$tmp/report"
for i in 0 1 2; do expect "{\"index\":$i,\"value\":\"-5\"}" report; done
printf '%s\n' '[[3,1,-5,-2],[3,-5,1,-2],[3,-5,1,-2]]' > "$rows"
refuse 1 --inputs "$rows" --resume "$tmp/ties"
refuse 2 --bounds '[[-128,127]]'
refuse 2 --inputs "$rows" --guide estimate::second
refuse 2 --inputs "$rows" --guide window::preview
refuse 2 --inputs "$rows" --at-most -32769
refuse 2 --inputs "$rows" --at-most 32768

# Validate every row before probing. A zero value must be an integer token.
for bad in '[]' '[[0]]' '[[0],1]' '[[0],[-129]]' '[[0],[128]]' '[[0],["-1"]]' \
    '[[0],[true]]' '[[0],[null]]' '[[0],[-0]]' '[[0],[-1.0]]' '[[0],[1e0]]' '[[0],[[1]]]'; do
    printf '%s\n' "$bad" > "$rows"
    refuse 1 --inputs "$rows" --probes 1
done

# At 4096 readings, the sum spans -524288 through 520192.
awk 'BEGIN {
    printf "[[-128"
    for (i=1; i<4096; i++) printf ",-128"
    printf "],[127"
    for (i=1; i<4096; i++) printf ",127"
    print "]]"
}' > "$rows"
run
expect '"best":{"input":null,"value":"0","index":' out
expect '"spans":["0","255","255","255","255","0","1044480"]' out
sed 's/]]$/,-1]]/' "$rows" > "$tmp/long"
refuse 1 --inputs "$tmp/long" --probes 1
echo 'Signed window measurements, feature bounds, saved indices and refusals passed.'
