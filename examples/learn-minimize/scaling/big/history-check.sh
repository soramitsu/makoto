#!/bin/sh
# Check variable-depth histories against the original rows and saved costs.
set -eu
if [ "$#" -ne 2 ] || [ ! -x "$1" ] || [ ! -x "$2" ]; then
    echo "usage: $0 SEARCH_EXECUTABLE INSPECT_EXECUTABLE" >&2
    exit 2
fi
search=$1 inspect=$2
example=$(CDPATH='' cd "$(dirname "$0")/../../../learn-recursive" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-history.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
rows=$tmp/rows
run() {
    "$search" --item history::score --inputs "$rows" "$@" </dev/null > "$tmp/out"
}
expect() {
    if ! grep -Fq "$1" "$tmp/$2"; then
        echo "Missing $1 in $2" >&2
        head -c 2048 "$tmp/$2" >&2
        exit 1
    fi
}
report() {
    "$inspect" learn --inspect "$tmp/$1" --json > "$tmp/report"
}
refuse() {
    code=$1
    shift
    status=0
    "$search" --item history::score "$@" --save "$tmp/rejected" </dev/null > "$tmp/out" 2> "$tmp/error" || status=$?
    if [ "$status" -ne "$code" ] || [ ! -s "$tmp/error" ] || [ -s "$tmp/out" ] || [ -e "$tmp/rejected" ]; then
        echo "Expected refusal $code without output for $*, got $status" >&2
        cat "$tmp/error" >&2
        exit 1
    fi
}

# The first row reaches the type minimum. The remaining eleven still
# determine the shape, spans and digest of the complete candidate pool.
cp "$example/histories.json" "$rows"
run --save "$tmp/fixture"
expect '"best":{"input":null,"value":"0","index":0}' out
expect '"evaluations":1,"reused":0,"outside_domain":0,"rechecks":0,"stop":"type-minimum"' out
expect '"spans":["255","1","255"]' out
report fixture
expect '"item":"history::score"' report
expect '"input_types":["Node"]' report
expect '"output_type":"u16"' report
expect '"kind":"recursive","rows":12' report
expect '"features":["root.value","root.tail?","root.tail.value"]' report
expect '"feature_min":[0,0,0]' report
expect '"observations":[{"index":0,"value":"0"}]' report
# SHA-256 over "makoto.source.v1\0" and compact JSON with sorted keys.
expect '"digest":"sha256:56d03873d56a681885f9961000196f522819a813d7456849433a0a1644843888"' report
cat "$example/src/history.mkt" "$example/src/history.spec.mkt" > "$tmp/source"
if command -v sha256sum >/dev/null 2>&1; then
    digest=$(sha256sum < "$tmp/source")
else
    digest=$(shasum -a 256 < "$tmp/source")
fi
expect "\"teacher_model\":\"selfhost-source-sha256:${digest%% *}\"" report

# The teacher reads just two values. Retain the deeper readings for
# distance, the zero-valued tail at index 4 and the duplicate at index 5.
leaf='{"value":7,"tail":null}'
pair='{"value":1,"tail":{"value":7,"tail":null}}'
four='{"value":6,"tail":{"value":7,"tail":{"value":8,"tail":{"value":9,"tail":null}}}}'
high='{"value":255,"tail":{"value":255,"tail":null}}'
zero='{"value":7,"tail":{"value":0,"tail":null}}'
printf '[%s,%s,%s,%s,%s,%s]\n' "$leaf" "$pair" "$four" "$high" "$zero" "$leaf" > "$rows"
run --save "$tmp/whole"
expect '"best":{"input":null,"value":"9","index":1}' out
expect '"evaluations":6,"reused":0,"outside_domain":0,"rechecks":0,"stop":"exhausted"' out
expect '"spans":["254","1","255","1","8","1","9"]' out
report whole
expect '"digest":"sha256:cb1c056e3726204c92c772b281de266f203ed6f1c2b668b7acefa9eac908accd"' report
expect '"features":["root.value","root.tail?","root.tail.value","root.tail.tail?","root.tail.tail.value","root.tail.tail.tail?","root.tail.tail.tail.value"]' report
expect '"feature_min":[0,0,0,0,0,0,0]' report
for pair_cost in 0:14 1:9 2:19 3:765 4:14 5:14; do
    expect "{\"index\":${pair_cost%:*},\"value\":\"${pair_cost#*:}\"}" report
done

# A split run must survive key reordering and equivalent escape spellings.
run --probes 2 --save "$tmp/part"
expect '"evaluations":2,"reused":0,"outside_domain":0,"rechecks":0,"stop":"budget"' out
reordered='{"tail":{"tail":{"tail":{"tail":null,"value":9},"value":8},"value":7},"value":6}'
escaped='{"tail": null, "\u0076\u0061\u006c\u0075\u0065": 7}'
printf '[ %s, %s, %s, %s, %s, %s ]\n' "$escaped" "$pair" "$reordered" "$high" "$zero" "$leaf" > "$rows"
run --resume "$tmp/part" --save "$tmp/part"
expect '"evaluations":4,"reused":2,"outside_domain":0,"rechecks":1,"stop":"exhausted"' out
cmp "$tmp/part" "$tmp/whole"
run --resume "$tmp/whole" --at-most 9
expect '"evaluations":0,"reused":6,"outside_domain":0,"rechecks":1,"stop":"target"' out

# Remeasure the winner before trusting a target. Keep the shape, costs
# and original indices bound to this pool, even for ignored tail values.
for edit in 's/"value":"9"/"value":"8"/' 's/"value":"765"/"value":"65536"/' \
    's/"index":2/"index":6/' 's/"index":4/"index":5/' 's/"index":1/"index":1,"input":["1","7"]/' \
    's/"root\.tail?"/"root.tail"/' 's/"feature_min":\[0/"feature_min":[1/' 's/"Node"/"u8"/'; do
    sed "$edit" "$tmp/whole" > "$tmp/edited"
    if cmp -s "$tmp/whole" "$tmp/edited"; then echo "Missed mutation $edit" >&2; exit 1; fi
    refuse 1 --inputs "$rows" --resume "$tmp/edited" --at-most 9
done
sed 's/"value":9/"value":10/' "$rows" > "$tmp/changed"
refuse 1 --inputs "$tmp/changed" --resume "$tmp/whole"
refuse 2 --resume "$tmp/whole"
refuse 2 --inputs "$rows" --bounds '[[0,255]]'
refuse 2 --inputs "$rows" --guide history::preview
refuse 2 --inputs "$rows" --guide estimate::second
refuse 2 --inputs "$rows" --at-most -1
refuse 2 --inputs "$rows" --at-most 65536

# An absent tail and a present zero have the same score. Only the
# presence bit distinguishes them. A leaf-only pool needs no such bit.
printf '[%s,%s]\n' "$leaf" "$zero" > "$rows"
run
expect '"spans":["0","1","0"]' out
printf '[%s,{"value":255,"tail":null}]\n' "$leaf" > "$rows"
run --save "$tmp/leaves"
expect '"spans":["248"]' out
report leaves
expect '"features":["root.value"]' report
expect '"feature_min":[0]' report

# Eight nodes have fifteen coordinates. A ninth would need seventeen.
chain=null
for value in 8 7 6 5 4 3 2 1; do
    chain=$(printf '{"value":%s,"tail":%s}' "$value" "$chain")
done
printf '[%s,%s]\n' "$leaf" "$chain" > "$rows"
run --save "$tmp/deep"
expect '"best":{"input":null,"value":"4","index":1}' out
expect '"spans":["6","1","2","1","3","1","4","1","5","1","6","1","7","1","8"]' out
report deep
expect '"feature_min":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]' report
expect '"root.tail.tail.tail.tail.tail.tail.tail?","root.tail.tail.tail.tail.tail.tail.tail.value"]' report
printf '[%s,{"value":0,"tail":%s}]\n' "$leaf" "$chain" > "$rows"
refuse 1 --inputs "$rows" --probes 1

# Validate the complete pool before taking one probe. Only tails may
# be null. Check field names, types and byte bounds at multiple levels.
printf '[%s]\n' "$leaf" > "$rows"
refuse 1 --inputs "$rows"
while IFS= read -r bad; do
    printf '[%s,%s]\n' "$leaf" "$bad" > "$rows"
    refuse 1 --inputs "$rows" --probes 1
done <<'INVALID'
null
[]
{}
{"value":1}
{"tail":null}
{"value":1,"next":null}
{"value":1,"tail":null,"extra":0}
{"value":1,"value":2,"tail":null}
{"value":1,"tail":null,"\u0074ail":null}
{"value":-1,"tail":null}
{"value":-0,"tail":null}
{"value":256,"tail":null}
{"value":null,"tail":null}
{"value":"1","tail":null}
{"value":true,"tail":null}
{"value":1.0,"tail":null}
{"value":1e0,"tail":null}
{"value":1,"tail":[]}
{"value":1,"tail":false}
{"value":1,"tail":"null"}
{"value":1,"tail":{"value":1}}
{"value":1,"tail":{"value":1,"tail":null,"extra":2}}
{"value":1,"tail":{"value":2,"tail":{"value":256,"tail":null}}}
{"value":1,"tail":null,}
INVALID

# Fill all fifteen columns at the row limit. Duplicates keep their indices.
awk -v node="$chain" 'BEGIN { printf "[%s",node; for(i=1;i<4096;i++) printf ",%s",node; print "]" }' > "$rows"
run --probes 1
expect '"best":{"input":null,"value":"4","index":0}' out
expect '"spans":["0","0","0","0","0","0","0","0","0","0","0","0","0","0","0"]' out
sed 's/]$/,{"value":7,"tail":null}]/' "$rows" > "$tmp/over"
refuse 1 --inputs "$tmp/over" --probes 1
echo 'History measurements, presence bits, depth limits, resume and refusals passed.'
