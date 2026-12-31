#!/bin/sh
# Exercise typed objectives through the live CLI and independent v1 reader.
set -eu
if [ "$#" -ne 2 ] || [ ! -x "$1" ] || [ ! -x "$2" ]; then
    echo "usage: $0 SEARCH_EXECUTABLE INSPECT_EXECUTABLE" >&2
    exit 2
fi
search=$1 inspect=$2
examples=$(CDPATH='' cd "$(dirname "$0")/../../.." && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-typed.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

run() {
    "$search" "$@" </dev/null > "$tmp/out"
}
miss() {
    status=0
    "$search" "$@" </dev/null > "$tmp/out" 2> "$tmp/error" || status=$?
    [ "$status" -eq 1 ] && [ ! -s "$tmp/error" ] || exit 1
    expect '"target_met":false' out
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
    expect "\"input_types\":[$3]" report
    expect "\"output_type\":\"$4\"" report
    # Hash the unexpanded function and spec, including the wide constants.
    cat "$examples/$5.mkt" "$examples/$5.spec.mkt" > "$tmp/source"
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

align=calibration::alignment
level=calibration::level
distance=cost::distance
calibration=learn-minimize/src/calibration
cost=learn-bigint/src/cost
max=340282366920938463463374607431768211455
overflow=340282366920938463463374607431768211456
setpoint=245003304183075693693629717350873112248
center=1606938044258990275541962092341162602522202993782792835301393
floor=340282366920938463463374607431768211463
inputs="$tmp/inputs"

# Both null endpoints inherit the declared signed limits, even if the
# --item option comes last. The midpoint of the full stage is (0,0).
run --bounds '[[null,null],[null,null]]' --at-most 2147483647 --save "$tmp/stage" --item "$align"
expect '"best":{"input":["0","0"],"value":"20104"}' out
expect '"spans":["65535","65535"],"at_most":"2147483647","target_met":true' out
report "$tmp/stage" "$align" '"i16","i16"' i32 "$calibration"
expect '"domain":{"kind":"box","max":["32767","32767"],"min":["-32768","-32768"]}' report
run --item "$align" --bounds '[[-7000,-7000],[12000,15000]]' --at-most 301 --resume "$tmp/stage" --save "$tmp/pinned"
expect '"best":{"input":["-7000","12803"],"value":"301"}' out
expect '"spans":["0","3000"]' out
expect '"outside_domain":1,"rechecks":0,"stop":"target"' out
report "$tmp/pinned" "$align" '"i16","i16"' i32 "$calibration"
expect '"outside_domain":[{"input":["0","0"],"value":"20104"}]' report

# Reject changed declarations and check even the excluded coordinates
# and costs before resuming a valid in-domain minimum.
for edit in 's/calibration::alignment/calibration::level/' 's/"i16"/"u16"/' \
    's/"i32"/"i16"/' 's/selfhost-source-sha256:[0-9a-f]*/selfhost-source-sha256:00/' \
    's/"0","0"/"0","32768"/' 's/"20104"/"2147483648"/'; do
    sed "$edit" "$tmp/pinned" > "$tmp/changed"
    if cmp -s "$tmp/changed" "$tmp/pinned"; then echo "Missed mutation $edit" >&2; exit 1; fi
    refuse 1 --item "$align" --resume "$tmp/changed"
    case $edit in
        *32768*|*2147483648*) expect "a saved measurement does not fit the function's types" error ;;
    esac
done

# An open endpoint cannot belong to an i16, even after narrowing.
# A bad recorded value takes priority if both checks fail.
sed 's/"32767"/null/' "$tmp/stage" > "$tmp/open"
refuse 1 --item "$align" --resume "$tmp/open" --bounds '[[0,0],[0,0]]'
expect "the saved domain does not fit the function's types" error
sed 's/"20104"/"2147483648"/' "$tmp/open" > "$tmp/both"
refuse 1 --item "$align" --resume "$tmp/both"
expect "a saved measurement does not fit the function's types" error

# The first two rows must have distinct keys despite the same digits.
# Check i16 extremes, a result above 65535 and the original winning index.
printf '%s\n' '[[1,23],[12,3],["-007302","+12804"],[32767,-32768]]' > "$inputs"
run --item "$align" --inputs "$inputs" --probes 1 --save "$tmp/pool"
miss --at-most -2147483648 --inputs "$inputs" --item "$align" --resume "$tmp/pool" --save "$tmp/pool"
expect '"best":{"input":["-7302","12804"],"value":"2","index":2}' out
expect '"spans":["40069","45572"],"at_most":"-2147483648"' out
expect '"evaluations":3,"reused":1,"outside_domain":0,"rechecks":1,"stop":"exhausted"' out
report "$tmp/pool" "$align" '"i16","i16"' i32 "$calibration"
expect '"index":3,"input":["32767","-32768"],"value":"85639"' report
expect '"rows":4' report
sed 's/"85639"/"2147483648"/' "$tmp/pool" > "$tmp/changed"
refuse 1 --item "$align" --inputs "$inputs" --resume "$tmp/changed"
expect "a saved measurement does not fit the function's types" error

# Full-width calibration, including adjacent settings at the very top.
miss --item "$level" --probes 1 --at-most 0 --save "$tmp/missed"
expect '"stop":"budget"' out
expect "\"spans\":[\"$max\"]" out
run --item "$level" --at-most 0 --resume "$tmp/missed" --save "$tmp/missed"
expect '"target_met":true' out
run --item "$level" --bounds '[[null,null]]' --at-most 0 --save "$tmp/level"
cmp "$tmp/level" "$tmp/missed"
expect "\"best\":{\"input\":[\"$setpoint\"],\"value\":\"0\"}" out
expect '"stop":"target"' out
report "$tmp/level" "$level" '"u128"' u128 "$calibration"
expect "\"domain\":{\"kind\":\"box\",\"max\":[\"$max\"],\"min\":[\"0\"]}" report
run --item "$level" --bounds '[["340282366920938463463374607431768211454",null]]' --save "$tmp/high"
expect '"value":"95279062737862769769744890080895099206"' out
expect '"evaluations":2' out
report "$tmp/high" "$level" '"u128"' u128 "$calibration"
expect "\"input\":[\"$max\"],\"value\":\"95279062737862769769744890080895099207\"" report

run --item "$distance" --probes 32 --save "$tmp/distance"
expect "\"best\":{\"input\":[\"$center\"],\"value\":\"0\"}" out
expect '"stop":"type-minimum"' out
expect '"spans":[null],"at_most":null,"target_met":null' out
report "$tmp/distance" "$distance" '"BigUint"' BigUint "$cost"
expect '"domain":{"kind":"box","max":[null],"min":["0"]}' report
run --item "$distance" --at-most 0 --resume "$tmp/distance"
expect '"evaluations":0' out
expect '"rechecks":1,"stop":"target"' out
printf '[["%s"],["%s"]]\n' "$max" "$overflow" > "$inputs"
run --item "$distance" --inputs "$inputs"
expect '"spans":["1"]' out
expect "\"input\":[\"$overflow\"],\"value\":\"1606938044258990275541621809974241664058739619175361067089937\",\"index\":1" out
run --item cost::loss --probes 32 --at-most "$floor" --save "$tmp/loss"
expect "\"best\":{\"input\":[\"-$center\"],\"value\":\"$floor\"}" out
report "$tmp/loss" cost::loss '"BigInt"' BigInt "$cost"
run --probes 32 --at-most "$floor" --save "$tmp/default"
cmp "$tmp/loss" "$tmp/default"
refuse 1 --item "$distance" --resume "$tmp/loss"

refuse 2 --item cost::calculate
refuse 2 --item "$level" --item "$level"
refuse 2 --bounds '[[-32769,0],[0,0]]' --item "$align"
refuse 2 --item "$align" --bounds '[[0,0],[0,32768]]'
refuse 2 --item "$align" --bounds '[[0,0]]'
refuse 2 --item "$level" --bounds "[[0,\"$overflow\"]]"
refuse 2 --item "$distance" --bounds '[["-1",null]]'
refuse 2 --item "$align" --at-most -2147483649
refuse 2 --at-most 2147483648 --item "$align"
refuse 2 --item "$level" --at-most "$overflow"
refuse 2 --item "$level" --at-most -1
refuse 2 --item "$distance" --at-most -1

# Even rows beyond the first probe must be well-typed and distinct.
for bad in '[[0,0],[0,-32769]]' '[[0,0],[32768,1]]' '[[0,0],[1]]' \
    '[[0,0],[1,true]]' '[[1,2],["+01","002"]]'; do
    printf '%s\n' "$bad" > "$inputs"
    refuse 1 --inputs "$inputs" --probes 1 --item "$align"
done
printf '[[0],["%s"]]\n' "$overflow" > "$inputs"
refuse 1 --probes 1 --item "$level" --inputs "$inputs"
printf '%s\n' '[[0],[-1]]' > "$inputs"
refuse 1 --probes 1 --item "$distance" --inputs "$inputs"
echo 'Typed bounds, exact objectives, candidate rows and saved identities passed.'
