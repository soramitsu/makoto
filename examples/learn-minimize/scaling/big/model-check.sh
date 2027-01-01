#!/bin/sh
# Compare the complete ordered observations with the objective formulas.
set -eu
if [ "$#" -ne 1 ] || [ ! -x "$1" ]; then
    echo "usage: $0 SEARCH_EXECUTABLE" >&2
    exit 2
fi
search=$1
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-model.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

fail() {
    echo "$*" >&2
    cat "$tmp/error" "$tmp/out" >&2
    exit 1
}
expect() {
    grep -Fq "$1" "$tmp/out" || fail "Missing $1"
}
run() {
    code=$1
    shift
    status=0
    "$search" "$@" </dev/null > "$tmp/out" 2> "$tmp/error" || status=$?
    [ "$status" -eq "$code" ] && [ ! -s "$tmp/error" ] || fail "Expected status $code for $*"
    [ "$(wc -l < "$tmp/out")" -eq 1 ] && grep -Eq '^[{]"kind":"learn","report":[{].*[}][}]$' "$tmp/out" ||
        fail "Expected one learn report for $*"
    expect '"schema":"makoto.learn.linked-minimize.v1"'
    grep -Eq '"teacher_model":"selfhost-source-sha256:[0-9a-f]{64}"' "$tmp/out" ||
        fail "Missing linked source identity"
    if [ "$code" -eq 1 ]; then expect '"target_met":false'; fi
}
model() {
    expect "\"model\":{\"family\":\"$1\",\"spans\":[$2],\"observations\":[$3]}"
}
refuse() {
    status=0
    "$search" "$@" </dev/null > "$tmp/out" 2> "$tmp/error" || status=$?
    [ "$status" -eq 2 ] && [ -s "$tmp/error" ] && [ ! -s "$tmp/out" ] && [ ! -e "$tmp/rejected" ] ||
        fail "Expected usage error without a report or checkpoint for $*"
}

# Requesting a report alone must preserve the four fixed-width calls.
# A missed ceiling still returns the measured prefix.
level=calibration::level
max=340282366920938463463374607431768211455
mid=170141183460469231731687303715884105728
setpoint=245003304183075693693629717350873112248
first='{"index":null,"input":["'"$mid"'"],"value":"74862120722606461961942413634989006520"}'
low='{"index":null,"input":["0"],"value":"'"$setpoint"'"}'
high='{"index":null,"input":["'"$max"'"],"value":"95279062737862769769744890080895099207"}'
hit='{"index":null,"input":["'"$setpoint"'"],"value":"0"}'
run 1 --json --item "$level" --at-most 0 --probes 3
model nearest-lines-v1 "\"$max\"" "$first,$low,$high"
run 0 --item "$level" --probes 4 --at-most 0 --json
model nearest-lines-v1 "\"$max\"" "$first,$low,$high,$hit"

# Saving selects exact proposals. Replay retains the measured prefix
# once, even when the best input has to be rechecked before continuing.
second='{"index":null,"input":["170141183460469231731687303715884105727"],"value":"74862120722606461961942413634989006521"}'
run 0 --item "$level" --json --save "$tmp/box" --probes 2
model big-models-v2 "\"$max\"" "$first,$second"
"$search" --item "$level" --save "$tmp/plain" --probes 2 > "$tmp/summary"
cmp "$tmp/plain" "$tmp/box"
if grep -Fq '"model":' "$tmp/summary"; then fail 'Unexpected model in compact summary'; fi
run 0 --json --item "$level" --resume "$tmp/box" --probes 1 --at-most 0
model big-models-v2 "\"$max\"" "$first,$second,$hit"
expect '"rechecks":1'
run 0 --item "$level" --resume "$tmp/box" --bounds "[[\"$mid\",\"$mid\"]]" --json
model big-models-v2 '"0"' "$first"
expect '"outside_domain":1'
expect '"rechecks":1'
expect '"evaluations":0'
run 0 --item "$level" --resume "$tmp/box" --bounds '[[0,0]]' --json
model big-models-v2 '"0"' "$low"
expect '"domain":{"kind":"box","max":["0"],"min":["0"]}'
expect '"resumed":{"observations":0,"outside_domain":2,"rechecks":0}'
expect '"evaluations":1'

# The open BigUint axis has null span and a cost exceeding 2^200.
run 0 --item cost::distance --json --probes 1
model big-models-v2 null '{"index":null,"input":["0"],"value":"1606938044258990275541962092341162602522202993782792835301393"}'

# Unshift the signed type and box offsets for every row. These three
# settings give costs 0, 1 and 1 in midpoint, lower, upper order.
align=calibration::alignment
run 0 --json --item "$align" --bounds '[[-7301,-7301],[12802,12804]]' --probes 4
model nearest-lines-v1 '"0","2"' '{"index":null,"input":["-7301","12803"],"value":"0"},{"index":null,"input":["-7301","12802"],"value":"1"},{"index":null,"input":["-7301","12804"],"value":"1"}'

# Two probes give different original indices under the two distance
# rules. A guided pool evaluates all predictions but measures just one.
printf '%s\n' '[[0,0],[-10,0],[-8,8]]' > "$tmp/points"
a='{"index":0,"input":["0","0"],"value":"20104"}'
b='{"index":1,"input":["-10","0"],"value":"20094"}'
c='{"index":2,"input":["-8","8"],"value":"20088"}'
run 0 --item "$align" --inputs "$tmp/points" --json --probes 2
model nearest-pool-v1 '"10","8"' "$a,$c"
run 0 --item "$align" --inputs "$tmp/points" --probes 2 --save "$tmp/numeric" --json
model big-pool-v2 '"10","8"' "$a,$b"
run 0 --item "$align" --inputs "$tmp/points" --guide estimate::alignment --probes 1 --json
model big-pool-v2 '"10","8"' "$c"
expect '"evaluations":3'

# Signed sequence features are offsets from their declared minima. The
# measured difference itself stays signed. Replaying the saved first row
# must reconstruct its features as well as those of the new measurement.
printf '%s\n' '[[127,-128],[-128,127]]' > "$tmp/windows"
down='{"index":0,"features":["2","255","0","0","255","2","524287"],"value":"-255"}'
up='{"index":1,"features":["2","0","255","0","255","2","524287"],"value":"255"}'
spans='"0","255","255","0","0","0","0"'
run 0 --json --item window::drift --inputs "$tmp/windows" --probes 2
model nearest-pool-v1 "$spans" "$down,$up"
run 0 --item window::drift --inputs "$tmp/windows" --probes 1 --save "$tmp/signed" --json
model big-pool-v2 "$spans" "$down"
run 0 --item window::drift --inputs "$tmp/windows" --resume "$tmp/signed" --probes 1 --json
model big-pool-v2 "$spans" "$down,$up"

# Put the flag after all seven pairs. The guide's prediction of 1
# cannot replace the cost of 62 or add a second observation on recheck.
printf '%s\n' '[[8,2,1,7],[8,1,2,7],[1,3]]' > "$tmp/seq"
run 0 --json --item samples::energy --guide estimate::second --inputs "$tmp/seq" --probes 1 --save "$tmp/part"
run 0 --item samples::energy --guide estimate::second --inputs "$tmp/seq" --probes 1 \
    --resume "$tmp/part" --save "$tmp/new" --at-most 62 --json
model big-pool-v2 '"2","7","4","0","5","2","14"' '{"index":1,"features":["4","8","7","1","8","4","18"],"value":"62"}'
expect '"rechecks":1'

# A changed prior winner cannot supply a report, even if its edited cost
# already meets the target. The original input and checkpoint stay intact.
sed 's/"value":"62"/"value":"61"/' "$tmp/part" > "$tmp/changed"
if cmp -s "$tmp/part" "$tmp/changed"; then fail 'Missing checkpoint mutation'; fi
status=0
"$search" --json --item samples::energy --inputs "$tmp/seq" --resume "$tmp/changed" \
    --at-most 61 --save "$tmp/rejected" > "$tmp/out" 2> "$tmp/error" || status=$?
[ "$status" -eq 1 ] && [ -s "$tmp/error" ] && [ ! -s "$tmp/out" ] && [ ! -e "$tmp/rejected" ] ||
    fail 'Published a report or checkpoint on a failed recheck'

refuse --json --item "$level" --save "$tmp/rejected" --json
refuse --json true
refuse --probes --json
refuse --json --item "$level" --unsupported
echo 'Fixed-width and exact models, signed features, guide exclusions and replay passed.'
