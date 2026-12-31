#!/bin/sh
# Check the fixed-width proposal order and which searches need exact replay.
set -eu
if [ "$#" -ne 2 ] || [ ! -x "$1" ] || [ ! -x "$2" ]; then
    echo "usage: $0 SEARCH_EXECUTABLE INSPECT_EXECUTABLE" >&2
    exit 2
fi
search=$1 inspect=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-machine.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM

expect() {
    if ! grep -Fq "$1" "$tmp/$2"; then
        echo "Missing $1 in $2" >&2
        cat "$tmp/$2" >&2
        exit 1
    fi
}
run() {
    code=$1
    shift
    status=0
    "$search" "$@" </dev/null > "$tmp/out" 2> "$tmp/error" || status=$?
    if [ "$status" -ne "$code" ] || [ -s "$tmp/error" ] || [ ! -s "$tmp/out" ]; then
        echo "Expected result $code for $*, got $status" >&2
        cat "$tmp/error" "$tmp/out" >&2
        exit 1
    fi
    if [ "$code" -eq 1 ]; then expect '"target_met":false' out; fi
}

# The full-width command contract measures the upper midpoint, both
# endpoints, then the setpoint. The midpoint wins the three-call prefix.
level=calibration::level
align=calibration::alignment
mid=170141183460469231731687303715884105728
gap=74862120722606461961942413634989006520
setpoint=245003304183075693693629717350873112248
run 1 --item "$level" --at-most 0 --probes 3
expect "\"best\":{\"input\":[\"$mid\"],\"value\":\"$gap\"},\"evaluations\":3," out
expect '"stop":"budget","spans":["340282366920938463463374607431768211455"]' out
run 0 --item "$level" --at-most 0 --probes 4
expect "\"best\":{\"input\":[\"$setpoint\"],\"value\":\"0\"},\"evaluations\":4," out
expect '"stop":"target"' out
run 0 --item "$level" --probes 4
expect '"evaluations":4,"reused":0,"outside_domain":0,"rechecks":0,"stop":"type-minimum"' out

# A one-unit interval at the upper limit must keep its full offset.
# The same adjacent settings are distinct in a pool spanning all u128.
max=340282366920938463463374607431768211455
prior=340282366920938463463374607431768211454
high=95279062737862769769744890080895099206
run 0 --item "$level" --bounds "[[\"$prior\",null]]" --probes 3
expect "\"best\":{\"input\":[\"$prior\"],\"value\":\"$high\"},\"evaluations\":2," out
expect '"stop":"exhausted","spans":["1"]' out
printf '[["%s"],[0],["%s"]]\n' "$max" "$prior" > "$tmp/high"
run 0 --item "$level" --inputs "$tmp/high" --probes 4
expect "\"best\":{\"input\":[\"$prior\"],\"value\":\"$high\",\"index\":2},\"evaluations\":3," out
expect "\"stop\":\"exhausted\",\"spans\":[\"$max\"]" out
run 0 --item "$level" --bounds '[[0,0]]' --probes 2
expect "\"best\":{\"input\":[\"0\"],\"value\":\"$setpoint\"},\"evaluations\":1," out
expect '"stop":"exhausted","spans":["0"]' out

# Exact search steps down by one from the midpoint, then extrapolates
# directly to the setpoint. Saving or resuming alone selects this order.
run 0 --item "$level" --at-most 0 --probes 3 --save "$tmp/whole"
expect "\"best\":{\"input\":[\"$setpoint\"],\"value\":\"0\"},\"evaluations\":3," out
run 1 --item "$level" --at-most 0 --probes 2 --save "$tmp/part"
"$inspect" learn --inspect "$tmp/part" --json > "$tmp/report"
expect "\"observations\":[{\"input\":[\"$mid\"],\"value\":\"$gap\"},{\"input\":[\"170141183460469231731687303715884105727\"],\"value\":\"74862120722606461961942413634989006521\"}]" report
run 0 --item "$level" --at-most 0 --probes 1 --resume "$tmp/part"
expect '"evaluations":1,"reused":2,"outside_domain":0,"rechecks":1,"stop":"target"' out

# A pinned negative x and a three-point y interval have midpoint cost
# zero. The i32 objective's type minimum is still -2147483648.
run 1 --item "$align" --bounds '[[-7301,-7301],[12802,12804]]' --at-most -1 --probes 4
expect '"best":{"input":["-7301","12803"],"value":"0"},"evaluations":3,' out
expect '"stop":"exhausted","spans":["0","2"],"at_most":"-1"' out

# Relative to row 0 the displacements have magnitudes (10,0) and
# (8,8). Machine squared distances sum to 1 and 1.64 after scaling by
# spans. Exact search uses the largest scaled axis, 10/16 versus 8/16.
printf '%s\n' '[[0,0],[-10,0],[-8,8]]' > "$tmp/points"
run 0 --item "$align" --inputs "$tmp/points" --probes 2
expect '"best":{"input":["-8","8"],"value":"20088","index":2},"evaluations":2,' out
expect '"stop":"budget","spans":["10","8"]' out
run 0 --item "$align" --inputs "$tmp/points" --probes 2 --save "$tmp/numeric"
expect '"best":{"input":["-10","0"],"value":"20094","index":1},"evaluations":2,' out
run 0 --item "$align" --inputs "$tmp/points" --probes 1 --guide estimate::alignment
expect '"best":{"input":["-8","8"],"value":"20088","index":2},"evaluations":1,' out
expect '"guide":{"item":"estimate::alignment","evaluations":3,"minimizer":["-8","8"],"proposals":1,' out

# The same displacements with a constant presence bit. The original
# histories score 28, 8 and 4, and only the winning index is reported.
cat > "$tmp/rows" <<'EOF'
[{"value":10,"tail":{"value":8,"tail":null}},
 {"value":0,"tail":{"value":8,"tail":null}},
 {"value":2,"tail":{"value":0,"tail":null}}]
EOF
run 0 --item history::score --inputs "$tmp/rows" --probes 2
expect '"best":{"input":null,"value":"4","index":2},"evaluations":2,' out
expect '"stop":"budget","spans":["10","0","8"]' out
run 0 --item history::score --inputs "$tmp/rows" --probes 2 --save "$tmp/encoded"
expect '"best":{"input":null,"value":"8","index":1},"evaluations":2,' out

# Even a tiny closed interval on a BigUint axis requires exact costs.
run 0 --item cost::distance --bounds '[[0,1]]' --probes 3
expect '"best":{"input":["1"],"value":"1606938044258990275541962092341162602522202993782792835301392"}' out
expect '"stop":"exhausted","spans":["1"]' out
echo 'Fixed-width boxes, numeric and encoded pool order, and exact dispatch passed.'
