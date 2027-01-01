#!/bin/sh
# The guide ranks proposals. Only observed costs can settle a target,
# enter a checkpoint or pass the best-row recheck.
set -eu
if [ "$#" -ne 2 ] || [ ! -x "$1" ] || [ ! -x "$2" ]; then
    echo "usage: $0 SEARCH_EXECUTABLE INSPECT_EXECUTABLE" >&2
    exit 2
fi
search=$1 inspect=$2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-guide.XXXXXXXX")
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
report() {
    "$inspect" learn --inspect "$1" --json > "$tmp/report"
    expect "\"item\":\"$2\"" report
    expect "\"guide\":$3" report
    expect "\"evaluations\":$4," report
}
refuse() {
    code=$1
    shift
    status=0
    "$search" --save "$tmp/rejected" "$@" </dev/null > "$tmp/out" 2> "$tmp/error" || status=$?
    if [ "$status" -ne "$code" ] || [ ! -s "$tmp/error" ] || [ -s "$tmp/out" ] || [ -e "$tmp/rejected" ]; then
        echo "Expected refusal $code without output for $*, got $status" >&2
        cat "$tmp/error" "$tmp/out" >&2
        exit 1
    fi
}

# Start at the midpoint and allow one more call. The guide's minimum
# scores zero but costs four. A resumed search can find the real zero.
box=calibration::alignment
run 1 --item "$box" --guide estimate::alignment --bounds '[[-7302,-7294],[12795,12803]]' \
    --probes 2 --at-most 0 --save "$tmp/box"
expect '"best":{"input":["-7300","12800"],"value":"4"}' out
expect '"evaluations":2,"reused":0,"outside_domain":0,"rechecks":0,"stop":"budget"' out
expect '"guide":{"item":"estimate::alignment","evaluations":' out
expect '"minimizer":["-7300","12800"],"proposals":1,"improvements":1}' out
if grep -Fq '"guide":{"item":"estimate::alignment","evaluations":0,' "$tmp/out"; then exit 1; fi
report "$tmp/box" "$box" '"estimate::alignment"' 2
expect '"observations":[{"input":["-7298","12799"],"value":"7"},{"input":["-7300","12800"],"value":"4"}]' report
run 0 --item "$box" --guide estimate::alignment --resume "$tmp/box" --save "$tmp/box" --probes 81 --at-most 0
expect '"best":{"input":["-7301","12803"],"value":"0"}' out
expect '"reused":2,"outside_domain":0,"rechecks":1,"stop":"target"' out
expect '"target_met":true' out

# The high byte ties at indices 1 and 2. The earlier index is the first
# proposal, but a complete search finds the cheaper low byte at index 2.
word=codec::decode
printf '%s\n' '[[52,18],[255,2],[1,2],[0,3]]' > "$tmp/words"
run 1 --item "$word" --guide estimate::high --inputs "$tmp/words" --probes 1 --at-most 513 --save "$tmp/part"
expect '"best":{"input":["255","2"],"value":"767","index":1}' out
expect '"guide":{"item":"estimate::high","evaluations":4,"minimizer":["255","2"],"proposals":1,"improvements":0}' out
report "$tmp/part" "$word" '"estimate::high"' 1
expect '"observations":[{"index":1,"input":["255","2"],"value":"767"}]' report
run 0 --item "$word" --guide estimate::high --inputs "$tmp/words" --resume "$tmp/part" --save "$tmp/part" --probes 3
expect '"evaluations":3,"reused":1,"outside_domain":0,"rechecks":1,"stop":"exhausted"' out
expect '"best":{"input":["1","2"],"value":"513","index":2}' out
run 0 --item "$word" --guide estimate::high --inputs "$tmp/words" --save "$tmp/whole"
cmp "$tmp/part" "$tmp/whole"

# The first two rows reduce to the same features. Only the original
# second byte can rank index 1 first. The third row has lower energy.
energy=samples::energy
printf '%s\n' '[[8,2,1,7],[8,1,2,7],[1,3]]' > "$tmp/rows"
run 1 --item "$energy" --inputs "$tmp/rows" --guide estimate::second --probes 1 --at-most 16 --save "$tmp/slice"
expect '"best":{"input":null,"value":"62","index":1}' out
expect '"guide":{"item":"estimate::second","evaluations":3,"minimizer":["4","8","7","1","8","4","18"],"proposals":1,"improvements":0}' out
report "$tmp/slice" "$energy" '"estimate::second"' 1
expect '"observations":[{"index":1,"value":"62"}]' report
sed 's/"value":"62"/"value":"1"/' "$tmp/slice" > "$tmp/prediction"
if cmp -s "$tmp/slice" "$tmp/prediction"; then exit 1; fi
refuse 1 --item "$energy" --inputs "$tmp/rows" --guide estimate::second --resume "$tmp/prediction" --at-most 16

# Omit the guide on resume and then reattach it to an already met target.
run 0 --item "$energy" --inputs "$tmp/rows" --resume "$tmp/slice" --save "$tmp/slice" --probes 2
expect '"evaluations":2,"reused":1,"outside_domain":0,"rechecks":1,"stop":"exhausted"' out
expect '"best":{"input":null,"value":"16","index":2}' out
report "$tmp/slice" "$energy" null 3
expect '{"index":2,"value":"16"}' report
run 0 --item "$energy" --inputs "$tmp/rows" --guide estimate::second --resume "$tmp/slice" --save "$tmp/slice" --at-most 16
expect '"evaluations":0,"reused":3,"outside_domain":0,"rechecks":1,"stop":"target"' out
report "$tmp/slice" "$energy" '"estimate::second"' 3

refuse 2 --item "$box" --guide
refuse 2 --item "$box" --guide estimate::absent
refuse 2 --item "$box" --guide "$box"
refuse 2 --item "$box" --guide estimate::high
refuse 2 --item "$box" --guide estimate::alignment --guide estimate::alignment
refuse 2 --item estimate::alignment
refuse 2 --item "$energy" --inputs "$tmp/rows" --guide samples::preview
refuse 2 --item "$energy" --guide estimate::second
echo 'Guided box, numeric and sequence search, measured checkpoints and refusals passed.'
