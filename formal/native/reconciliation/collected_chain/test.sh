#!/bin/sh
# usage: test.sh [PROGRAM]
# Compare the joins with answers of the original Python functions. The
# clocks and reports are synthetic, so nothing here describes the measured
# links. MAKOTO_DRIVER builds the program if none is given. Needs jq.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/collected-chain.XXXXXXXX")
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    sh "$here/../../selfhost.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" \
        "$here" "$work/program" >&2
    program=$work/program
else
    program=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
data=$here/fixtures
cd "$work"
fail() { echo "collected_chain: $1" >&2; exit 1; }
# denied REASON ARGS... ; the program must refuse with exactly this text.
denied() {
    reason=$1
    shift
    code=0
    "$program" "$@" >denied.out 2>denied.reason || code=$?
    if [ "$code" != 1 ] || [ -s denied.out ]; then fail "accepted: $reason"; fi
    [ "$(cat denied.reason)" = "$reason" ] || fail "wrong reason: $reason"
}

# Numbers print as in Python, also from their exact decimal expansion.
"$program" shown "$data/numbers.json" >numbers
cmp numbers "$data/numbers.expected"
"$program" item "$data/numbers.json" '["text",0]' >text
[ "$(cat text)" = '"1.50"' ] || fail 'different item'

# The first run of one study. The report and the digests of its windows
# come from the benchmark reader.
gzip -dc "$data/study.json.gz" >study
gzip -dc "$data/clocks.gz" >all
awk -v n=1 '/^$/ { n++; next } { print >("csv" n) }' all
: >lines
i=1
for key in 1/first 1/first/chain_first 1/first/chain_repeat; do
    "$program" windows study "$key" "csv$i" >>lines
    i=$((i+1))
done
sort lines >found
sort "$data/windows" >expected
cmp found expected
"$program" unique lines >count
[ "$(cat count)" = 9 ] || fail 'different number of windows'
sed -n 4p lines >>lines
denied 'reused 120-pair window' unique lines
denied 'unbound order diagnostic' windows study 1/first/chain_first csv3
denied 'incomplete workload list' windows study 3/first csv1
sed '2s/,1000000,/,1000000,1/' csv2 >edited
denied 'unbound order diagnostic' windows study 1/first/chain_first edited
sed '$d' csv2 >edited
denied '' windows study 1/first/chain_first edited

# The gate of a grouped study, with the answers of blocked.consistent.
count=$(jq length "$data/gate.json")
[ "$count" = 11 ] || fail 'incomplete gate cases'
i=0
while [ "$i" -lt "$count" ]; do
    jq -c --argjson i "$i" --slurpfile c "$data/gate.json" \
        'if $c[0][$i][0] == [] then . else setpath($c[0][$i][0]; $c[0][$i][1]) end' study >case
    "$program" consistent case >answer
    [ "$(cat answer)" = "$(jq ".[$i][2]" "$data/gate.json")" ] || fail "different gate $i"
    i=$((i+1))
done
for value in nan inf; do
    jq -c --arg v "$value" '.blocks."1/first/carry".diagnostic.wall.rust_first = $v' study >case
    "$program" consistent case >answer
    [ "$(cat answer)" = false ] || fail "accepted a speedup of $value"
done

# The joins of all reports.
gzip -dc "$data/reports.json.gz" >reports
jq -c --slurpfile clocks "$data/clocks.json" '.standard_clocks = $clocks[0]' "$here/../study_reports/plan.json" >plan
part() { "$program" item reports "[\"$1\"]" >"$1"; }
for name in integrity slices trials links production steps paths safety controls arch layout; do part "$name"; done
row() {
    sep='['
    for one; do printf '%s' "$sep"; cat "$one"; sep=,; done
    printf ']'
}
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
row integrity slices trials links >measurements.parts
"$program" measurements measurements.parts plan >measured
"$program" shown measured >text
[ "$(digest text)" = "$(cat "$data/measurements.sha256")" ] || fail 'different measurements'
row production measured steps paths safety controls >summary.parts
"$program" summary summary.parts plan >joined
printf '{}' >rejected
k=0
while [ "$k" -lt 10 ]; do
    "$program" control "$k" >control
    "$program" edited summary.parts "$k" >edited
    denied "$(jq -r '.[]' control)" summary edited plan
    jq -c --slurpfile more control '. + $more[0]' rejected >next
    mv next rejected
    k=$((k+1))
done
{ sed 's/}$//' joined; printf ',"rejected_bindings":'; cat rejected; printf '}'; } >full
"$program" shown full >text
gzip -dc "$data/summary.expected.gz" >expected
cmp text expected
row full measured safety arch >regions.parts
decoder=$(jq -r .sail.sha256 arch)
"$program" regions regions.parts "$decoder" >answer
"$program" architecture regions.parts "$decoder" layout >attached
"$program" shown attached >text
gzip -dc "$data/architecture.expected.gz" >expected
cmp text expected

# Edited reports, with the reasons of the Python functions.
count=$(jq length "$data/refusals.json")
[ "$count" = 75 ] || fail 'incomplete refusals'
i=0
while [ "$i" -lt "$count" ]; do
    jq -c ".[$i]" "$data/refusals.json" >case
    mode=$(jq -r '.[0]' case)
    jq -c --slurpfile c case 'setpath($c[0][1]; $c[0][2])' "$mode.parts" >edited
    if [ "$mode" = regions ]; then
        denied "$(jq -r '.[3]' case)" regions edited "$decoder"
        denied "$(jq -r '.[3]' case)" architecture edited "$decoder" layout
    else denied "$(jq -r '.[3]' case)" "$mode" edited plan; fi
    i=$((i+1))
done

# A rebuilt link. The pins are those of the measured links, so this small
# image has to be refused. relink_test.sh accepts one with other pins.
"$program" inputs chain >inputs
jq -e '.kind=="chain" and (.inputs|keys)==["kernel.c","kernel.o","main.rs","oracles.rs","selfcheck.rs","timing.rs"]
    and ([.inputs[]|test("^[0-9a-f]{64}$")]|all)' inputs >/dev/null || fail 'different inputs'
"$program" inputs slices >other
[ "$(jq -c --slurpfile a inputs '[.inputs|to_entries[]|select(.value!=$a[0].inputs[.key]).key]' other)" = '["main.rs"]' ] ||
    fail 'different inputs of the slices'
denied 'unknown link' inputs edge
printf '%s' '{"sections":[["__TEXT","__text",4096,8,2]],"text":0}' >index
printf 'xx01234567' >image
printf '%s' '[[4096,"3031"],[4098,"3233"]]' >code
: >timed
"$program" body code 1 >body
[ "$(cat body)" = 23 ] || fail 'different body'
denied '' body code 2
denied 'different linked instructions' linked chain image index code timed
denied 'different linked instructions' linked slices image index code timed
denied 'unknown link' linked edge image index code timed
printf 'xx0123456' >short
denied '' linked slices short index code timed
printf '%s' '{"start":"0x1000","expression":"x"}' >adapter
jq -nc '{report:{wrapper:"0x1000",calls:[range(16)|[.,0,1]]},source:"y"}' >lifted
"$program" harness adapter lifted >digest
{ printf '["x", "y", ['; i=0; while [ "$i" -lt 16 ]; do
    [ "$i" = 0 ] || printf ', '
    printf '[%s, 0, 1]' "$i"; i=$((i+1)); done; printf ']]'; } >text
[ "$(cat digest)" = "$(digest text)" ] || fail 'different digest of the timed call'
jq -c '.report.wrapper="0x1004"' lifted >edited
denied 'timing closure calls a different adapter' harness adapter edited
jq -c '.report.calls|=.[1:]' lifted >edited
denied 'expected sixteen calls' harness adapter edited

# The driver refuses incomplete arguments before it builds anything.
usage() {
    code=0
    "${BASH:-sh}" "$here/../qualify_collected.sh" "$@" >denied.out 2>denied.reason || code=$?
    if [ "$code" != 2 ] || [ -s denied.out ]; then fail "accepted arguments: $*"; fi
}
usage
usage --consistency
usage --consistency --grouped --evidence .
usage --grouped --evidence . --tools .
usage --replicas --evidence .
usage --grouped --evidence . --output new --study .
usage --evidence . --tools . --lean-bin .
usage --relink
usage --relink --consistency --evidence .
usage --relink --evidence . --output new
usage --relink --evidence . --tools .
usage --relink --evidence . --study .
finished=yes
echo 'collected chain tests passed'
