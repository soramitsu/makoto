#!/bin/sh
# Compare the trial records with the results of the Python host. The
# fixtures have three of its programs and the predicted states for them.
# integrated_float_trials.sh supplies the complete trials.
# usage: test.sh [BINARY]
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/trial_traces.XXXXXX")
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$tmp/"
    "${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
    bin=$tmp/target/debug/trial_traces
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P)/$(basename "$1")
fi
fixtures=$here/fixtures
mkdir "$tmp/data"
cd "$tmp/data"

accepted=0
refused=0
expect() {
    want=$1
    shift
    "$bin" "$@" >out
    cmp out "$want" || { echo "Different reply for $*" >&2; exit 1; }
    accepted=$((accepted+1))
}
# refuse REASON ARGUMENT...
refuse() {
    reason=$1
    shift
    if "$bin" "$@" >out 2>err || [ -s out ]; then
        echo "Unexpected acceptance of $*" >&2
        exit 1
    fi
    [ "$(cat err)" = "$reason" ] || { cat err >&2; echo "Expected $reason" >&2; exit 1; }
    refused=$((refused+1))
}
digest() { shasum -a 256 "$1" 2>/dev/null || sha256sum "$1"; }
# flip FILE OFFSET MASK changes one byte in place.
flip() {
    byte=$(od -An -tu1 -j "$2" -N 1 "$1")
    # The format is the octal escape of the changed byte.
    # shellcheck disable=SC2059
    printf "\\$(printf %03o "$((byte^$3))")" | dd of="$1" bs=1 seek="$2" conv=notrunc 2>/dev/null
}

xxd -r -p "$fixtures/programs.hex" >programs
xxd -r -p "$fixtures/expected/commands.hex" >commands
gzip -dc "$fixtures/reply.gz" >reply
gzip -dc "$fixtures/page.gz" >page

# The observer declares what the model declares.
expect "$fixtures/expected/driver.c" driver "$here/plan.json" "$fixtures/model.c" "$fixtures/abi.h" \
    "$here/observer.c.in"
sed 's/uint64_t zR7;/uint32_t zR7;/' "$fixtures/model.c" >model.c
refuse 'conversion observation ABI uint64_t zR7;' driver "$here/plan.json" model.c "$fixtures/abi.h" "$here/observer.c.in"
sed 's/lbits \*data/sbits *data/' "$fixtures/model.c" >model.c
refuse "conversion observation ABI $(jq -r '.layouts[0]' "$here/plan.json")" driver "$here/plan.json" model.c \
    "$fixtures/abi.h" "$here/observer.c.in"
sed 's/op.data\[m\]/op.data[n]/' "$fixtures/model.c" >model.c
refuse 'vector slot order' driver "$here/plan.json" model.c "$fixtures/abi.h" "$here/observer.c.in"

# Programs and the states that the Makoto semantics predicts for them.
echo 0 >first
expect first find programs disabled
expect commands request programs 0 3
{ echo '[0,3]'; xxd -r -p "$fixtures/expected/records.hex"; } >records
expect records scalar programs 0 64 reply
mkdir trials
expect records scalar programs 0 64 reply trials
cat trials/*.in >inputs
for trial in trials/*.want; do digest "$trial" | cut -c1-64; done >digests
cmp digests "$fixtures/expected/digests" || { echo 'Different states' >&2; exit 1; }
# Each request is the program after a word that names its table.
n=1
jq -r '.[3][]|"\(.[1]) \(.[2])"' "$fixtures/expected/receipt.json" |
    while read -r start length; do
        tail -c "+$((start+4*n+1))" commands | head -c "$length"
        n=$((n+1))
    done >again
cmp inputs again || { echo 'Different inputs' >&2; exit 1; }
head -c 5000 reply >short
refuse 'bad conversion observations' scalar programs 0 64 short
{ cat reply; printf x; } >long
refuse 'extra conversion observations' scalar programs 0 64 long
cp reply changed
flip changed 8 1
refuse 'bad conversion observations' scalar programs 0 64 changed
head -c 30 programs >short
refuse 'bad conversion program' request short 0 3

# Each changed state names the first step and at most four slots.
total=$(jq length "$fixtures/differences.json")
n=0
while [ "$n" -lt "$total" ]; do
    cp trials/000001.want got
    jq -r --argjson n "$n" '.[$n][0][]|"\(.[0]) \(.[1])"' "$fixtures/differences.json" >edits
    while read -r at mask; do flip got "$at" "$mask"; done <edits
    jq -r --argjson n "$n" '.[$n][1]' "$fixtures/differences.json" >want
    expect want difference trials/000001.in trials/000001.want got
    n=$((n+1))
done
[ "$n" = 6 ]
head -c 888 trials/000001.want >got
echo 'different state trace length' >want
expect want difference trials/000001.in trials/000001.want got
expect "$fixtures/expected/controls" controls "$here/plan.json" trials/000001.in trials/000001.want

# The end of a process, with its messages as Python shows bytes.
jq -r '.[]|"\(.[1]) \(.[2]) \(.[0])"' "$fixtures/failures.json" >failures
n=0
while read -r status limit hex; do
    printf '%s' "$hex" | xxd -r -p >errors
    jq -r --argjson n "$n" '.[$n][3]' "$fixtures/failures.json" >want
    expect want failure 'conversion trial exit' "$status" "$limit" errors
    n=$((n+1))
done <failures
[ "$n" = 4 ]

# Pages of vector trials, with and without the lane of each program.
profile=$here/../vector_replay/profile.json
for form in plain lanes; do
    { echo '[7,2]'; xxd -r -p "$fixtures/expected/$form.hex"; } >want
    expect want vector "$profile" page "$form"
done
head -c 3000 page >short
refuse 'malformed vector trial' vector "$profile" short plain

# Totals. The fixture plan has the counts of these three programs.
tail -c +7 records >rows
"$bin" receipt "$fixtures/plan.json" "$fixtures/forms.json" rows >out
[ "$(sed -n 1p out | jq -cS .)" = "$(jq -cS . "$fixtures/expected/receipt.json")" ] || { echo 'Different totals' >&2; exit 1; }
tail -n +2 out >body
size=$(jq '.[0]' "$fixtures/expected/receipt.json")
head -c "$size" body | cmp - inputs || { echo 'Different programs' >&2; exit 1; }
accepted=$((accepted+1))
receipt() {
    jq -c "$2" "$fixtures/$3.json" >"$3.json"
    if [ "$3" = plan ]; then set -- "$1" plan.json "$fixtures/forms.json"; else set -- "$1" "$fixtures/plan.json" forms.json; fi
    refuse "$1" receipt "$2" "$3" rows
}
receipt 'wrong binary16 sweep' '.sweep=3' plan
receipt 'legal forms' '.legal.js=2' plan
receipt 'trap count' '.traps["bad encoding"]=1' plan
receipt 'legal forms' 'map(select(.op!="js"))' forms

finished=yes
echo "Matched $accepted replies and refused $refused changed inputs."
