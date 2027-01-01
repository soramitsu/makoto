#!/bin/sh
# usage: test.sh [GROUPED_STEPS [UNICORN-SDK]]
# Compare the verdicts on recorded Unicorn steps of four words with those
# of the Python program. With the SDK the steps are also taken again.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
dir=$(mktemp -d)
finished=
trap 'status=$?; rm -rf "$dir"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    bin=$dir/grouped_steps
    sh "$here/../../toolchain.sh" --ordinary "${MAKOTO_DRIVER:?set MAKOTO_DRIVER to the self-hosted package driver}" "$here" "$bin" >&2
else
    bin=$(CDPATH='' cd -- "$(dirname "$1")" && pwd)/$(basename "$1")
fi
sdk=${2:-}
case $sdk in ''|/*) ;; *) sdk=$PWD/$sdk ;; esac
digest() {
    if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -c1-64
    else shasum -a 256 "$1" | cut -c1-64
    fi
}
cd "$dir"
xxd -r -p "$here/fixtures/program" >program
for name in states effects replies; do gzip -dc "$here/fixtures/$name.gz" >"$name"; done

"$bin" requests program states >requests
test "$(digest requests)" = e5e96c685ebeedb21de9fac1b274a733c4c0a52dd2fd7db508a57065b041d555
if [ -n "$sdk" ]; then
    "${CC:-cc}" -std=c11 -D_POSIX_C_SOURCE=200809L -Wall -Wextra -Werror -O2 -I "$sdk/include" \
        "$here/step.c" "$sdk/lib/libunicorn.a" -lm -lpthread -o step
    ./step <requests >found
    cmp replies found
fi
"$bin" verdict program states effects replies >found
echo '{"batch":{"words":2,"steps":32,"conditional_branches":1,"memory_instructions":0},"scalar":{"words":2,"steps":32,"conditional_branches":0,"memory_instructions":2}}' >expected
cmp expected found

# patch FILE ; read lines of an offset and bytes in hexadecimal.
patch() {
    while read -r at bytes; do
        printf '%s' "$bytes" | xxd -r -p | dd of="$1" bs=1 seek="$at" conv=notrunc 2>/dev/null
    done
}
# rejected REASON STATES EFFECTS REPLIES
rejected() {
    code=0
    "$bin" verdict program "$2" "$3" "$4" >found 2>errors || code=$?
    test "$code" = 1
    test ! -s found
    test "$(cat errors)" = "$1"
}
# Each edit holds bytes that Unicorn left after a changed word.
count=$(jq length "$here/fixtures/edits.json")
i=0
while [ "$i" -lt "$count" ]; do
    jq -c ".[$i]" "$here/fixtures/edits.json" >edit
    cp replies changed
    jq -r '.[0][] | "\(.[0]) \(.[1])"' edit >bytes
    patch changed <bytes
    rejected "$(jq -r '.[1]' edit)" states effects changed
    i=$((i+1))
done
# With the same input in all trials one edge of the branch stays open.
for name in states effects replies; do
    cp "$name" "$name.edge"
    jq -r --arg name "$name" '.[$name][] | "\(.[0]) \(.[1])"' "$here/fixtures/edge.json" >bytes
    patch "$name.edge" <bytes
done
rejected "$(jq -r .text "$here/fixtures/edge.json")" states.edge effects.edge replies.edge
{ cat replies; printf x; } >long
rejected 'trailing step data' states effects long
echo "Matched one report and $((count+2)) refusals of single steps."
finished=yes
