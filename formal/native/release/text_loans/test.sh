#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/text_loans
else
    bin=$1
fi
project() {
    "$bin" "$1" "$here/control.lean.inc" "$here/validator.lean.inc" \
        "$here/write.lean.inc" "$here/memory.lean.inc"
}
reject() {
    jq "$1" "$here/fixture.json" > "$temp/change"
    if project "$temp/change" > "$temp/rejected" 2> "$temp/log" || test -s "$temp/rejected"; then
        echo "Unexpected result for $1" >&2
        exit 1
    fi
    grep -qx 'invalid Text fixture observations' "$temp/log"
}

project "$here/fixture.json" > "$temp/candidate"
test "$(shasum -a 256 < "$temp/candidate" | cut -d ' ' -f 1)" = \
    6ab43c787ccf8d478e4bd2030c9068b129932cf5f76ab7c24256a7d77f2f5f07
head -1 "$temp/candidate" | jq -e '
    (.sites | length) == 5 and (.memory_sites[0].bytes == 65535) and
    (.sites[2].compact_write_fits == false) and .sites[3].compact_write_fits and
    (.sites[4].unsigned_length_and_room == [[5,4],[750,3]])' >/dev/null
reject '.sites[2].layout = 0'
reject '.sites[3].start = 5'
reject '.text[1] += 1'
reject '.text[2] += 4'
reject '.short[2][173] = null'
reject 'del(.short[2][180])'
reject '.sites[4].guard_pc += 4'
reject '.sites[0].octets = [195]'
reject '.sites[2].compact_write_fits = true'
echo 'Text fixture loans, short-buffer comparisons and nine controls passed'

if [ "${TEXT_LOANS_CHECK_LEAN:-0}" = 1 ]; then
    tail -n +2 "$temp/candidate" > "$temp/TextFixtureDomains.lean"
    jq '.sites[0].returns = false' "$here/fixture.json" > "$temp/change"
    project "$temp/change" > "$temp/changed"
    tail -n +2 "$temp/changed" > "$temp/Changed.lean"
    cd "$here/../../../lean"
    export LEAN_PATH="$temp"
    mkdir "$temp/Makoto"
    cp Makoto/NativeLoops.lean Makoto/Utf8.lean "$temp/Makoto/"
    cp "$here/../../Flow.lean" "$here/../../TextCopy.lean" "$here/../../TextObject.lean" "$temp/"
    for name in Makoto/NativeLoops Makoto/Utf8 Flow TextCopy TextObject TextFixtureDomains; do
        lean -j1 -DwarningAsError=true -R "$temp" -o "$temp/$name.olean" "$temp/$name.lean"
        leanchecker "$(printf '%s' "$name" | tr '/' '.')"
    done
    if lean -j1 -DwarningAsError=true -R "$temp" "$temp/Changed.lean" >"$temp/log" 2>&1; then
        echo 'Accepted a changed UTF-8 verdict' >&2
        exit 1
    fi
    grep -q 'error:' "$temp/log"
    echo 'Replayed the five call sites and rejected a changed UTF-8 verdict'
fi
