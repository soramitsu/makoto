#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/reader_calls
else
    bin=$1
fi
digest() {
    shasum -a 256 < "$1" | cut -d ' ' -f 1
}
fixture=$here/../reader_domains/fixture.json
xxd -r -p "$here/../reader_domains/fixture.hex" > "$temp/code"
prefix=$(jq -r '.routines[] | select(.[0]=="payload::get_prefix") | .[1]' "$fixture")
utf=$(jq -r '.routines[] | select(.[0]=="simdutf8::valid_utf8") | .[1]' "$fixture")
kind=0
for name in payload::get_span collections::next_element collections::next_entry \
            collections::open_entries collections::open_map collections::open_sequence \
            payload::read_bytes payload::read_field payload::get_tagged payload::read_option \
            payload::read_result payload::read_string; do
    # The shared domain fixture stores cumulative byte lengths.
    jq -r --arg n "$name" '.routines as $r | range(0; $r|length) as $i |
        select($r[$i][0]==$n) | [$r[$i][1], $r[$i-1][2], $r[$i][2]] | @tsv' "$fixture" > "$temp/info"
    read -r base begin stop < "$temp/info"
    printf '[%s,%s,%s,%s]' "$kind" "$base" "$prefix" "$utf" > "$temp/meta"
    dd if="$temp/code" of="$temp/body" bs=1 skip="$begin" count="$((stop-begin))" 2>/dev/null
    "$bin" rows "$temp/meta" "$temp/body" > "$temp/row"
    cat "$temp/row"
    echo
    jq -ec --arg n "$name" '.[2][] | [$n]+.' "$temp/row" >> "$temp/events"

    if [ "$kind" = 2 ] || [ "$kind" = 8 ]; then
        "$bin" control "$temp/meta" "$temp/body" > "$temp/result"
    fi
    # Compare the complete observation stream for every changed word.
    xxd -p -c4 "$temp/body" > "$temp/words"
    i=0
    while [ "$i" -lt "$(((stop-begin)/4))" ]; do
        awk -v line="$((i+1))" '
            NR==line {
                digit=index("0123456789abcdef",substr($0,2,1))
                $0=substr($0,1,1) substr("1032547698badcfe",digit,1) substr($0,3)
            }
            { print }
        ' "$temp/words" | xxd -r -p > "$temp/edit"
        if "$bin" rows "$temp/meta" "$temp/edit" > "$temp/result" 2> "$temp/error"; then
            cat "$temp/result"
            echo
        else
            test "$?" = 1
            test ! -s "$temp/result"
            grep -Fxq 'invalid linked reader path' "$temp/error"
            echo reject
        fi
        if { [ "$kind" = 2 ] && [ "$i" = 46 ]; } || { [ "$kind" = 8 ] && [ "$i" = 42 ]; }; then
            if "$bin" control "$temp/meta" "$temp/edit" > "$temp/result" 2> "$temp/error"; then exit 1; fi
            grep -Fxq 'invalid linked reader path' "$temp/error"
        fi
        i=$((i+1))
    done
    kind=$((kind+1))
done > "$temp/projections"
test "$(digest "$temp/projections")" = 6ba12852bdf31609f7e0764e2fe79df9a6b27824b2b9f827202175d48d7c243a
jq -c '.observed[]' "$fixture" > "$temp/original"
cmp "$temp/events" "$temp/original"
echo 'Matched 12 readers, 36 distinct call observations and 733 single-word edits'

# The forwarding table is captured separately by the Text evaluator.
echo 0a0a09090e0e0d0d02020202060606060a0a0d0d0e0e0d0d02020202060606060a0a09090e0e0d0d0202020206060606 |
    xxd -r -p > "$temp/text"
"$bin" text "$temp/text" > "$temp/lemma"
test "$(digest "$temp/lemma")" = 19776325390e9d382c7dd95c2f42cf4bd90ec1d16c22920ce44a4a41ccfd0453
if [ "${READER_CALL_CHECK_LEAN:-0}" = 1 ]; then
    cd "$temp"
    { echo 'import Lean'; cat lemma; } > Forward.lean
    lean -j1 -DwarningAsError=true -o Forward.olean Forward.lean
    LEAN_PATH="$temp" leanchecker Forward
    printf '\013' | dd of=text bs=1 conv=notrunc 2>/dev/null
    { echo 'import Lean'; "$bin" text text; } > Changed.lean
    if lean -j1 -DwarningAsError=true Changed.lean > changed.log 2>&1; then exit 1; fi
    grep -q 'error:' changed.log
    echo 'Lean checked the Text table and rejected the changed first result'
fi
