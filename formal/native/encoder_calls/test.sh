#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    cp -R "$here/Kamotsu.toml" "$here/src" "$temp/"
    "${KAMOTSU:-kamotsu}" --package "$temp" build >&2
    bin=$temp/target/debug/encoder_calls
else
    bin=$1
fi
proof=$here/../EncoderCalls.lean.inc
source=$temp/EncoderCallsCandidate.lean
"$bin" "$here/fixture.json" "$proof" > "$source"
test "$(shasum -a 256 < "$source" | cut -d ' ' -f 1)" = \
    3cbca3ef89aa67aafb2d9c6e25fbdf1c8adec406735fc63423e21f44ea59c248
sed -n 's/^def records : Array Nat := #//p' "$source" > "$temp/rows"
jq -e 'length == 288' "$temp/rows" >/dev/null

refuse() {
    if "$bin" "$@" > "$temp/rejected" 2> "$temp/log" || test -s "$temp/rejected"; then
        echo 'An invalid encoder observation produced a result' >&2
        exit 1
    fi
    test -s "$temp/log"
}
for change in 'del(.routines[0])' '.routines |= reverse' '.routines[1].base += 1' \
        '.routines[2].target += 4' '.routines[3].code[0] += 4294967296' \
        '.routines[4].code += [0]' '.routines[5].code = []' '.routines[5].name = "advance"'; do
    jq -c "$change" "$here/fixture.json" > "$temp/changed"
    refuse "$temp/changed" "$proof"
done
refuse "$here/fixture.json"
refuse "$here/fixture.json" "$proof" "$proof"

# Each word is toggled in isolation. Ten changes preserve the original
# register interpreter's observations. Keep their complete row checks.
jq -r '
    .routines | to_entries[] | .key as $i | .value as $f |
    range(0; $f.code | length) as $j |
    ($f | .code[$j] |= (if .%2 == 0 then .+1 else .-1 end)) as $edited |
    "\($i) \($j) \({routines:[$edited]}|tojson)"' "$here/fixture.json" > "$temp/edits"
rejected=0
same=0
while read -r i j packet; do
    printf '%s' "$packet" > "$temp/changed"
    case "$i.$j" in
        0.5|1.16|2.24|2.36|3.24|3.36|4.24|4.33|5.22|5.31)
            "$bin" "$temp/changed" > "$temp/observed"
            jq -e --argjson i "$i" --slurpfile rows "$temp/rows" \
                '. == $rows[0][48*$i:48*($i+1)]' "$temp/observed" >/dev/null
            same=$((same + 1))
            ;;
        *)
            refuse "$temp/changed"
            rejected=$((rejected + 1))
            ;;
    esac
done < "$temp/edits"
test "$rejected" = 201
test "$same" = 10
echo 'Matched 288 encoder observations and 211 single-word edits. Rejected ten malformed inputs.'
# The seven encoder-specific controls in image_controls/src/callers.mkt
# use these byte offsets and masks. Apply each one to a fresh routine.
while read -r index offset mask; do
    jq -c --argjson i "$index" --argjson j "$((offset/4))" --argjson bit "$mask" '
        {routines:[.routines[$i] | .code[$j] |=
            (if ((. / $bit | floor) % 2) == 0 then .+$bit else .-$bit end)]}' \
        "$here/fixture.json" > "$temp/changed"
    refuse "$temp/changed"
done <<'EDITS'
4 24 1024
4 64 1024
4 72 1
0 52 1024
1 44 1
1 64 1024
5 64 1
EDITS
echo 'Rejected seven changes to the linked callers.'
# This independent release observer uses the same linked words as
# writer_trace. Match its recorded flag-zero rows and rejection reasons.
jq -c '{routines:[.text]}' "$here/../release/writer_trace/image.json" > "$temp/text"
"$bin" "$temp/text" > "$temp/observed"
jq -e --slurpfile reference "$here/text.json" \
    '[range(0;48;2) as $i | .[$i]] == $reference[0].rows' "$temp/observed" >/dev/null
jq -c '.controls[]' "$here/text.json" > "$temp/controls"
test "$(wc -l < "$temp/controls")" -eq 8
while read -r edit; do
    jq -ec --argjson edit "$edit" '
        .routines[0] |= (
            (($edit.pc - .base) / 4) as $index |
            select(.code[$index] == $edit.old) | .code[$index] = $edit.new
        )' "$temp/text" > "$temp/changed"
    refuse "$temp/changed"
    printf '%s' "$edit" | jq -r '.reason' | cmp - "$temp/log"
done < "$temp/controls"
echo 'Matched 24 release Text rows and eight independent rejection diagnostics.'

if [ "${ENCODER_CALLS_CHECK_LEAN:-0}" = 1 ]; then
    cd "$here/../../lean"
    export LEAN_PATH="$temp"
    lean -DwarningAsError=true -R "$temp" -o "$temp/EncoderCallsCandidate.olean" "$source"
    leanchecker EncoderCallsCandidate
    sed 's/ := #\[2, / := #[3, /' "$source" > "$temp/Changed.lean"
    if lean -DwarningAsError=true -R "$temp" "$temp/Changed.lean" > "$temp/rejection" 2>&1; then
        echo 'A changed advance result passed Lean' >&2
        exit 1
    fi
    grep -q 'error:' "$temp/rejection"
    echo 'Replayed the encoder table in Lean and rejected a changed result.'
fi
