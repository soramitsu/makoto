#!/bin/sh
# Portable replay of the two linked layouts and exact scalar observations.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
native=$(CDPATH='' cd "$here/.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/utf8-test.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd "$work" && pwd -P)
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
case "$#" in
    0) machine=$(literal_build utf8_machine) ;;
    1) machine=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P)/$(basename "$1") ;;
    *) echo 'usage: test.sh [utf8_machine]' >&2; exit 2 ;;
esac
cd "$work"
reject() {
    status=0
    "$machine" "$@" >partial 2>diagnostic || status=$?
    if [ "$status" -ne 1 ] || [ -s partial ] || [ ! -s diagnostic ]; then
        echo "unexpected result for $*" >&2
        exit 1
    fi
}

xxd -r -p "$here/test/tables.hex" > tables
cp tables altered
printf '\000' | dd of=altered bs=1 count=1 conv=notrunc 2>/dev/null
while read -r mode start private group; do
    input=$here/test/$mode.json
    links=$here/test/$mode-links.json
    "$machine" "$mode-text" "$input" > ranges
    jq -e --argjson a "$start" '.==[[$a,16],[$a+16,16],[$a+32,16]]' ranges >/dev/null
    "$machine" "$mode" "$input" "$links" tables > coverage
    jq -e --argjson n "$private" '.=={"simdutf8::valid_utf8":169,"payload::valid_utf8":10,
        "simdutf8::utf8_words":$n}' coverage >/dev/null
    jq '.digest="changed"' "$input" > changed
    reject "$mode" changed "$links" tables
    jq '.imports|=map(select(.[1]!="_memcpy"))' "$links" > missing
    reject "$mode" "$input" missing tables
    reject "$mode" "$input" "$links" altered
    # Repeat the instruction edits requested by the live controls driver.
    jq -r --arg group "$group" '.[$group][] | [.caller,.offset,.mask] | @tsv' \
        "$native/release/controls/word_cases.json" > edits
    test "$(wc -l < edits)" -eq 25
    while read -r name pos mask; do
        jq --arg name "$name" --argjson i "$((pos/4))" --argjson mask "$mask" \
            '.entries[$name].code[$i] |= if (./$mask|floor)%2==0 then .+$mask else .-$mask end' \
            "$input" > changed
        reject "$mode" changed "$links" tables
    done < edits
done <<'LAYOUTS'
checked 48192 177 utf8
release 46800 176 utf8-release
LAYOUTS

input=$here/test/release.json
links=$here/test/release-links.json
"$machine" rows "$input" "$links" tables > observations
"$machine" scalar "$input" > mutation
jq -jcS . mutation > counterexample
shasum -a 256 -c <<'HASHES'
7dad02edcf51348fb0273a4a4ede65bb7e9500583e1a5096d4476e0916020eea  observations
e5f0062bd324cd8a76cbae14b697ef1cb99909a800925403dcfe479de0091660  counterexample
HASHES
jq '.entries["simdutf8::valid_utf8"].code[259]=0' "$input" > changed
reject scalar changed
test "$("$machine" words "$input" "$links")" = 176
while read -r pc instruction; do
    jq --argjson i "$((pc/4))" --argjson word "$instruction" \
        '.entries["simdutf8::utf8_words"].code[$i]=$word' "$input" > changed
    reject words changed "$links"
done <<'SCANNER'
56 1384120320
1308 1384120352
52 1409291393
36 1409286530
SCANNER

# Both all-ones witnesses set the high bit. Only the private witness
# also requires the exact pair of reads. Full symbolic execution always
# requires both reads regardless of the concrete witness.
jq -r '.entries["simdutf8::valid_utf8"].code[122:129][]' "$input" > words
while read -r word; do
    printf '%02x%02x%02x%02x' "$((word&255))" "$(((word>>8)&255))" "$(((word>>16)&255))" "$((word>>24))"
done < words | xxd -r -p > fast
test "$("$machine" high fast)" = true
test "$("$machine" high-private fast)" = true
printf '\101' | dd of=fast bs=1 seek=2 conv=notrunc 2>/dev/null
test "$("$machine" high fast)" = true
reject high-private fast
echo 'Matched both UTF-8 layouts, 17,664 scalar cases and the progress witnesses. Rejected 62 changes.'
