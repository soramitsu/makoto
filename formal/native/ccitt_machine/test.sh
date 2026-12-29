#!/bin/sh
# Keep the linked bodies and the constant bytes. Real-image runs always
# regenerate the selections and the addresses from the supplied image.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
native=$(CDPATH='' cd "$here/.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/ccitt-test.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd "$work" && pwd -P)
. "$native/release/literal_tools.sh"
case "$#" in
    0) machine=$(literal_build ccitt_machine) ;;
    1) machine=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P)/$(basename "$1") ;;
    *) echo "usage: test.sh [ccitt_machine]" >&2; exit 2 ;;
esac
cd "$work"
reject() {
    status=0
    "$machine" "$@" > partial 2> diagnostic || status=$?
    test "$status" -eq 1 && test ! -s partial && test -s diagnostic
}
while read -r mode addr prefix wrapper group edits; do
    bodies=$here/test/$mode.json
    jq --argjson addr "$addr" '.[0][0]=$addr' "$here/test/table.json" > table
    "$machine" "$mode" "$bodies" table > actual
    jq -e --argjson n "$prefix" --argjson w "$wrapper" '.=={prefix_crc:$n,checksum:$w}' actual >/dev/null
    jq '.digest="other"' "$bodies" > changed
    reject "$mode" changed table
    jq '.[0][0]+=2' table > altered
    reject "$mode" "$bodies" altered
    jq '.[0][1]|=.[4:]' table > altered
    reject "$mode" "$bodies" altered

    # Mutate each instruction from the shared controls manifest. The
    # manifest uses one-bit masks, so the change is always reversible.
    jq -r --arg g "$group" '.[$g][] | [.caller,.offset,.mask] | @tsv' \
        "$native/release/controls/word_cases.json" > cases
    test "$(wc -l < cases)" -eq "$edits"
    while read -r caller offset mask; do
        if [ "$caller" != _mk_ccitt_table ]; then
            jq --arg name "$caller" --argjson i "$((offset/4))" --argjson mask "$mask" \
                '.entries[$name].code[$i] |= if (./$mask|floor)%2==0 then .+$mask else .-$mask end' \
                "$bodies" > changed
            reject "$mode" changed table
        elif [ "$offset" -gt 0 ]; then
            # Corrupt one non-basis entry, invalidating linearity.
            jq --argjson i "$((2*offset))" '.[0][1]|=(.[:$i]+"ff"+.[$i+2:])' table > altered
            reject "$mode" "$bodies" altered
        else
            # Flip the low bit of every odd halfword in row zero. This
            # preserves linearity and must fail the independently computed
            # transition rather than the table shape check.
            jq '.[0][1] |= (reduce range(5;1024;8) as $i (.;
                ("0123456789abcdef"|split("")) as $hex |
                .[$i:$i+1] as $digit | ($hex|index($digit)) as $n |
                .[:$i]+$hex[if $n%2 == 0 then $n+1 else $n-1 end]+.[$i+1:]))' table > altered
            reject "$mode" "$bodies" altered
            grep -Eq 'reduction|transition' diagnostic
        fi
    done < cases
    echo "$mode CRC16 instruction counts and $edits controls passed"
done <<'CASES'
checked 51696 166 11 crc16 21
release 50440 162 2 crc16-release 20
CASES
