#!/bin/sh
# test.sh [READER]: read modeled packets, then refuse each change listed in
# refusals.json with the text of the retired Python driver.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/packet-records.XXXXXXXX")
# macOS /bin/sh ends with status 0 after an unset variable when an EXIT trap
# is set. Only a run that reached its end counts as success.
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
if [ "$#" = 0 ]; then
    mkdir "$work/build"
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/build/"
    "${KAMOTSU:-kamotsu}" --package "$work/build" build >&2
    reader=$work/build/target/debug/packet_records
else
    reader=$(CDPATH='' cd -- "$(dirname "$1")" && pwd -P)/$(basename "$1")
fi
d=$work/packets
sh "$here/fixture.sh" "$d"
cd "$d"
if command -v sha256sum >/dev/null 2>&1; then pin=$(sha256sum <folder/report.json); else pin=$(shasum -a 256 <folder/report.json); fi
pin=${pin%% *}
read_records() {
    case $1 in
        release) "$reader" inputs pins.json release && "$reader" release pins.json release repo ;;
        folder) "$reader" folder folder "$pin" 16777216 ;;
        current) "$reader" current pins.json root before repo ;;
        restored) "$reader" restored before restored ;;
        reports) "$reader" reports assurance.json root ;;
        assurance) "$reader" assurance assurance.json root before repo commands.json ;;
        real) "$reader" real assurance.json root repo/formal/lean/audit/S1 ;;
    esac
}
for mode in release folder current restored reports assurance real; do read_records $mode; done >out
diff "$here/expected.txt" out >&2
[ "$("$reader" folder folder "$pin" 16777216 targets.json)" = ok ]
"$reader" file folder sites.json 64 "$(jq -r '.files["sites.json"]' folder/report.json)" | cmp - folder/sites.json
refuse() { # TEXT COMMAND
    text=$1
    shift
    code=0
    "$@" >out 2>err || code=$?
    if [ "$code" != 1 ] || [ "$(cat err)" != "$text" ]; then
        echo "expected status 1 and \"$text\", found $code and \"$(cat err)\"" >&2
        exit 1
    fi
}
refuse 'unlisted file other' "$reader" folder folder "$pin" 16777216 other
refuse 'bad input sites.json' "$reader" file folder sites.json 4 "$pin"

count=$(jq length "$here/refusals.json")
n=0
while [ "$n" -lt "$count" ]; do
    eval "$(jq -r --argjson n "$n" '.[$n] | "mode=\(.mode | @sh) file=\(.file | @sh) text=\(.refusal | @sh)
        jq=\(.jq // "" | @sh) sed=\(.sed // "" | @sh) add=\(.add // "" | @sh) rm=\(.rm // false) pins=\(.pins // false)"' "$here/refusals.json")"
    cp "$file" "$work/saved"
    cp pins.json "$work/pins"
    if [ "$rm" = true ]; then rm "$file"
    elif [ -n "$jq" ]; then jq -c "$jq" "$work/saved" >"$file"
    elif [ -n "$sed" ]; then sed "$sed" "$work/saved" >"$file"
    else cp "$file" "${file%"${file#*/*/}"}$add"; fi
    if [ "$pins" = true ]; then sh "$here/fixture.sh" . pins; fi
    refuse "$text" read_records "$mode"
    if [ -n "$add" ]; then rm "${file%"${file#*/*/}"}$add"; fi
    cp "$work/saved" "$file"
    cp "$work/pins" pins.json
    n=$((n + 1))
done
echo "Read seven modeled records and refused $count changes."
finished=yes
