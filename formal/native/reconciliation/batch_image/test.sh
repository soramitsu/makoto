#!/usr/bin/env bash
# Read a linked fixture and fourteen changed copies of it. The retired
# arm.py recorded each digest and refusal from the same bytes. JSON is
# compared after sorting its members. A refusal must print no result.
set -euo pipefail
# This script uses <( ), which bash 3.2 refuses in POSIX mode. So errexit
# is off inside $( ), and every step of such a function returns its failure.
dir=$(cd "$(dirname "$0")" && pwd)
host=$dir/../batch_image.sh
tmp=$(mktemp -d)
# Bash 3.2 leaves an EXIT trap with status 0 after a failed ${name:?}.
# Only a run that reaches its end may report success.
finished=
trap 'status=$?; rm -rf "$tmp"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'echo "stopped by a signal" >&2; exit 143' HUP INT TERM
build() (
    # shellcheck source=/dev/null
    source "$dir/../reservation_host.sh" || return 1
    # shellcheck disable=SC2034
    work=$tmp here=$dir/..
    path=$(build_reader "$1") || return 1
    [[ -x $path ]] || return 1
    echo "$path"
)
MACHO_IMAGE=${MACHO_IMAGE:-$(build image)}
TIMED_CLOSURE=${TIMED_CLOSURE:-$(build timed_closure)}
BATCH_ADAPTER=${BATCH_ADAPTER:-$(build batch_adapter)}
export MACHO_IMAGE TIMED_CLOSURE BATCH_ADAPTER
digest() {
    if command -v sha256sum >/dev/null; then sha256sum | cut -c1-64
    else shasum -a 256 | cut -c1-64
    fi
}
cases=$dir/cases.json
gzip -dc "$dir/fixture.dylib.gz" >"$tmp/original"
# Flip bits at the listed byte offsets of a copy.
change() {
    local at bits byte
    cp "$tmp/original" "$tmp/changed"
    while read -r at bits; do
        byte=$(od -An -tu1 -j "$at" -N 1 "$tmp/original" | tr -d ' ')
        # shellcheck disable=SC2059
        printf "\\$(printf %03o "$(( byte ^ bits ))")" |
            dd of="$tmp/changed" bs=1 seek="$at" conv=notrunc 2>/dev/null
    done < <(jq -r --argjson i "$1" '.[$i].edits[]|@tsv' "$cases")
}
count=$(jq length "$cases")
for ((i=0;i<count;i++)); do
    label=$(jq -r --argjson i "$i" '.[$i].change' "$cases")
    change "$i"
    if (( i )) && cmp -s "$tmp/original" "$tmp/changed"; then echo "no change for $label" >&2; exit 1; fi
    modes=0
    while IFS=$'\t' read -r mode wanted; do
        modes=$((modes+1))
        set -- "$mode" "$tmp/changed"
        if [[ $mode == relink ]]; then set -- "$@" "$tmp/original"; fi
        status=0
        bash "$host" "$@" >"$tmp/out" 2>"$tmp/reason" || status=$?
        if [[ $wanted == - ]]; then
            jq -r --argjson i "$i" --arg m "$mode" '.[$i].results[$m].refusal' "$cases" >"$tmp/wanted"
            if [[ $status != 1 || -s $tmp/out ]] || ! cmp "$tmp/wanted" "$tmp/reason"; then
                echo "$label: $mode was not refused as recorded" >&2
                exit 1
            fi
        else
            [[ $status == 0 && ! -s $tmp/reason ]] || { cat "$tmp/reason" >&2; exit 1; }
            case $mode in body|frame) cp "$tmp/out" "$tmp/result" ;; *) jq -cS . "$tmp/out" >"$tmp/result" ;; esac
            [[ $(digest <"$tmp/result") == "$wanted" ]] ||
                { echo "$label: $mode has a different result" >&2; exit 1; }
        fi
    done < <(jq -r --argjson i "$i" '.[$i].results|to_entries[]|[.key,if (.value|type)=="string" then .value else "-" end]|@tsv' "$cases")
    # A failure of jq inside <( ) has no status of its own.
    [[ $modes -gt 0 && $modes == "$(jq --argjson i "$i" '.[$i].results|length' "$cases")" ]] ||
        { echo "$label: incomplete results" >&2; exit 1; }
done

# One function can also be selected by its name or by a unique suffix.
suffix='*_4main6corpus3ffi12record_batch'
name=__RNvNtCs1_4main6corpus3ffi12record_batch
[[ $(bash "$host" entry "$tmp/original") == 12388 ]]
[[ $(bash "$host" entry "$tmp/original" "$suffix") == 12080 ]]
bash "$host" body "$tmp/original" "$suffix" | od -An -v -tx1 | tr -d ' \n' |
    cmp - <(tr -d '\n' <"$dir/../batch_adapter/fixtures/after.hex")
[[ $(bash "$host" entry "$tmp/original" "$name") == 12080 ]]
[[ $(bash "$host" calls "$tmp/original" | jq -c 'length,.[0]' | tr '\n' ' ') == '16 [19,0,65535] ' ]]

# Several functions come from one copy of the image, in the given order.
batch=_makoto_23niue_fee_reconciliation_14reconciliation_record_batch
bash "$host" code "$tmp/original" "$suffix" "$batch" "$name" >"$tmp/out" 2>"$tmp/reason" &&
    { echo 'accepted two names for one entry' >&2; exit 1; }
[[ ! -s $tmp/out && $(cat "$tmp/reason") == 'ambiguous or patched function entry' ]]
bash "$host" code "$tmp/original" "$suffix" "$batch" >"$tmp/code"
for i in 0 1; do
    symbol=$suffix
    if [[ $i == 1 ]]; then symbol=$batch; fi
    [[ $(jq ".[$i][0]" "$tmp/code") == "$(bash "$host" entry "$tmp/original" "$symbol")" ]]
    bash "$host" body "$tmp/original" "$symbol" | od -An -v -tx1 | tr -d ' \n' >"$tmp/hex"
    [[ -s $tmp/hex && $(jq -r ".[$i][1]" "$tmp/code") == "$(cat "$tmp/hex")" ]]
done
[[ $(jq length "$tmp/code") == 2 ]]
# The instruction section starts at file offset 624, as otool -l shows.
bash "$host" text "$tmp/original" >"$tmp/text"
[[ $(wc -c <"$tmp/text") -eq 56772 ]]
tail -c +625 "$tmp/original" | head -c 56772 | cmp - "$tmp/text"

refuse() {
    local reason=$1 status=0
    shift
    bash "$host" "$@" >"$tmp/out" 2>"$tmp/reason" || status=$?
    [[ $status == 1 && ! -s $tmp/out && $(cat "$tmp/reason") == "$reason" ]] ||
        { echo "accepted $*" >&2; exit 1; }
}
refuse 'ambiguous or absent timing symbol record_batch' entry "$tmp/original" '*record_batch'
refuse 'ambiguous or absent timing symbol filler' entry "$tmp/original" '*filler'
refuse 'missing or ambiguous symbol _filler' entry "$tmp/original" _filler
refuse 'missing or ambiguous symbol _filler' code "$tmp/original" "$batch" _filler
printf 'not an image' >"$tmp/text"
refuse 'expected a linked arm64 executable or dylib' text "$tmp/text"
bash "$host" body "$tmp/original" >"$tmp/body"
printf '\0' >>"$tmp/body"
refuse 'different grouped fallback' grouped-frame "$tmp/original" "$tmp/body"
for bad in "" "body" "other $tmp/original" "relink $tmp/original" "code $tmp/original" "frame $tmp/original extra" "text $tmp/original extra" "body $tmp/original one two"; do
    status=0
    # Split the arguments of each malformed command.
    # shellcheck disable=SC2086
    bash "$host" $bad >"$tmp/out" 2>"$tmp/reason" || status=$?
    [[ $status == 2 && ! -s $tmp/out ]] || { echo "accepted command $bad" >&2; exit 1; }
done
# No reader call may pass without an answer. The host uses <( ), so only
# bash can run it.
. "$dir/../batch_paths/silent.sh"
( # The wrappers take the names of the readers inside this subshell only.
    dir=$tmp
    for name in MACHO_IMAGE TIMED_CLOSURE BATCH_ADAPTER; do quiet "$name" "${!name}"; done
    export MACHO_IMAGE=$dir/quiet/MACHO_IMAGE TIMED_CLOSURE=$dir/quiet/TIMED_CLOSURE BATCH_ADAPTER=$dir/quiet/BATCH_ADAPTER
    for mode in entry text frame adapter adapter-controls calls lift lift-controls; do silent bash . "$host" "$mode" "$tmp/original"; done
    silent bash . "$host" relink "$tmp/original" "$tmp/original"
    silent bash . "$host" code "$tmp/original" "$batch" "$suffix"
    [[ $(silenced) == 53 ]]
)
# A grouped batch has no frame of its own. The two extractions of its body
# must agree, even if the reader returns other bytes for the text.
cat >"$tmp/closure" <<'S'
#!/bin/sh
case $1 in frame) echo 0 ;; grouped-frame) printf %s "$DEPTH" ;; *) exec "$CLOSURE" "$@" ;; esac
S
cat >"$tmp/reader" <<'S'
#!/bin/sh
"$READER" "$@" || exit 1
if [ "$1" = text ] && [ "$LONGER" = yes ]; then printf '\0\0\0\0'; fi
S
chmod +x "$tmp/closure" "$tmp/reader"
export CLOSURE=$TIMED_CLOSURE READER=$MACHO_IMAGE LONGER=no DEPTH=1088
TIMED_CLOSURE=$tmp/closure MACHO_IMAGE=$tmp/reader
printf 1088 | cmp - <(bash "$host" frame "$tmp/original")
LONGER=yes
refuse 'different grouped fallback' frame "$tmp/original"
LONGER=no
for DEPTH in '' 1088x; do refuse 'invalid Core inputs' frame "$tmp/original"; done
echo "$count linked images: every body, frame, adapter, closure and relink matches"
finished=yes
