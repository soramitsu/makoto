#!/bin/sh
# Bind the native scalar trace and original linked words to the read
# projections. No Lean compilation or publication happens at this stage.
set -eu
usage() { echo 'usage: linked.sh IMAGE schedule|lane_tail|wide|entry|suffix|machine [CALLER]' >&2; exit 2; }
[ "$#" -ge 2 ] || usage
image=$1 phase=$2
case "$phase" in
    schedule|lane_tail|wide|entry|suffix) [ "$#" = 2 ] || usage ;;
    machine) [ "$#" = 3 ] && [ -s "$3" ] || usage ;;
    *) usage ;;
esac
native=$(CDPATH='' cd -- "$(dirname "$0")/../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/crc-read.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd "$work" && pwd -P)
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
# shellcheck source=formal/native/crc64_machine/linked.sh
. "$native/crc64_machine/linked.sh"
symbol=_mk_crc64_xz_copy
crc64_collect
schedule=${MAKOTO_CRC_SCHEDULE:-$(literal_build release/crc_schedule)}
: > "$work/caller"
if [ "$phase" = machine ]; then cp "$3" "$work/caller"; fi
project() {
    : > "$work/trace"
    if [ "$phase" = entry ] || [ "$phase" = machine ]; then
        "$machine" read "$1" "$work/table" "$work/meta" "$work/seed" > "$work/trace" || return "$?"
    fi
    "$schedule" linked "$1" "$phase" "$work/trace" "$work/table" "$release" "$work/caller" "$work/meta"
}
project "$work/code" > "$work/projection"
if [ "$phase" = entry ]; then
    jq -ec '.detail.mutations[]' "$work/projection" > "$work/edits"
    while read -r edit; do
        printf '%s' "$edit" > "$work/edit"
        "$schedule" edit "$work/code" "$work/edit" > "$work/changed"
        # A changed instruction can itself change the required seed.
        if "$machine" seed-range "$work/changed" "$work/table" "$work/meta" > "$work/range" &&
           "$reader" text "$work/image" "$work/range" > "$work/seed" &&
           project "$work/changed" > "$work/alternate"; then
            "$schedule" changed "$work/projection" "$work/alternate" >/dev/null || {
                echo "undetected CRC prologue mutation $edit" >&2
                exit 1
            }
        else
            status=$?
            # Only ordinary checker refusals count as a detected edit.
            [ "$status" = 1 ] || exit "$status"
        fi
    done < "$work/edits"
fi
cat "$work/projection"
