#!/bin/sh
# Collect field and writer observations, then independently replay their
# linked-store proof against the checked direct stack modules.
set -eu
native=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
usage() { echo 'usage: prefix_slots.sh IMAGE CORE DIRECT OUT'; }
case ${1-} in -h|--help) usage; exit 0 ;; esac
[ "$#" = 4 ] || { usage >&2; exit 2; }
direct=$(CDPATH='' cd -- "$3" && pwd -P)
mkdir -p "$4"
out=$(CDPATH='' cd -- "$4" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/prefix-slots.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd -- "$work" && pwd -P)
cp "$1" "$work/image"
cp "$2" "$work/core"
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
writers=${MAKOTO_PREFIX_WRITERS:-$(literal_build release/prefix_writers)}
marks=${MAKOTO_LINK_MARKS:-$(literal_build release/link_marks)}
copy=${MAKOTO_COPY_PATHS:-$(literal_build release/copy_paths)}
slots=${MAKOTO_SLOT_PATHS:-$(literal_build release/slot_paths)}

cd "$work"
ln -s "$out" out
# shellcheck source=formal/native/release/prefix_entries/prepare.sh
. "$release/prefix_entries/prepare.sh"
prefix_bind
prefix_field
"$entries" operands >operands
"$marks" --decode operands >fixed

writer() {
    kind=$1
    "$entries" "$kind" >"$kind"
    "$entries" "$kind-preflight" >input
    "$span" "preflight-$kind" input >"$kind.preflight"
    jq -ec '.code' input >words
    "$writers" "$kind" words >"$kind.paths"
    "$entries" "$kind-tail" >input
    "$span" "tail-$kind" input >"$kind.tail"
    for path in zero positive; do
        "$entries" "$kind-$path" >args
        "$copy" bulk args "$kind" >"$kind.$path"
    done
}
writer span
writer text
"$entries" claims >claims
"$slots" prefixes claims "$native/LengthWrite.lean.inc" "$release/slot_paths/prefix_model.lean.inc" >packet
jq -erj '.[0]' packet >out/PrefixSlots.lean
sh "$release/guard_observer/compile.sh" "$out/PrefixSlots.lean" "$out" "$out:$direct"
"$entries" receipt >receipt
sed '1d' receipt >checked
mv checked out/link-slot-prefixes.json
head -n 1 receipt
