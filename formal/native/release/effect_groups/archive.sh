#!/bin/sh
# Re-index the same eleven proof families and, optionally, compare
# regenerated evidence to one previously published effects archive.
set -eu
usage() {
    echo 'usage: archive.sh index IMAGE CORE GROUPS STAGE [PRIOR]'
    echo '       archive.sh replay IMAGE CORE GROUPS REPORT'
    echo '       archive.sh portable IMAGE CORE GROUPS STAGE RELEASE_DIR'
}
bad() { usage >&2; exit 2; }
case ${1-} in
    index) [ "$#" = 5 ] || [ "$#" = 6 ] || bad; packet=packet ;;
    replay) [ "$#" = 5 ] || bad; packet=replay-packet ;;
    portable) [ "$#" = 6 ] || bad; packet=portable-packet ;;
    -h|--help) usage; exit 0 ;;
    *) bad ;;
esac
native=$(CDPATH='' cd -- "$(dirname "$0")/../.." && pwd -P)
root=$(CDPATH='' cd "$native/../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/effect-index.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd "$work" && pwd -P)
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
MAKOTO_EFFECT_GROUPS=${MAKOTO_EFFECT_GROUPS:-$(literal_build release/effect_groups)}
MAKOTO_IMAGE_READER=${MAKOTO_IMAGE_READER:-$(literal_build image)}
export MAKOTO_EFFECT_GROUPS MAKOTO_IMAGE_READER
metadata=${MAKOTO_GUARD_INVENTORY:-$(literal_build release/guard_inventory)}
inventory=${MAKOTO_INVENTORY:-$(literal_build inventory)}
checker=$MAKOTO_EFFECT_GROUPS
cp "$2" "$work/image"
cp "$3" "$work/core"
cp "$4" "$work/groups"
"$MAKOTO_IMAGE_READER" index "$work/image" >"$work/index"
"$MAKOTO_IMAGE_READER" entries "$work/image" "$work/core" >"$work/entries"
"$MAKOTO_IMAGE_READER" linkage "$work/image" >"$work/linkage"
"$metadata" metadata "$work/index" "$work/image" "$work/entries" "$work/linkage" >"$work/metadata"
"$checker" "$packet" "$work/groups" "$work/core" "$work/metadata" >"$work/packet"
"$inventory" linked "$work/packet" "$work/image" >"$work/inventory"
if [ "$1" = replay ]; then
    layout=${MAKOTO_STRING_EVIDENCE:-$(literal_build release/string_evidence)}
    receipt=$(realpath "$5")
    cp "$receipt" "$work/prior"
    leaf=$("$layout" directory "$work/prior")
    previous=$(dirname "$receipt")/$leaf
    "$checker" replay "$work/prior" "$work/image" "$work/core" \
        "$previous/entry-proofs.json" "$previous/linked-callees.json" "$work/inventory"
    exit 0
fi
stage=$5
if [ "$1" = portable ]; then
    "$checker" portable-inputs "$work/groups" "$work/metadata" \
        "$6/helper.json" "$6/scalar.json" >"$work/request"
    "$checker" generated "$work/request" "$work/packet" "$work/image" >"$work/generated"
    "$checker" proofs-file "$work/inventory" >"$work/proofs"
    "$checker" callees-file "$work/inventory" >"$work/callees"
    jq -aeS . "$work/generated" >"$work/generated.json"
    mv "$work/generated.json" "$6/generated.json"
    mv "$work/proofs" "$stage/entry-proofs.json"
    mv "$work/callees" "$stage/linked-callees.json"
    exit 0
fi
sources=${MAKOTO_PROOF_SOURCES:-$(literal_build proof_sources)}
cp "$stage/crc64/helper.json" "$work/helper"
: >"$work/prior"
if [ "$#" = 6 ]; then
    cp "$6" "$work/prior"
    [ -s "$work/prior" ] || bad
fi
sh "$release/normal_effects.sh" adapter "$work/image" "$work/adapter" >"$work/unit"
"$checker" helper-inputs "$work/groups" "$work/metadata" "$work/helper" "$work/unit" >"$work/request"
"$checker" generated "$work/request" "$work/packet" "$work/image" >"$work/generated"
"$checker" request "$work/groups" "$work/helper" "$work/unit" "$work/generated" "$work/prior" >"$work/completed"
"$checker" proofs-file "$work/inventory" >"$work/entry-proofs.json"
"$checker" callees-file "$work/inventory" >"$work/linked-callees.json"
"$sources" release "$root" >"$work/sources"
"$checker" report-file "$work/sources" >"$work/verification-sources.json"
"$checker" index "$work/completed" "$work/image" "$work/core" "$work/entry-proofs.json" \
    "$work/linked-callees.json" "$work/verification-sources.json" >"$work/report"
"$checker" report-file "$work/report" >"$work/normal-effects.json"
mkdir -p "$stage/adapter"
cp -R "$work/adapter/." "$stage/adapter/"
for output in entry-proofs linked-callees verification-sources normal-effects; do
    mv "$work/$output.json" "$stage/$output.json"
done
cat "$work/report"
