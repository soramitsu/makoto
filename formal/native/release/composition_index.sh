#!/usr/bin/env bash
# Index existing same-image proofs. The independent source and executable
# readers must accept the inputs before any domain report enters the index.
set -euo pipefail
usage() { echo 'usage: composition_index.sh IMAGE CORE MANIFEST OUT'; }
if [[ $# == 1 && ( $1 == -h || $1 == --help ) ]]; then usage; exit 0; fi
if [[ $# != 4 ]]; then usage >&2; exit 2; fi
native=$(cd "$(dirname "$0")/.." && pwd -P)
base=$(cd "$(dirname "$3")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/composition-index.XXXXXXXX")
cleanup() { rm -rf "$work"; }
trap cleanup EXIT
trap 'exit 1' HUP INT TERM
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
guard=${MAKOTO_GUARD_INVENTORY:-$(literal_build release/guard_inventory)}
reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
tables=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
suite=${MAKOTO_STRING_EVIDENCE:-$(literal_build release/string_evidence)}
revision=${MAKOTO_REVISION:-$(literal_build release/revision)}
cp "$1" "$work/image"
cp "$2" "$work/core"
cp "$3" "$work/manifest"
"$guard" stage "$work/manifest" "$base" "$work" >"$work/refs"
"$tables" source "$work/core" "$work/artifact" "$work/ofuda" "$work/replay" >"$work/identity"
"$suite" canonical "$work/core" >"$work/checked"
"$suite" canonical "$work/artifact" >"$work/canonical"
"$tables" compare "$work/checked" "$work/canonical" >"$work/transfer"
"$reader" linked "$work/image" "$work/core" "$work/image" "$work/artifact" >"$work/linked"
"$revision" binding "$work/identity" "$work/linked" "$work/transfer" >"$work/binding"
if [[ -f $work/revision ]]; then
    bash "$release/revision/observe.sh" "$revision" "$work" "$base"
fi
"$guard" domains "$work/refs" "$base" "$work/core" "$work" >"$work/checks"
"$reader" index "$work/image" >"$work/index"
"$reader" entries "$work/image" "$work/core" >"$work/entries"
"$reader" linkage "$work/image" >"$work/linkage"
"$guard" metadata "$work/index" "$work/image" "$work/entries" "$work/linkage" >"$work/metadata"
"$guard" compose "$work/metadata" "$work/checked" "$work/image" "$work/checks" >"$work/packet"

mkdir "$work/ready"
: >"$work/protected"
if [[ -f $work/guard-reports ]]; then
    MAKOTO_GUARD_INVENTORY=$guard bash "$release/guard_inventory/replay.sh" index "$work" "$base" >"$work/protected"
fi
mkdir -p "$4"
out=$(cd "$4" && pwd -P)
"$guard" publish "$work/packet" "$work/binding" "$work/protected" "$work/core" \
    "$work/manifest" "$base/$(basename "$3")" "$out" "$work/ready" >"$work/result"
if [[ -d $work/ready/protected-guards ]]; then
    mkdir -p "$out/protected-guards"
    cp -R "$work/ready/protected-guards/." "$out/protected-guards/"
fi
for name in calls imports composition; do
    mv "$work/ready/$name.json" "$out/$name.json"
done
cat "$work/result"
