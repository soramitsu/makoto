#!/bin/sh
# Generate one caller projection or replay its mutation controls against
# the same selected instructions. Outputs are inputs to the Lean driver.
set -eu
usage() {
    echo 'usage: linked.sh IMAGE CORE crc-writer|crc-reader|open-result|open-calls|header-observed|open-stack|reader-controls|comparison-controls|writer-controls [SITE]' >&2
    exit 2
}
[ "$#" -ge 3 ] || usage
image=$1 core=$2 mode=$3
case "$mode" in
    writer-controls)
        [ "$#" = 4 ] || usage
        case "$4" in ''|*[!0-9]*) usage ;; esac ;;
    crc-writer|crc-reader|open-result|open-calls|header-observed|open-stack|reader-controls|comparison-controls)
        [ "$#" = 3 ] || usage ;;
    *) usage ;;
esac
native=$(CDPATH='' cd -- "$(dirname "$0")/../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/frame-observe.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd "$work" && pwd -P)
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
tables=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
machine=${MAKOTO_FRAME_TRACE:-$(literal_build frame_trace)}
project=${MAKOTO_TERM_PROJECTION:-$(literal_build release/term_projection)}
cp "$image" "$work/image"
cp "$core" "$work/core"
"$reader" ranges "$work/image" "$work/core" > "$work/ranges"
case "$mode" in
    crc-writer|writer-controls) plan=writer name=seal_frame ;;
    open-stack|header-observed) plan=bounded name=inspect_header_bounded ;;
    *)
        plan=reader name=open_frame
        if jq -e 'any(.fns[]; .name.module=="frame" and .name.name=="inspect_header_bounded")' "$work/core" >/dev/null; then
            plan=stream
        fi ;;
esac
"$tables" select "$work/core" "$native/frame_trace/$plan.json" "$work/ranges" "$work/image" > "$work/selection"
if [ "$mode" = header-observed ]; then
    echo '[]' > "$work/links"
    "$machine" "$name" "$work/selection" "$work/links" header-observed > "$work/trace"
    jq -acSj --rawfile template "$release/term_projection/header_observed.lean.inc" \
        --rawfile audit "$native/core_axioms.lean.inc" '.+{$template,$audit}' "$work/trace" > "$work/request"
    "$project" header-observed "$work/request" > "$work/module"
    jq -ec '{paths}' "$work/trace"
    cat "$work/module"
    exit 0
fi
if [ "$mode" = open-stack ]; then
    echo '[]' > "$work/links"
    "$machine" "$name" "$work/selection" "$work/links" bounded > "$work/trace"
    "$project" linked-stack "$work/selection" "$work/trace"
    exit 0
fi
echo '["_mk_crc64_xz_copy"]' > "$work/key"
"$reader" code "$work/image" "$work/key" > "$work/links"
case "$mode" in
    *-controls)
        printf '{"family":"%s","site":%s}\n' "${mode%-controls}" "${4:-null}" > "$work/request"
        "$project" linked-controls "$work/selection" "$work/request" > "$work/probes"
        "$machine" "$name" "$work/probes" "$work/links" "$mode" > "$work/errors"
        set --
        if [ "$mode" = comparison-controls ]; then
            "$machine" "$name" "$work/selection" "$work/links" > "$work/header"
            set -- "$work/header"
        fi
        "$project" linked-controls "$work/selection" "$work/request" "$work/errors" "$@"
        exit 0 ;;
    crc-writer) template=$release/prepared_crc_call.lean.inc ;;
    crc-reader) template=$release/term_projection/open_registers.lean.inc ;;
    open-result) template=$release/term_projection/open_observed.lean.inc ;;
    open-calls) template=$release/term_projection/open_calls.lean.inc ;;
esac
"$machine" "$name" "$work/selection" "$work/links" "$mode" > "$work/trace"
jq -cj --rawfile template "$template" --rawfile audit "$native/core_axioms.lean.inc" \
    '.+{template:$template,audit:$audit}' "$work/trace" > "$work/inputs"
"$project" "$mode" "$work/inputs"
