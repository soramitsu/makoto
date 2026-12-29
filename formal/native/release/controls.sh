#!/bin/sh
# Each control starts with the original linked image. Let the same
# independent interpreter used on the original observe the changed words.
set -eu
native=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
usage() {
    echo 'usage: controls.sh crc IMAGE [--core CORE]'
    echo '       controls.sh checksum|forward|length_read|length_write IMAGE CORE'
    echo '       controls.sh crc16|utf8|text_object IMAGE CORE [--release]'
    echo '       controls.sh container|memory|frame|progress|scalar --help'
}
bad() { usage >&2; exit 2; }
case "${1:-}" in
    -h|--help) usage; exit 0 ;;
    crc|checksum|forward|length_read|length_write|crc16|utf8|text_object) group=$1; shift ;;
    *) exec "${PYTHON:-python3}" -IB "$native/release/controls/replay.py" "$@" ;;
esac
image='' core='' kind=$group optimized=no
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --core)
            [ "$group" = crc ] && [ "$#" -ge 2 ] || bad
            shift; core=$1 ;;
        --core=*) [ "$group" = crc ] || bad; core=${1#*=} ;;
        --release)
            case "$group" in crc16|utf8|text_object) optimized=yes kind=$group-release ;; *) bad ;; esac ;;
        -*) bad ;;
        *) if [ -z "$image" ]; then image=$1
           elif [ -z "$core" ] && [ "$group" != crc ]; then core=$1
           else bad
           fi ;;
    esac
    shift
done
[ -n "$image" ] || bad
[ "$group" = crc ] || [ -n "$core" ] || bad
work=$(mktemp -d "${TMPDIR:-/tmp}/release-controls.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd "$work" && pwd -P)
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
control=${MAKOTO_CONTROLS:-$(literal_build release/controls)}
cp "$image" "$work/image"
if [ -n "$core" ]; then
    cp "$core" "$work/core"
    tables=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
    "$reader" ranges "$work/image" "$work/core" > "$work/ranges"
fi
if [ "$group" = crc ] || [ "$group" = checksum ]; then
    echo '["_mk_crc64_xz_copy"]' > "$work/keys"
    "$reader" code "$work/image" "$work/keys" > "$work/helper"
fi
if [ "$group" = crc ]; then
    if [ -n "$core" ]; then
        "$tables" select "$work/core" "$native/crc64_machine/wrapper.json" \
            "$work/ranges" "$work/image" > "$work/wrapper"
    else
        echo '["_mk_fn70"]' > "$work/symbol"
        "$reader" code "$work/image" "$work/symbol" > "$work/wrapper"
    fi
    "$control" linked-crc "$work/wrapper" "$work/helper" > "$work/Mutations.lean"
    cp "$release/CrcSpan.lean" "$work/"
    literal_lean "$work" CrcSpan plain
    literal_lean "$work" Mutations plain
    awk '/^theorem .*code\.set!/ {printf "%s%s",n++?", ":"Rejected changes to ",$2}
         END {print ""; if(n!=7) exit 1}' "$work/Mutations.lean"
    exit 0
fi

"$reader" index "$work/image" > "$work/index"
: > "$work/extra"
cases=$release/controls/word_cases.json
case "$group" in
    forward)
        cases=$release/controls/cases.json
        MAKOTO_IMAGE_READER=$reader MAKOTO_CORE_TABLES=$tables
        MAKOTO_CHECKED_CALLS=${MAKOTO_CHECKED_CALLS:-$(literal_build checked_calls)}
        MAKOTO_CHECKED_BUFFERS=${MAKOTO_CHECKED_BUFFERS:-$(literal_build checked_buffers)}
        MAKOTO_TEXT_OBJECT=${MAKOTO_TEXT_OBJECT:-$(literal_build text_object)}
        MAKOTO_WRITER_DOMAINS=${MAKOTO_WRITER_DOMAINS:-$(literal_build release/writer_domains)}
        export MAKOTO_IMAGE_READER MAKOTO_CORE_TABLES MAKOTO_CHECKED_CALLS MAKOTO_CHECKED_BUFFERS
        export MAKOTO_TEXT_OBJECT MAKOTO_WRITER_DOMAINS
        sh "$release/forward_domains.sh" --observe --image "$work/image" --core "$work/core" > "$work/original" ;;
    checksum)
        cases=$release/controls/cases.json
        trace=${MAKOTO_FRAME_TRACE:-$(literal_build frame_trace)}
        closed=${MAKOTO_FRAME_CLOSED:-$(literal_build frame_closed)}
        loans=${MAKOTO_CRC_LOANS:-$(literal_build release/crc_loans)}
        "$loans" layout "$work/index" "$work/ranges" "$work/helper" > "$work/layout"
        "$loans" inventory "$work/image" "$work/layout" "$work/core" > "$work/extra"
        reading=reader
        if jq -e 'any(.fns[]; .name.module=="frame" and .name.name=="inspect_header_bounded")' "$work/core" >/dev/null; then
            reading=stream
        fi ;;
    crc16)
        MAKOTO_CCITT_MACHINE=${MAKOTO_CCITT_MACHINE:-$(literal_build ccitt_machine)}
        export MAKOTO_CCITT_MACHINE
        "$reader" constants "$work/image" "$native/ccitt_machine/constants.json" > "$work/extra" ;;
    utf8)
        MAKOTO_UTF8_MACHINE=${MAKOTO_UTF8_MACHINE:-$(literal_build utf8_machine)}
        export MAKOTO_UTF8_MACHINE ;;
    length_read) lift=${MAKOTO_LENGTH_READ:-$(literal_build length_read)} ;;
    length_write)
        lift=${MAKOTO_LENGTH_WRITE:-$(literal_build length_write)}
        fields=${MAKOTO_FIELD_TRACE:-$(literal_build release/field_trace)}
        "$fields" widths > "$work/widths" ;;
    text_object)
        lift=${MAKOTO_TEXT_OBJECT:-$(literal_build text_object)}
        layout=linked
        if [ "$optimized" = yes ]; then layout=optimized; fi ;;
esac
"$control" context "$work/index" "$work/ranges" "$work/core" "$kind" "$work/extra" > "$work/context"

if [ "$group" = forward ]; then
    jq -cjs '.[0]+{sites:(.[1][0]|map([.caller,.callee,.pc]))}' \
        "$work/context" "$work/original" > "$work/bound"
    mv "$work/bound" "$work/context"
fi

word_observation() (
    file=$1
    case "$group" in
        crc16|utf8)
            set -- "$file" "$work/core"
            if [ "$optimized" = yes ]; then set -- "$@" --release; fi
            MAKOTO_IMAGE_READER=$reader MAKOTO_CORE_TABLES=$tables sh "$native/$group.sh" "$@"
            exit "$?" ;;
    esac
    "$reader" ranges "$file" "$work/core" > "$work/map" || exit 2
    "$tables" select "$work/core" "$native/$group/core.json" "$work/map" "$file" > "$work/functions" || exit 2
    case "$group" in
        length_read) "$lift" --cli "$work/functions" "$native/LengthRead.lean.inc" ;;
        length_write) "$lift" linked "$work/functions" "$work/widths" "$native/LengthWrite.lean.inc" ;;
        text_object)
            "$reader" index "$file" > "$work/text-index" || exit 2
            "$reader" linkage "$file" > "$work/links" || exit 2
            "$lift" bindings "$work/text-index" "$file" > "$work/bindings" || exit 2
            "$lift" "$layout" "$work/functions" "$work/links" "$work/bindings" "$native/TextObject.lean.inc" ;;
    esac
)

loan_observation() (
    file=$work/changed
    "$reader" index "$file" > "$work/changed-index" || exit 2
    "$reader" ranges "$file" "$work/core" > "$work/map" || exit 2
    "$reader" code "$file" "$work/keys" > "$work/callee" || exit 2
    case "$1" in
        crc64_xz)
            "$loans" layout "$work/changed-index" "$work/map" "$work/callee" > "$work/plan" || exit 2
            "$loans" inventory "$file" "$work/plan" "$work/core" ;;
        checksum_and_alignment)
            "$closed" observe "$file" "$work/core" "$work/changed-index" "$work/map" "$work/callee" ;;
        seal_frame|write_frame|open_frame)
            plan=writer
            if [ "$1" = open_frame ]; then plan=$reading; fi
            "$tables" select "$work/core" "$native/frame_trace/$plan.json" "$work/map" "$file" > "$work/functions" || exit 2
            "$trace" "$1" "$work/functions" "$work/callee" crc-probe > "$work/status" || exit 2
            if jq -e '.!=null' "$work/status" >/dev/null; then
                jq -er . "$work/status" >&2 || exit 2
                exit 1
            fi ;;
        *) exit 2 ;;
    esac
)

case "$group" in
    checksum|forward) ;;
    *) word_observation "$work/image" > "$work/positive" ;;
esac
jq -er --arg group "$kind" '.[$group] | to_entries[] | [.key,.value.caller] | @tsv' "$cases" > "$work/list"
: > "$work/results"
while read -r index caller; do
    jq -cj --argjson i "$index" '.+{index:$i}' "$work/context" > "$work/request"
    "$control" edit "$cases" "$work/request" "$work/image" > "$work/packet"
    head -n 1 "$work/packet" > "$work/site"
    tail -c "+$((1+$(wc -c < "$work/site")))" "$work/packet" > "$work/changed"
    if [ "$group" = length_write ] && [ "$index" = 18 ]; then
        # The equality case passes the sampled executions. Only the
        # universal arithmetic obligation must fail.
        word_observation "$work/changed" > "$work/candidate"
        sed '1d' "$work/candidate" > "$work/LengthWriteCandidate.lean"
        if literal_lean "$work" LengthWriteCandidate plain > "$work/diagnostic" 2>&1; then
            echo 'unexpected proof of the changed boundary' >&2
            exit 1
        fi
        grep -F 'omega could not prove' "$work/diagnostic" > "$work/error"
    else
        status=0
        if [ "$group" = checksum ]; then
            loan_observation "${caller#frame::}" >/dev/null 2> "$work/error" || status=$?
        elif [ "$group" = forward ]; then
            sh "$release/forward_domains.sh" --observe --image "$work/changed" --core "$work/core" \
                >/dev/null 2> "$work/error" || status=$?
        else
            word_observation "$work/changed" >/dev/null 2> "$work/error" || status=$?
        fi
        if [ "$status" != 1 ] || [ ! -s "$work/error" ]; then
            echo "expected a checker refusal for $kind edit $index, got exit $status" >&2
            cat "$work/error" >&2
            exit 1
        fi
    fi
    jq -c --rawfile reason "$work/error" '.+{error:($reason|rtrimstr("\n"))}' "$work/site" >> "$work/results"
done < "$work/list"
jq -cs --arg group "$kind" '{group:$group,results:.}' "$work/results" > "$work/observed"
if [ "$group" = checksum ] || [ "$group" = forward ]; then
    "$control" judge "$cases" "$work/observed" > "$work/report"
    jq . "$work/report"
else
    "$control" word-report "$cases" "$work/observed"
    printf '%s mutations rejected.\n' "$(jq '.results | length' "$work/observed")"
fi
