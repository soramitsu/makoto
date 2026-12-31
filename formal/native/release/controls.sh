#!/bin/sh
# Each control starts with the original linked image. Let the same
# independent interpreter used on the original observe the changed words.
set -eu
native=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
usage() {
    echo 'usage: controls.sh crc IMAGE [--core CORE]'
    echo '       controls.sh checksum|forward|length_read|length_write|container|memory IMAGE CORE'
    echo '       controls.sh crc16|utf8|text_object IMAGE CORE [--release]'
    echo '       controls.sh frame|progress IMAGE CORE OUT'
    echo '       controls.sh scalar --image IMAGE --core CORE'
}
bad() { usage >&2; exit 2; }
case "${1:-}" in
    -h|--help) usage; exit 0 ;;
    crc|checksum|forward|container|memory|frame|progress|scalar|length_read|length_write|crc16|utf8|text_object) group=$1; shift ;;
    *) bad ;;
esac
dest='' image='' core='' kind=$group optimized=no
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --image)
            [ "$group" = scalar ] && [ "$#" -ge 2 ] || bad
            shift; image=$1 ;;
        --image=*) [ "$group" = scalar ] || bad; image=${1#*=} ;;
        --core)
            case "$group" in crc|scalar) ;; *) bad ;; esac
            [ "$#" -ge 2 ] || bad
            shift; core=$1 ;;
        --core=*) case "$group" in crc|scalar) ;; *) bad ;; esac; core=${1#*=} ;;
        --release)
            case "$group" in crc16|utf8|text_object) optimized=yes kind=$group-release ;; *) bad ;; esac ;;
        -*) bad ;;
        *) if [ "$group" = scalar ]; then bad
           elif [ -z "$image" ]; then image=$1
           elif [ -z "$core" ] && [ "$group" != crc ]; then core=$1
           elif [ -z "$dest" ]; then dest=$1
           else bad
           fi ;;
    esac
    shift
done
[ -n "$image" ] || bad
[ "$group" = crc ] || [ -n "$core" ] || bad
case "$group" in
    frame|progress) [ -n "$dest" ] || bad ;;
    *) [ -z "$dest" ] || bad ;;
esac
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
    frame|progress|scalar)
        cases=$release/controls/cases.json
        MAKOTO_CORE_OBSERVER=${MAKOTO_CORE_OBSERVER:-$(literal_build core_observer)}
        export MAKOTO_CORE_OBSERVER
        if [ "$group" != scalar ]; then
            mkdir -p "$dest"
            dest=$(CDPATH='' cd "$dest" && pwd -P)
            if [ "$group" = frame ]; then
                projection=${MAKOTO_TERM_PROJECTION:-$(literal_build release/term_projection)}
            else
                claims=${MAKOTO_SLOT_CLAIMS:-$(literal_build release/slot_claims)}
            fi
        fi ;;
    container|memory)
        cases=$release/controls/cases.json
        "$reader" linkage "$work/image" > "$work/extra"
        spans=${MAKOTO_SPAN_PATHS:-$(literal_build release/span_paths)}
        if [ "$group" = container ]; then
            writing=${MAKOTO_PREFIX_WRITERS:-$(literal_build release/prefix_writers)}
            prefixes=${MAKOTO_PREFIX_PATHS:-$(literal_build release/prefix_paths)}
            reading=${MAKOTO_READER_CALLS:-$(literal_build release/reader_calls)}
            arrays=${MAKOTO_ARRAY_PLANS:-$(literal_build release/array_plans)}
        else
            fields=${MAKOTO_FIELD_PATHS:-$(literal_build release/field_paths)}
            trace=${MAKOTO_FIELD_TRACE:-$(literal_build release/field_trace)}
            copying=${MAKOTO_TEXT_COPY:-$(literal_build text_copy)}
            paths=${MAKOTO_COPY_PATHS:-$(literal_build release/copy_paths)}
            wrappers=${MAKOTO_SHA_WRAPPERS:-$(literal_build sha_wrappers)}
            "$fields" cases > "$work/field-cases"
            "$trace" widths > /dev/null
            test -r "$release/field_paths/partition.lean.inc"
        fi ;;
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

# Only a diagnostic from the independent lift or Lean counts as a
# rejection. Mark any failure while arranging its inputs as a driver error.
domain_plan() (
    "$control" observe "$cases" "$work/request" "$1" > "$work/plan" || exit 2
    head -n 1 "$work/plan" > "$work/header" || exit 2
    tail -c "+$((1+$(wc -c < "$work/header")))" "$work/plan" > "$work/body" || exit 2
)

domain_observation() (
    file=$1
    domain_plan "$file" || exit 2
    tool=$(jq -er '.tool' "$work/header") || exit 2
    jq -cj '.args' "$work/header" > "$work/args" || exit 2
    case "$tool" in
        put-prefix) "$writing" control "$work/args" ;;
        get-prefix) "$prefixes" container "$work/body" "$release/prefix_paths/bounds.lean.inc" ;;
        read-array) "$arrays" read "$work/body" ;;
        write-array) "$arrays" write "$work/body" ;;
        reader) "$reading" control "$work/args" "$work/body" ;;
        tail-text|tail-span) "$spans" "$tool" "$work/args" ;;
        field)
            "$trace" observe "$work/args" "$work/body" "$work/field-cases" > "$work/observation" || exit "$?"
            jq -ecj '.guards' "$work/observation" > "$work/guards" || exit 2
            "$fields" guards "$work/guards" ;;
        copy) "$copying" positive "$work/args" "$work/body" ;;
        bulk)
            "$paths" bulk "$work/args" "$work/body" > "$work/observation" || exit "$?"
            cat "$release/memory_domains.lean.inc" > "$work/IncorrectMemoryDomain.lean" || exit 2
            printf '\n' >> "$work/IncorrectMemoryDomain.lean" || exit 2
            jq -er '.[0]' "$work/observation" >> "$work/IncorrectMemoryDomain.lean" || exit 2
            cd "$formal" || exit 2
            lean "$work/IncorrectMemoryDomain.lean" >&2 ;;
        clear) "$paths" clear "$work/args" "$work/body" ;;
        finalize)
            "$reader" index "$file" > "$work/changed-index" || exit 2
            jq -ecj '{imports}' "$work/extra" > "$work/links" || exit 2
            jq -ecj 'del(.padding)' "$work/args" > "$work/wrapper" || exit 2
            "$wrappers" final-zero "$file" "$work/changed-index" "$work/links" "$work/wrapper" \
                "$work/body" > "$work/calls" || exit "$?"
            jq -cjs '[.[0].width,.[0].padding,.[1]]' "$work/args" "$work/calls" > "$work/zeros" || exit 2
            "$paths" finalize "$work/zeros" ;;
        *) exit 2 ;;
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

# Keep symbolic execution independent of the case tables. Only the native
# readers choose projections and bind expected outcomes to the edited site.
witness_pair() {
    fid=$(jq -er .fid "$work/site")
    MAKOTO_IMAGE_READER=$reader sh "$native/core_observe.sh" code "$group" \
        "$work/core" "$work/image" "$work/changed" "$fid" > "$work/sides"
    jq -cjs --arg group "$group" '.[0]+{group:$group,sides:.[1]}' "$work/site" "$work/sides" > "$work/witness"
    if [ "$group" = scalar ]; then
        "$control" scalar "$cases" "$work/witness" > "$work/ScalarWitness$fid.lean"
        literal_lean "$work" "ScalarWitness$fid" plain
        printf 'Rejected %s mutation\n' "${caller#payload::}"
        return
    fi
    "$control" pair "$cases" "$work/witness" > "$work/input"
    if [ "$group" = frame ]; then
        for side in original changed; do
            jq -Secj --arg side "$side" '.[$side]' "$work/input" > "$work/trace"
            "$projection" primitive "$work/trace" > "$work/$side.lean"
        done
        jq -cn --rawfile a "$work/original.lean" --rawfile b "$work/changed.lean" '[$a,$b]' >> "$work/pairs"
        cat "$work/site" >> "$work/sites"
    else
        for job in original too-small self-branch; do
            file=$work/image
            if [ "$job" = self-branch ]; then file=$work/changed; fi
            domain_plan "$file"
            jq -Secj --arg job "$job" '.[$job]' "$work/input" > "$work/sample"
            "$claims" --finish "$work/sample" "$work/body" > "$work/output"
            mkdir -p "$dest/$job"
            jq -erj '.[0]' "$work/output" > "$dest/$job/ProgressWitness.lean"
            literal_lean "$dest/$job" ProgressWitness plain
        done
        echo 'Two-byte store accepted on the original and rejected on the one-instruction budget and self-branch'
    fi
}

frame_result() {
    module=FramePrimitiveMutations
    jq -cs '{group:"frame",pairs:.}' "$work/pairs" > "$work/frame"
    "$control" frame "$cases" "$work/frame" > "$dest/$module.lean"
    (
        cd "$formal"
        export LEAN_PATH="$dest:$formal/.lake/build/lib/lean"
        log=$dest/$module-axioms.log
        lean -j1 -DwarningAsError=true -R "$dest" -o "$dest/$module.olean" "$dest/$module.lean" > "$log" ||
            { cat "$log" >&2; exit 1; }
        if grep -E 'sorryAx|Lean.ofReduceBool' "$log" >&2; then
            echo 'unexpected native/sorry axiom' >&2
            exit 1
        fi
        leanchecker "$module"
    )
    jq -cs . "$work/sites" > "$work/records"
    "$control" receipt "$cases" "$work/records" "$work/image" "$work/core" "$dest/$module.lean" > "$work/public"
    temp=$(mktemp "$dest/.mutations.XXXXXXXX")
    sed '1d' "$work/public" > "$temp" && mv "$temp" "$dest/mutations.json" || { rm -f "$temp"; exit 1; }
    head -n 1 "$work/public"
}

case "$group" in
    checksum|forward|container|memory|frame|scalar|progress) ;;
    *) word_observation "$work/image" > "$work/positive" ;;
esac
jq -er --arg group "$kind" '.[$group] | to_entries[] | [.key,.value.caller] | @tsv' "$cases" > "$work/list"
: > "$work/results"
while read -r index caller; do
    jq -cj --argjson i "$index" '.+{index:$i}' "$work/context" > "$work/request"
    "$control" edit "$cases" "$work/request" "$work/image" > "$work/packet"
    head -n 1 "$work/packet" > "$work/site"
    tail -c "+$((1+$(wc -c < "$work/site")))" "$work/packet" > "$work/changed"
    case "$group" in
        frame|scalar|progress) witness_pair; continue ;;
    esac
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
        if [ "$group" = container ] || [ "$group" = memory ]; then
            if [ "$group" = container ]; then domain_observation "$work/image" >/dev/null; fi
            domain_observation "$work/changed" >/dev/null 2> "$work/error" || status=$?
        elif [ "$group" = checksum ]; then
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
case "$group" in
    frame) frame_result; exit 0 ;;
    scalar|progress) exit 0 ;;
esac
jq -cs --arg group "$kind" '{group:$group,results:.}' "$work/results" > "$work/observed"
if [ "$group" = container ]; then
    "$control" judge "$cases" "$work/observed" > "$work/report"
    jq -r '"Rejected " + join(", ")' "$work/report"
elif [ "$group" = checksum ] || [ "$group" = forward ] || [ "$group" = memory ]; then
    "$control" judge "$cases" "$work/observed" > "$work/report"
    jq . "$work/report"
else
    "$control" word-report "$cases" "$work/observed"
    printf '%s mutations rejected.\n' "$(jq '.results | length' "$work/observed")"
fi
