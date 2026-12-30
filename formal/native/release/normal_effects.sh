#!/bin/sh
# Rebuild each effect group and publish its receipt after replay.
set -eu
usage() {
    echo 'usage: normal_effects.sh IMAGE CORE DEFINITIONS OUT [--witnesses DIR] [--replay REPORT]'
    echo '       normal_effects.sh --release-observers WORK [--replay REPORT] [--replay-scalar FILE] [--replay-encoder FILE]'
    echo '       normal_effects.sh adapter IMAGE OUT'
    echo '       normal_effects.sh {sha,crc16,text,literals} IMAGE CORE OUT'
    echo '       normal_effects.sh closed IMAGE CORE OUT AVAILABLE'
    echo '       normal_effects.sh frames IMAGE CORE [DEFINITIONS] OUT'
}
case ${1-} in
    -h|--help) usage; exit 0 ;;
    adapter) [ "$#" = 3 ] || { usage >&2; exit 2; }; out=$3 ;;
    frames)
        case $# in
            4) out=$4 ;;
            5) out=$5 ;;
            *) usage >&2; exit 2 ;;
        esac ;;
    closed) [ "$#" = 5 ] || { usage >&2; exit 2; }; out=$4 ;;
    sha|crc16|text|literals) [ "$#" = 4 ] || { usage >&2; exit 2; }; out=$4 ;;
    *) exec bash "$(dirname "$0")/effect_groups/collect.sh" "$@" ;;
esac
native=$(CDPATH='' cd -- "$(dirname "$0")/.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/normal-effects.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd "$work" && pwd -P)
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
checker=${MAKOTO_EFFECT_GROUPS:-$(literal_build release/effect_groups)}
MAKOTO_IMAGE_READER=${MAKOTO_IMAGE_READER:-$(literal_build image)}
export MAKOTO_IMAGE_READER
cp "$2" "$work/image"
mkdir "$work/proofs"
if [ "$1" = adapter ]; then
    printf '["_norito_generated_main"]' >"$work/entry"
    "$MAKOTO_IMAGE_READER" code "$work/image" "$work/entry" >"$work/code"
    "$checker" adapter-image "$work/code" "$release/progress.lean.inc" \
        "$release/normal_effects.lean.inc" >"$work/adapter"
    input=$work/proofs/NativeUnitAdapter.lean
    jq -ejr '.[0]' "$work/adapter" >"$input"
    sh "$release/guard_observer/compile.sh" "$input" "$work/proofs" \
        "$work/proofs:$formal/.lake/build/lib/lean" >&2
    "$checker" adapter-report "$work/adapter" "$input" >"$work/result"
elif [ "$1" = crc16 ]; then
    ccitt_prepare "$2" "$3"
    "$machine" release "$work/selection" "$work/table" >"$work/observed"
    "$checker" crc16 "$work/observed" >"$work/result"
elif [ "$1" = text ]; then
    cp "$3" "$work/core"
    sh "$native/utf8_core.sh" "$work/core" --output "$work/proofs/utf8-source" >&2
    sh "$native/utf8.sh" "$work/image" "$work/core" --release >"$work/utf8"
    copy() {
        folder=$1
        shift
        sh "$native/text_copy.sh" --image "$work/image" --core "$work/core" --output "$work/proofs/$folder" \
            "$@" >"$work/$folder"
    }
    copy text-copy
    copy payload-copy --payload
    sh "$native/text_object.sh" "$work/image" "$work/core" --release --json \
        --output "$work/proofs/text-object" >"$work/object"
    {
        printf '{"utf8":'; cat "$work/utf8"
        printf ',"copies":['; cat "$work/text-copy"; printf ','; cat "$work/payload-copy"
        printf '],"object":'; cat "$work/object"; printf '}'
    } >"$work/request"
    "$checker" text "$work/request" >"$work/result"
elif [ "$1" = literals ] || [ "$1" = closed ]; then
    cp "$3" "$work/core"
    if [ "$1" = literals ]; then
        mode=literals
        MAKOTO_LITERAL_MACHINE=${MAKOTO_LITERAL_MACHINE:-$(literal_build release/literal_machine)}
        MAKOTO_FRAME_OBLIGATIONS=${MAKOTO_FRAME_OBLIGATIONS:-$(literal_build frame_obligations)}
        export MAKOTO_LITERAL_MACHINE MAKOTO_FRAME_OBLIGATIONS
        for op in parse format cache; do
            folder=public/$op
            if [ "$op" = cache ]; then folder=cache; fi
            sh "$native/literal_io.sh" "$work/image" "$work/core" --entry "$op" \
                --output "$work/proofs/$folder" >"$work/$op"
        done
        "$checker" test-names "$work/core" >"$work/tests"
        "$checker" fixtures "$work/tests" >"$work/names"
        jq -ces 'map(.name) + ["literal::prefix_crc"]' "$work/parse" "$work/format" >"$work/available"
    else
        mode=units
        cp "$5" "$work/available"
        "${PYTHON:-python3}" -IB "$native/core_closed.py" --effect-catalog >"$work/tests"
        "$checker" units "$work/tests" >"$work/names"
    fi
    "${PYTHON:-python3}" -IB "$native/core_closed.py" --observe-effects "$mode" \
        "$work/image" "$work/core" "$work/names" "$work/available" "$work/proofs" "$work/observed" >&2
    if [ "$mode" = literals ]; then
        {
            printf '{"public":['; cat "$work/parse"; printf ','; cat "$work/format"
            printf '],"helper":'; cat "$work/cache"
            printf ',"fixtures":'; cat "$work/names"
            printf ',"observed":'; cat "$work/observed"; printf '}'
        } >"$work/request"
        "$checker" literal-report "$work/request" >"$work/result"
    else
        cp "$work/observed" "$work/result"
    fi
elif [ "$1" = frames ]; then
    # The source bridge checks the exact original Core bytes. Instruction
    # observers use the same canonical rendering as in-memory suite inputs.
    cp "$3" "$work/received"
    suite=${MAKOTO_STRING_EVIDENCE:-$(literal_build release/string_evidence)}
    "$suite" canonical "$work/received" >"$work/core"
    mode=$("$checker" frame-mode "$work/core")
    if [ "$mode" = streaming ]; then
        [ "$#" = 5 ] || { echo 'streaming source bridge needs the exact release inputs' >&2; exit 2; }
        cp "$4" "$work/definitions"
    fi
    MAKOTO_CORE_TABLES=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
    MAKOTO_FRAME_OBLIGATIONS=${MAKOTO_FRAME_OBLIGATIONS:-$(literal_build frame_obligations)}
    MAKOTO_FRAME_TRACE=${MAKOTO_FRAME_TRACE:-$(literal_build frame_trace)}
    export MAKOTO_CORE_TABLES MAKOTO_FRAME_OBLIGATIONS MAKOTO_FRAME_TRACE
    observe() {
        sh "$native/frame_trace.sh" "$work/image" "$work/core" --entry "$1" \
            --output "$work/proofs/$2" >>"$work/entries"
    }
    observe write_header header
    observe seal_frame write/seal_frame
    observe write_frame write/write_frame
    if [ "$mode" = basic ]; then observe inspect_header read/inspect_header; fi
    observe open_frame read/open_frame
    sh "$native/frame_closed.sh" "$work/image" "$work/core" \
        --output "$work/proofs/closed" >"$work/closed"
    jq -cs '.[0:-1]+.[-1]' "$work/entries" "$work/closed" >"$work/rows"
    : >"$work/streaming"
    : >"$work/index"
    if [ "$mode" = streaming ]; then
        MAKOTO_STREAMING_CRC=${MAKOTO_STREAMING_CRC:-$(literal_build release/streaming_crc)}
        MAKOTO_FRAME_CHECKS=${MAKOTO_FRAME_CHECKS:-$(literal_build release/frame_checks)}
        export MAKOTO_STREAMING_CRC MAKOTO_FRAME_CHECKS
        "$MAKOTO_IMAGE_READER" index "$work/image" >"$work/index"
        sh "$release/control_bounds.sh" --image "$work/image" --core "$work/core" \
            --out "$work/proofs/bounds" --mode bounds >&2
        sh "$release/link_slot_memory_header.sh" "$work/image" "$work/core" \
            "$work/proofs/bounded" --streaming "$work/proofs/bounds" >&2
        sh "$release/streaming_range_contract.sh" --image "$work/image" --core "$work/core" \
            --out "$work/proofs/range" --range-only >&2
        sh "$release/streaming_range_contract.sh" --image "$work/image" --core "$work/received" \
            --out "$work/proofs/range-source" --native "$work/proofs/range" --defs "$work/definitions" >&2
        jq -cs . "$work/proofs/bounded/streaming-header.json" \
            "$work/proofs/range/streaming-range.json" "$work/proofs/range-source/source-bridge.json" \
            >"$work/streaming"
    fi
    "$checker" frame-report "$work/core" "$work/rows" "$work/streaming" "$work/index" >"$work/result"
else
    cp "$3" "$work/core"
    MAKOTO_CORE_TABLES=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
    MAKOTO_INITIAL_EFFECTS=${MAKOTO_INITIAL_EFFECTS:-$(literal_build initial_effects)}
    MAKOTO_SHA_WRAPPERS=${MAKOTO_SHA_WRAPPERS:-$(literal_build sha_wrappers)}
    export MAKOTO_CORE_TABLES MAKOTO_INITIAL_EFFECTS MAKOTO_SHA_WRAPPERS
    # Admit each prerequisite before passing any names to the closed tests.
    lift() {
        module=$1
        folder=$2
        shift 2
        sh "$native/$module/check.sh" "$@" "$work/image" "$work/core" \
            "$work/proofs/$folder" >>"$work/batches"
        jq -cs add "$work/batches" >"$work/rows"
        "$checker" sha-prefix "$work/rows" >"$work/available"
    }
    lift padding_effects sha-padding
    lift initial_effects sha-initial
    lift compression sha-compress
    lift update_effects sha-update
    lift sha_wrappers sha-final
    lift sha_wrappers sha-digest --digest
    sh "$native/sha_wrappers/check.sh" --tests "$work/image" "$work/core" \
        "$work/available" "$work/proofs/sha-tests" >>"$work/batches"
    jq -cs add "$work/batches" >"$work/rows"
    "$checker" sha-all "$work/rows" "$work/core" >"$work/result"
fi
mkdir -p -- "$out"
cp -R "$work/proofs/." "$out/"
cat "$work/result"
