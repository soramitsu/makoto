#!/usr/bin/env bash
# Build fresh C observers for the reviewed store and run the native replay,
# source, mutation and proof-projection tools on their original streams.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
usage() {
    cat <<'EOF'
usage: bash arena_capture.sh --history DIR [--sanitize]
    [--plain | --origins | --transfer | --headers [--readback] | --audit]
    [--stage-local NEW_DIR | --stage-models DIR | --stage-proofs DIR]

The default checks all 36 shared arena prefixes. --audit checks an
exported ledger, allocation origins, direct reads and joint observations.
Use --plain with --stage-proofs for the untagged search modules.
EOF
}
invalid() { usage >&2; exit 2; }
history= mode= stage= target=
sanitize=0 readback=0
while (( $# )); do
    case $1 in
        --history) [[ $# -ge 2 && -d $2 ]] || invalid
            history=$(cd "$2" && pwd -P)
            shift ;;
        --sanitize) sanitize=1 ;;
        --readback) readback=1 ;;
        --plain|--origins|--transfer|--headers|--audit)
            [[ ! $mode ]] || invalid
            mode=$1 ;;
        --stage-local|--stage-models|--stage-proofs|--export-heaps)
            [[ $# -ge 2 && ! $stage ]] || invalid
            stage=$1 target=$2
            shift ;;
        -h|--help) usage; exit 0 ;;
        *) invalid ;;
    esac
    shift
done
[[ $history ]] || invalid
case $stage in
    --stage-local)
        [[ ( ! $mode || $mode == --headers ) && $sanitize == 0 && $readback == 0 && $target ]] || invalid
        [[ ! -e $target && ! -L $target ]] || exit 1 ;;
    --stage-models) [[ ! $mode && $sanitize == 0 && $readback == 0 ]] || invalid ;;
    --stage-proofs)
        [[ ! $mode || $mode == --headers || $mode == --plain ]] || invalid
        if [[ $mode != --plain ]]; then readback=1; fi ;;
    --export-heaps)
        [[ ! $mode && $readback == 0 && ! -e $history/arena.json && ! -L $history/arena.json ]] || invalid ;;
    *) [[ $readback == 0 || $mode == --headers ]] || invalid ;;
esac
if [[ $stage && $stage != --stage-local ]]; then
    [[ -d $target ]] || invalid
    target=$(cd "$target" && pwd -P)
fi

work=$(mktemp -d "${TMPDIR:-/tmp}/arena-capture.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
. "$here/arena_inputs/observe.sh"
. "$here/arena_inputs/headers.sh"
capture_tools

publish() {
    local f
    for f in "$work/out/"*; do
        if [[ -e "$target/${f##*/}" || -L "$target/${f##*/}" ]]; then
            echo "Refusing to overwrite $target/${f##*/}" >&2
            exit 1
        fi
    done
    for f in "$work/out/"*; do
        (set -C; cat "$f" > "$target/${f##*/}")
    done
}
case $stage in
    --stage-local)
        header_tools
        stage_local "$work/out"
        mkdir "$target"
        publish ;;
    --stage-models)
        header_tools
        sample_tools
        build_capture_tool assignment_cases ASSIGNMENT_CASES
        build_capture_tool descriptor_scopes DESCRIPTOR_SCOPES
        build_capture_tool descriptor_paths DESCRIPTOR_PATHS
        build_capture_tool provenance_tags PROVENANCE_TAGS
        build_capture_tool caller_lookup CALLER_LOOKUP
        build_capture_tool branch_variants BRANCH_VARIANTS
        mkdir "$work/out"
        stage_models "$work/out"
        publish ;;
    --stage-proofs)
        mkdir "$work/out"
        if [[ $mode == --plain ]]; then
            build_capture_tool plain_search PLAIN_SEARCH
            capture_plain
            cp "$work/plain.json" "$work/out/"
        else
            branch_tools
            capture_headers
            lookup_variants
            predicate_variant
            stage_proofs "$work/out"
        fi
        publish ;;
    --export-heaps)
        build_capture_tool capture_proofs CAPTURE_PROOFS
        build_capture_tool provenance_tags PROVENANCE_TAGS
        capture_arena
        "$CAPTURE_PROOFS" --export "$work/ledger" > "$work/arena.json"
        check_origins "$work/arena.json"
        mkdir "$work/out"
        cp "$work/heaps" "$work/out/arena.json"
        publish
        (set -C; cat "$work/arena.json" > "$history/arena.json") ;;
    *)
        case $mode in
            --audit)
                build_capture_tool capture_proofs CAPTURE_PROOFS
                build_capture_tool provenance_tags PROVENANCE_TAGS
                branch_tools
                capture_arena
                "$CAPTURE_PROOFS" --compare "$work/ledger" "$history/arena.json"
                check_origins "$history/arena.json"
                capture_plain
                capture_headers ;;
            --headers) branch_tools; capture_headers ;;
            --plain) build_capture_tool plain_search PLAIN_SEARCH; capture_plain ;;
            --transfer)
                build_capture_tool plain_search PLAIN_SEARCH
                build_capture_tool transfer_records TRANSFER_RECORDS
                build_capture_tool transfer_events TRANSFER_EVENTS
                capture_transfers ;;
            --origins) build_capture_tool provenance_tags PROVENANCE_TAGS; check_origins "$history/arena.json" ;;
            *) capture_arena ;;
        esac ;;
esac
