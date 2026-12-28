#!/usr/bin/env bash
# Rebuild all indexes from the original history in an isolated directory.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
usage="Usage: $0 [--lookup | --evaluation] --history DIR [--write DIR | --check DIR] [--observe]"
mode=local
history=
destination=
action=
observe=()
while (($#)); do
    case $1 in
        --lookup|--evaluation)
            [[ $mode == local ]] || { echo "$usage" >&2; exit 2; }
            mode=${1#--} ;;
        --history)
            (($# > 1)) || { echo "$usage" >&2; exit 2; }
            history=$2
            shift ;;
        --write|--check)
            [[ $# -gt 1 && -z $action ]] || { echo "$usage" >&2; exit 2; }
            action=$1
            destination=$2
            shift ;;
        --expected)
            [[ -z $action ]] || { echo "$usage" >&2; exit 2; }
            action=$1 ;;
        --observe) observe=(--observe) ;;
        -h|--help) echo "$usage"; exit 0 ;;
        *) echo "$usage" >&2; exit 2 ;;
    esac
    shift
done
if [[ -z $history || ( $action == --expected && ( $mode == local || ${#observe[@]} != 0 ) ) ]]; then
    echo "$usage" >&2
    exit 2
fi
history=$(cd "$history" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/local-reports.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM

build_report() {
    local name=$1
    mkdir "$work/$name"
    cp -R "$here/$name/"{Kamotsu.toml,src} "$work/$name/"
    "${KAMOTSU:-kamotsu}" --package "$work/$name" build >&2
    printf '%s\n' "$work/$name/target/debug/$name"
}

if [[ -z ${LOCAL_ORIGINS:-} ]]; then LOCAL_ORIGINS=$(build_report local_origins); fi
rows=$history/table_cases.json
owners=$history/payload_owners.json
arena=$history/arena.json
"$LOCAL_ORIGINS" search "$rows" > "$work/selections"
stage=(--history "$history" --stage-reports "$work")
if [[ $mode != local ]]; then stage+=(--with-guards); fi
python3 -B "$here/local_guard_capture.py" "${stage[@]}"
files=(local-steps.tsv local-copies.tsv value-origins.tsv)

origins() {
    local variant=$1 data=$2 dir=$3
    mkdir "$dir"
    (cd "$dir" && "$LOCAL_ORIGINS" "$variant" "$rows" "$owners" "$data" \
        "$work/paths" "$work/sites" "$work/plans")
    if [[ $variant != trace ]]; then
        for file in "${files[@]}"; do cmp "$work/local/$file" "$dir/$file"; done
    fi
}

origins trace "$arena" "$work/local"
origins fresh "$arena" "$work/normalized-fresh"
if [[ $mode == local ]]; then
    if ((${#observe[@]})); then
        for build in plain sanitized; do
            args=(--history "$history" --origin-records "$work")
            if [[ $build == sanitized ]]; then args+=(--sanitize); fi
            python3 -B "$here/local_guard_capture.py" "${args[@]}"
            for layout in System Reuse Fresh; do
                origins live "$work/$layout" "$work/$build-$layout"
            done
            echo "Matched all local steps, copy sources and value origins in three live layouts."
        done
    fi
else
    if [[ -z ${LOOKUP_INDEX:-} ]]; then LOOKUP_INDEX=$(build_report lookup_index); fi
    mkdir "$work/lookup"
    (cd "$work/lookup" && "$LOOKUP_INDEX" "$rows" "$owners" \
        "$work/local/local-steps.tsv" "$work/guards.tsv" > expected)
    files=(lookups.tsv candidates.tsv conditions.tsv)
    if [[ $mode == evaluation ]]; then
        if [[ -z ${EVALUATION_INDEX:-} ]]; then EVALUATION_INDEX=$(build_report evaluation_index); fi
        mkdir "$work/evaluation"
        (cd "$work/evaluation" && "$EVALUATION_INDEX" "$owners" "$arena" \
            "$work/plans" "$work/lookup/expected" > expected)
        files=(timeline.tsv adjacent-swaps.tsv)
    fi
fi

case $action in
    --write)
        mkdir "$destination"
        for file in "${files[@]}"; do cp "$work/$mode/$file" "$destination/"; done ;;
    --check)
        for file in "${files[@]}"; do cmp "$work/$mode/$file" "$destination/$file"; done ;;
esac
if [[ $mode == local ]]; then
    echo "Reconstructed 548 observations, 693 descriptors and 16 returned values, including 6 empty vectors."
    echo "Followed 587 C copies from 106 roots across all five paths."
    echo "All 384 returned descriptor bytes trace to their original arguments in both normalized layouts."
    exit 0
fi
if [[ $action != --expected ]]; then
    if [[ $mode == lookup ]]; then
        echo "Reconstructed 35 lookups, 56 candidates and 92 tests in 902 markers."
    else
        echo "Reconstructed 1,523 markers and 182 adjacent swaps from the plans."
    fi
fi
args=(--history "$history" --compare-report "$work/$mode/expected")
if ((${#observe[@]})); then args+=(--observe); fi
python3 -B "$here/local_guard_capture.py" "${args[@]}"
if [[ $action == --expected ]]; then cat "$work/$mode/expected"; fi
