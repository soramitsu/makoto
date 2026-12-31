#!/usr/bin/env bash
# Check the archived allocation report, or run the bounded caller and its
# allocation observer again against the pinned kernel object.
source "$(dirname "$0")/projection_probe.sh"

allocation() {
    projection_sources allocation
    BOUNDARY_WORDS=${BOUNDARY_WORDS:-$(build_reader boundary_words)}
    "$PROJECTION_INPUTS" report allocation "$work/hashes" "$work/tools" >"$work/metadata"
    "$BOUNDARY_WORDS" report "$work/metadata" >"$work/allocation.json"
    if [[ $mode != expected ]]; then
        measured_compile "$work/original" observe --observe
        "$BOUNDARY_WORDS" inputs >"$work/stdin"
        "$work/original/observe" allocations "$work/stdin" >"$work/stdout"
        "$BOUNDARY_WORDS" verify "$work/stdout" >/dev/null
    fi
}

boundary() {
    local cases
    projection_sources boundary
    measured_compile "$work/original" project
    cases=$("$work/original/project" projection headroom)
    [[ $cases == '52428800 column bytes [27, 56, 72, 80, 6, 15, 0, 6]' ]] ||
        { echo 'different projection cases' >&2; return 1; }
    [[ $("$work/original/project" fault) == '5 3 8 5' ]] || { echo 'different refusal' >&2; return 1; }
    echo 'Checked prefixes and retries'
    "$work/original/project" columns >"$work/columns"
    "$CAPTURE_ROWS" check-chunks "$work/columns" >"$work/chunks"
    "$PROJECTION_INPUTS" report boundary "$work/hashes" "$work/tools" "$work/chunks" >"$work/observation.json"
    echo 'Compared every live column byte'
    fresh_record "$work/observation.json" "$work/columns" "$work/original/kernel.o" >"$work/observation.record"
}

run=
mode=
dest=
while (( $# )); do
    case $1 in
        --run=*|--output=*) set -- "${1%%=*}" "${1#*=}" "${@:2}"; continue ;;
        --run) [[ $# -ge 2 && ! $run ]] || exit 2; run=$2; shift ;;
        --output) [[ $# -ge 2 && ! $mode && $2 ]] || exit 2; mode=output; dest=$2; shift ;;
        --allocation|--expected) [[ ! $mode ]] || exit 2; mode=${1#--} ;;
        -h|--help) echo 'usage: bash boundary_probe.sh --run DIR (--output NEW_DIR | --allocation)'; exit ;;
        *) exit 2 ;;
    esac
    shift
done
[[ $run && $mode ]] || exit 2
[[ ! $dest || ( ! -e $dest && ! -L $dest ) ]] || { echo 'use a new observation directory' >&2; exit 1; }
projection_init
if [[ $dest ]]; then boundary; fi
allocation
if [[ $dest ]]; then
    mkdir -- "$dest"
    cp "$work/observation.record" "$dest/observation.json"
    fresh_record "$work/allocation.json" "$work/stdout" "$work/original/kernel.o" >"$dest/allocation.json"
    "$PROJECTION_INPUTS" summary allocation "$work/allocation.json"
else
    cat "$work/allocation.json"
fi
