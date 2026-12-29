#!/usr/bin/env bash
# Rebuild the bounded projection and the allocation observer independently.
source "$(dirname "$0")/projection_probe.sh"

allocation() {
    projection_sources allocation
    BOUNDARY_WORDS=${BOUNDARY_WORDS:-$(build_reader boundary_words)}
    "$PROJECTION_INPUTS" report allocation "$work/hashes" "$work/tools" >"$work/metadata"
    "$BOUNDARY_WORDS" report "$work/metadata" >"$work/allocation.json"
    if [[ $mode != expected ]]; then
        measured_compile "$work/allocation" projection_run.rs project -D warnings
        "$BOUNDARY_WORDS" inputs >"$work/stdin"
        "$work/allocation/project" <"$work/stdin" >"$work/stdout"
        "$BOUNDARY_WORDS" verify "$work/stdout" >/dev/null
    fi
}

boundary() {
    local dir=$work/boundary
    projection_sources boundary
    measured_compile "$dir" projection_run.rs project -D warnings
    "$dir/project" check >"$work/cases"
    "$PROJECTION_INPUTS" cases "$work/cases" >/dev/null
    "$PROJECTION_INPUTS" reserve "$dir" "$here/projection_inputs" >/dev/null
    (cd "$dir"; rustc --edition=2021 -C link-arg=kernel.o failure.rs -o failures)
    "$dir/failures"
    echo 'Checked prefixes, retries and allocation failures'
    "$dir/project" columns >"$work/columns"
    "$CAPTURE_ROWS" check-chunks "$work/columns" >"$work/chunks"
    "$PROJECTION_INPUTS" report boundary "$work/hashes" "$work/tools" "$work/chunks" >"$work/observation.json"
    echo 'Compared every live column byte'
    bash "$here/boundary_image.sh" --image "$dir/project" --run "$run" >/dev/null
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
    cp "$work/boundary/project" "$work/observation.json" "$work/allocation.json" "$dest/"
    "$PROJECTION_INPUTS" summary allocation "$work/allocation.json"
else
    cat "$work/allocation.json"
fi
