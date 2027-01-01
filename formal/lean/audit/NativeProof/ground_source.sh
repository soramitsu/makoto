#!/usr/bin/env bash
# Check the bounded evaluator, its exact-example fold and real Ukehi results.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
. "$here/ground_eval/tools.sh"
usage() { echo "usage: $0 [--write] [--mutations] [--big-proofs]"; }
mutations=0
proofs=0
write=0
for flag in "$@"; do
    case "$flag" in
        --write) write=1 ;;
        --mutations) mutations=1 ;;
        --big-proofs) proofs=1 ;;
        --help|-h) usage; exit 0 ;;
        *) usage >&2; exit 2 ;;
    esac
done
setup
ground_model 0 > "$work/GroundSource.lean"
refused() {
    if ground_model 0 > "$work/refused" 2>/dev/null; then
        echo "Accepted the changed text $key" >&2
        return 1
    fi
    [[ ! -s $work/refused ]]
}
altered() {
    ground_model 0 > "$work/proofs/$index.lean"
    if cmp -s "$work/proofs/0.lean" "$work/proofs/$index.lean"; then
        echo "The change $key does not alter the model" >&2
        return 1
    fi
    echo GroundValues > "$work/proofs/$index.broken"
    echo "Mutation rejected by GroundValues: $before -> $after" >> "$work/summary"
}
if (( mutations )); then
    with_change selection refused
    [[ $index == 8 ]] || exit 1
    echo 'Refused 8 changes to the selection and fold of big integer examples.'
fi
if (( proofs )); then
    mkdir "$work/proofs"
    cp "$work/GroundSource.lean" "$work/proofs/0.lean"
    with_change proofs altered
    [[ $index == 4 ]] || exit 1
    bash "$here/run_mutations.sh" "$work/proofs" GroundSource.lean - GroundSource GroundWord GroundValues \
        > "$work/rejections" || { cat "$work/rejections" >&2; exit 1; }
    cat "$work/summary"
fi
ground_observer cases
observe_ground cases > "$work/stock"
if (( mutations )); then
    changed_grounds cases "$work/stock" 12
    echo 'Twelve changed evaluators altered or invalidated concrete results.'
fi
"$GROUND_EVAL" cases "$work/stock" > "$work/GroundCases.lean"
publish GroundSource.lean
publish GroundCases.lean
"$GROUND_EVAL" summary "$work/stock"
