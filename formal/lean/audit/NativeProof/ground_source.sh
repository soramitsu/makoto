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
"$GROUND_EVAL" source "$root" "$data" > "$work/GroundSource.lean"
if (( mutations )); then
    "$GROUND_EVAL" selection "$root" "$data"
fi
if (( proofs )); then
    mkdir "$work/proofs"
    "$GROUND_EVAL" proofs "$root" "$data" "$work/proofs" > "$work/summary"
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
