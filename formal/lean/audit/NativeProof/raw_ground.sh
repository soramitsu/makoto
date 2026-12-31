#!/usr/bin/env bash
# Check the raw evaluator's source and optionally replay tagged evaluations.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
. "$here/ground_eval/tools.sh"
usage() { echo "usage: $0 [--write] [--cases]"; }
cases=0
write=0
for flag in "$@"; do
    case "$flag" in
        --write) write=1 ;;
        --cases) cases=1 ;;
        --help|-h) usage; exit 0 ;;
        *) usage >&2; exit 2 ;;
    esac
done
setup
"$GROUND_EVAL" raw "$root" "$data" > "$work/RawGroundSource.lean"
if (( cases )); then
    ground_observer raw
    observe_ground raw > "$work/RawGroundCases.lean"
    changed_grounds raw "$work/RawGroundCases.lean" 7
fi
publish RawGroundSource.lean
if (( cases )); then
    publish RawGroundCases.lean
    "$GROUND_EVAL" raw-summary "$work/RawGroundCases.lean"
fi
