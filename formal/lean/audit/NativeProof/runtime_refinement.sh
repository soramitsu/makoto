#!/usr/bin/env bash
# Lift the verdict of the driver. --mutations also compiles each changed Lean
# model and requires its consumer to fail. runtime_refinement/cases.sh runs
# the driver itself.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
usage() { echo "usage: $0 [--write] [--mutations]"; }
write=0
mutations=0
for flag in "$@"; do
    case "$flag" in
        --write) write=1 ;;
        --mutations) mutations=1 ;;
        --help|-h) usage; exit 0 ;;
        *) usage >&2; exit 2 ;;
    esac
done
work=$(mktemp -d "${TMPDIR:-/tmp}/runtime-refinement.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' INT TERM HUP
. "$here/host_call/tools.sh"
host_call_program
host_model outcome RuntimeRefinementSource "$write"
if (( mutations )); then
    mkdir "$work/models"
    (cd "$work/models" && "$HOST_CALL" outcomes "$root" "$here/host_call")
    cmp "$work/models/0.lean" "$work/RuntimeRefinementSource.lean"
    bash "$here/run_mutations.sh" "$work/models" RuntimeRefinementSource.lean RuntimeRefinement \
        RuntimeRefinementSource RuntimeRefinement
fi

echo "Matched the verdict of the driver with its model."
