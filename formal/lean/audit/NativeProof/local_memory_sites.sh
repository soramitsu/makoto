#!/usr/bin/env bash
# Compare the original table harness and the observed C after preprocessing.
# The compiler, helper semantics and observational purity remain trusted.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
usage() {
    echo "usage: bash local_memory_sites.sh --history DIR [--readback] [--stdio] [--controls] [--sanitize]"
}
invalid() { usage >&2; exit 2; }
history=
readback=0 stdio=0 controls=0 sanitize=0
while (( $# )); do
    case $1 in
        --history) [[ $# -ge 2 && -d $2 ]] || invalid
            history=$(cd "$2" && pwd -P)
            shift ;;
        --readback) readback=1 ;;
        --stdio) stdio=1 ;;
        --controls) controls=1 ;;
        --sanitize) sanitize=1 ;;
        --help|-h) usage; exit 0 ;;
        *) invalid ;;
    esac
    shift
done
[[ $history ]] || invalid
work=$(mktemp -d "${TMPDIR:-/tmp}/table-memory.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
. "$here/arena_inputs/observe.sh"
. "$here/arena_inputs/headers.sh"
. "$here/table_inputs/replay.sh"
stage=--stage-local
capture_tools
journal_tools
site_tools
site_audit
