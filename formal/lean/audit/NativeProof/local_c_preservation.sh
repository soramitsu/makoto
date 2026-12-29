#!/usr/bin/env bash
# Replay both Clang trees and check the five live and modeled streams.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
usage() {
    echo "usage: bash local_c_preservation.sh --history DIR [--sanitize] [--reverse] [--reuse]"
}
invalid() { usage >&2; exit 2; }
history=
readback=1 sanitize=0 reverse=0 reuse=0
while (( $# )); do
    case $1 in
        --history) [[ $# -ge 2 && $2 != -* ]] || invalid
            history=$2
            shift ;;
        --sanitize) sanitize=1 ;;
        --reverse) reverse=1 ;;
        --reuse) reuse=1 ;;
        --help|-h) usage; exit 0 ;;
        *) invalid ;;
    esac
    shift
done
[[ $history ]] || invalid
history=$(cd "$history" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/table-interpreter.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
. "$here/arena_inputs/observe.sh"
. "$here/arena_inputs/headers.sh"
. "$here/table_inputs/replay.sh"
. "$here/table_inputs/simulation.sh"
simulation_tools
simulation_trees
live_streams
modeled_streams
simulation_report
