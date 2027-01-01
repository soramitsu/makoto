#!/usr/bin/env bash
# Lift one model from the production source, or print the list of reviewed
# items with present digests.
#   run.sh MODEL UNIT SUMMARY [--write]
#   run.sh digests
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd -P)
root=$(cd "$here/../../../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/host-call.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' INT TERM HUP
. "$here/host_call/tools.sh"
if [[ $# == 1 && $1 == digests ]]; then
    host_call_program
    "$HOST_CALL" digests "$root" "$here/host_call"
    exit
fi
[[ $# -ge 3 ]] || { echo "usage: $0 MODEL UNIT SUMMARY [--write] | $0 digests" >&2; exit 2; }
model=$1
unit=$2
summary=$3
shift 3
write=0
for flag in "$@"; do
    case "$flag" in
        --write) write=1 ;;
        --help|-h) echo "usage: [--write]"; exit 0 ;;
        *) echo "usage: [--write]" >&2; exit 2 ;;
    esac
done
host_call_program
host_model "$model" "$unit" "$write"
echo "$summary"
