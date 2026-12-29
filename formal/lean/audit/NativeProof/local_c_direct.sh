#!/usr/bin/env bash
# Rebuild from Lean source, then use cSource% to read the supplied C.
# Neither an executable C simulation nor its outputs enter these checks.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
usage() {
    echo "usage: bash local_c_direct.sh --history DIR [--jobs N] [--controls | --stage-c NEW_DIR]"
}
invalid() { usage >&2; exit 2; }
history= out= jobs=1 controls=0
while (( $# )); do
    case $1 in
        --history) [[ $# -ge 2 && -d $2 ]] || invalid
            history=$(cd "$2" && pwd -P)
            shift ;;
        --stage-c) [[ $# -ge 2 && -n $2 ]] || invalid
            out=$2
            shift ;;
        --jobs) [[ $# -ge 2 && $2 =~ ^[1-9][0-9]*$ ]] || invalid
            jobs=$2
            shift ;;
        --controls) controls=1 ;;
        --help|-h) usage; exit 0 ;;
        *) invalid ;;
    esac
    shift
done
[[ $history && ( ! $out || $controls == 0 ) ]] || invalid
work=$(mktemp -d "${TMPDIR:-/tmp}/direct-imports.XXXXXXXX")
work=$(cd "$work" && pwd -P)
trap 'rm -r "$work"' EXIT
trap 'exit 1' HUP INT TERM
. "$here/arena_inputs/observe.sh"
. "$here/arena_inputs/headers.sh"
. "$here/table_inputs/replay.sh"
. "$here/direct_controls/direct.sh"
direct_tools
if [[ $out ]]; then
    direct_sources "$out"
    exit 0
fi
mkdir "$work/imports"
export LEAN_PATH="$work/imports" LEAN_SRC_PATH="$work/imports"
ELAN_TOOLCHAIN=$(cat "$here/../../lean-toolchain")
export ELAN_TOOLCHAIN
rebuild_direct
check_direct "$controls"
