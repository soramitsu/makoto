#!/bin/sh
# Compare two completed, locally trusted wrapper packet trees.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo "usage: $0 --raw DIR --corrected DIR --output NEW_FILE"
}
invalid() { usage >&2; exit 2; }
raw='' corrected='' out=''
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --raw|--corrected|--output)
            test "$#" -ge 2 || invalid
            opt=$1 value=$2
            shift 2 ;;
        --raw=*|--corrected=*|--output=*)
            opt=${1%%=*} value=${1#*=}
            shift ;;
        *) invalid ;;
    esac
    case "$opt" in
        --raw) raw=$value ;;
        --corrected) corrected=$value ;;
        --output) out=$value ;;
    esac
done
test -n "$raw" && test -n "$corrected" && test -n "$out" || invalid
if [ -z "${WRAPPER_TRIALS:-}" ]; then
    work=$(mktemp -d)
    trap 'rm -rf "$work"' EXIT
    trap 'exit 1' HUP INT TERM
    cp -R "$here/wrapper_trials/src" "$here/wrapper_trials/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    WRAPPER_TRIALS=$work/target/debug/wrapper_trials
fi
"$WRAPPER_TRIALS" "$raw" "$corrected" "$out"
