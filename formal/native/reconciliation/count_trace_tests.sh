#!/bin/sh
# Only use fresh local proof trees. Lean loads compiled imports from --proof.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo "usage: $0 --proof DIR --lean-bin DIR"
}
invalid() { usage >&2; exit 2; }
proof='' tools=''
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --proof|--lean-bin)
            test "$#" -ge 2 || invalid
            opt=$1 value=$2
            shift 2 ;;
        --proof=*|--lean-bin=*)
            opt=${1%%=*} value=${1#*=}
            shift ;;
        *) invalid ;;
    esac
    case "$opt" in
        --proof) proof=$value ;;
        --lean-bin) tools=$value ;;
    esac
done
test -n "$proof" && test -n "$tools" || invalid
proof=$(CDPATH='' cd -- "$proof" && pwd)
tools=$(CDPATH='' cd -- "$tools" && pwd)
grouped=$proof/grouped-proof
count=$proof/count-proof
for dep in "$grouped/GroupedWriteback.olean" "$count/CountStores.olean"; do
    if [ ! -f "$dep" ]; then
        echo "missing local proof dependency $dep" >&2
        exit 1
    fi
done
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ -z "${COUNT_PROJECTION:-}" ]; then
    cp -R "$here/count_projection/src" "$here/count_projection/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    COUNT_PROJECTION=$work/target/debug/count_projection
fi
for i in 0 1 2 3 4 5; do
    set -- "$i" "$here/CountTrace.lean" "$count/CountTrace.lean"
    "$COUNT_PROJECTION" source "$@" > "$work/TraceTest.lean"
    rc=0
    (cd "$work" && exec env -i LEAN_PATH="$grouped:$count" "$tools/lean" -j1 -s65536 --json TraceTest.lean) \
        > "$work/out" 2> "$work/err" || rc=$?
    if ! "$COUNT_PROJECTION" check "$@" "$work/TraceTest.lean" "$rc" "$work/out" "$work/err"; then
        echo "count projection trial $i failed" >&2
        cat "$work/out" "$work/err" >&2
        exit 1
    fi
done
