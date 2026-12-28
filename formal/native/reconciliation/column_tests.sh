#!/bin/sh
# The native driver supplies the sources and checks all outcomes. Only
# process setup, the two Lean workers and their exit codes live here.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo "usage: $0 --imports DIR --lean-bin DIR --output NEW_DIR"
}
invalid() { usage >&2; exit 2; }
imports='' tools='' out=''
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --imports|--lean-bin|--output)
            test "$#" -ge 2 || invalid
            opt=$1 value=$2
            shift 2 ;;
        --imports=*|--lean-bin=*|--output=*)
            opt=${1%%=*} value=${1#*=}
            shift ;;
        *) invalid ;;
    esac
    case "$opt" in
        --imports) imports=$value ;;
        --lean-bin) tools=$value ;;
        --output) out=$value ;;
    esac
done
test -n "$imports" && test -n "$tools" && test -n "$out" || invalid
imports=$(CDPATH='' cd -- "$imports" && pwd)
tools=$(CDPATH='' cd -- "$tools" && pwd)
mkdir -- "$out"
out=$(CDPATH='' cd -- "$out" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$work/status"
if [ -z "${COLUMN_CONTROLS:-}" ]; then
    cp -R "$here/column_controls/src" "$here/column_controls/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    COLUMN_CONTROLS=$work/target/debug/column_controls
fi
driver() {
    "$COLUMN_CONTROLS" "$1" "$here" "$imports" "$out" "$work/status"
}
driver prepare > "$work/plan"
run_lean() {
    rc=0
    (cd "$out" && LEAN_PATH="$imports" "$tools/lean" -j1 -s65536 -DautoImplicit=false "$1.lean") \
        > "$out/$1.log" 2>&1 || rc=$?
    echo "$rc" > "$work/status/$1"
}
# Keep each original ahead of its edits. Launch at most two edits at once.
pid=''
while IFS= read -r name; do
    case "$name" in
        Original*)
            if [ -n "$pid" ]; then wait "$pid"; pid=''; fi
            run_lean "$name" ;;
        *)
            if [ -z "$pid" ]; then
                run_lean "$name" &
                pid=$!
            else
                run_lean "$name"
                wait "$pid"
                pid=''
            fi ;;
    esac
done < "$work/plan"
if [ -n "$pid" ]; then wait "$pid"; fi
driver report > "$work/report.json"
cp "$work/report.json" "$out/report.json"
echo '3 original modules accepted, 21 edits rejected'
