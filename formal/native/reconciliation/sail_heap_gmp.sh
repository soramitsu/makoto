#!/bin/sh
# The archive contributes only a recorded callback, frames and first-step
# observations. Both Lean inputs are created locally in a fresh directory.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo 'usage: sail_heap_gmp.sh --run DIR --output DIR --lean-bin DIR [--mutations] [--build DIR --request FILE] [--gmp DIR]'
}
build='' request='' output='' run='' lean='' gmp=/opt/homebrew/opt/gmp mode=source
while [ "$#" -gt 0 ]; do
    case $1 in
        -h|--help) usage; exit 0 ;;
        --mutations) mode=mutations; shift; continue ;;
    esac
    if [ "$#" -lt 2 ] || [ -z "$2" ]; then usage >&2; exit 2; fi
    case $1 in
        --build) build=$2 ;;
        --request) request=$2 ;;
        --gmp) gmp=$2 ;;
        --run) run=$2 ;;
        --output) output=$2 ;;
        --lean-bin) lean=$2 ;;
        *) usage >&2; exit 2 ;;
    esac
    shift 2
done
if [ -z "$output" ] || [ -z "$run" ] || [ -z "$lean" ]; then usage >&2; exit 2; fi
if [ -n "$build" ] || [ -n "$request" ]; then
    if [ -z "$build" ] || [ -z "$request" ]; then
        echo 'supply both --build and --request or neither' >&2
        exit 1
    fi
    sh "$here/heap_capture/run.sh" gmp "$build" "$request" "$run" "$gmp"
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd -- "$work" && pwd)
build_checker() {
    mkdir "$work/$1"
    cp -R "$here/$1/src" "$here/$1/Kamotsu.toml" "$work/$1/"
    "${KAMOTSU:-kamotsu}" --package "$work/$1" build >&2
}
if [ -z "${HEAP_MONITOR:-}" ]; then
    build_checker heap_monitor
    HEAP_MONITOR=$work/heap_monitor/target/debug/heap_monitor
fi
"$HEAP_MONITOR" epoch "$run" >"$work/epoch.json"
if [ -z "${HEAP_CALLBACK:-}" ]; then
    build_checker heap_callback
    HEAP_CALLBACK=$work/heap_callback/target/debug/heap_callback
fi
"$HEAP_CALLBACK" "$mode" "$run" "$work/epoch.json" "$work/HeapGmpData.lean" >"$work/report"
lean=$(CDPATH='' cd -- "$lean" && pwd -P)
mkdir -- "$output"
out=$(CDPATH='' cd -- "$output" && pwd -P)
mkdir "$out/lean"
cp "$work/HeapGmpData.lean" "$here/HeapGmp.lean" "$out/lean/"
(
    cd "$out/lean"
    export LEAN_PATH="$out/lean" PATH="$lean:$PATH"
    "$lean/lean" --version >"$work/version"
    for name in HeapGmpData HeapGmp; do
        echo "Checking $name.lean" >&2
        {
            "$lean/lean" -j1 -s65536 -o "$name.olean" "$name.lean"
            "$lean/leanchecker" "$name"
        } >"$name.log" 2>&1
    done
)
"$HEAP_CALLBACK" check "$out/lean" "$work/report" "$work/HeapGmpData.lean" \
    "$here/HeapGmp.lean" "$work/version" "$out/report.json"
