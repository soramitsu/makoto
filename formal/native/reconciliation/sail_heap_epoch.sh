#!/bin/sh
# Check an untrusted archive, or capture the first instruction with a
# trusted local model. Only the explicit build mode runs compiled C.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo 'usage: sail_heap_epoch.sh --output DIR [--mutations] [--build DIR --request FILE] [--gmp DIR]'
}
build='' request='' output='' gmp=/opt/homebrew/opt/gmp mode=epoch
while [ "$#" -gt 0 ]; do
    case $1 in
        --help|-h) usage; exit 0 ;;
        --mutations) mode=mutations; shift; continue ;;
    esac
    if [ "$#" -lt 2 ] || [ -z "$2" ]; then usage >&2; exit 2; fi
    case $1 in
        --build) build=$2 ;;
        --request) request=$2 ;;
        --output) output=$2 ;;
        --gmp) gmp=$2 ;;
        *) usage >&2; exit 2 ;;
    esac
    shift 2
done
if [ -z "$output" ]; then usage >&2; exit 2; fi
if [ -n "$build" ] || [ -n "$request" ]; then
    if [ -z "$build" ] || [ -z "$request" ]; then
        echo 'supply both --build and --request or neither' >&2
        exit 1
    fi
    sh "$here/heap_capture/run.sh" epoch "$build" "$request" "$output" "$gmp"
fi
if [ -z "${HEAP_MONITOR:-}" ]; then
    work=$(mktemp -d)
    trap 'rm -rf "$work"' EXIT
    trap 'exit 1' HUP INT TERM
    cp -R "$here/heap_monitor/src" "$here/heap_monitor/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    HEAP_MONITOR=$work/target/debug/heap_monitor
fi
"$HEAP_MONITOR" "$mode" "$output"
