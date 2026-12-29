#!/bin/sh
# Check an observed heap history. Compile only locally selected proof modules.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo 'usage: heap_certificate.sh --controls | --heap FILE --output DIR --lean-bin DIR [--samples N] [--first] [--epoch]'
}
heap='' output='' lean='' samples=20069980 mode=plain controls=no
if [ "$#" = 1 ] && [ "$1" = --controls ]; then controls=yes; shift; fi
while [ "$#" -gt 0 ]; do
    case $1 in
        -h|--help) usage; exit 0 ;;
        --first) if [ "$mode" != epoch ]; then mode=first; fi; shift; continue ;;
        --epoch) mode=epoch; shift; continue ;;
    esac
    if [ "$#" -lt 2 ] || [ -z "$2" ]; then usage >&2; exit 2; fi
    case $1 in
        --heap) heap=$2 ;;
        --output) output=$2 ;;
        --lean-bin) lean=$2 ;;
        --samples) samples=$2 ;;
        *) usage >&2; exit 2 ;;
    esac
    shift 2
done
if [ "$controls" = no ] && { [ -z "$heap" ] || [ -z "$output" ] || [ -z "$lean" ]; }; then
    usage >&2
    exit 2
fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd -- "$work" && pwd)
build_reader() {
    mkdir "$work/$1"
    cp -R "$here/$1/src" "$here/$1/Kamotsu.toml" "$work/$1/"
    "${KAMOTSU:-kamotsu}" --package "$work/$1" build >&2
    echo "$work/$1/target/debug/$1"
}
bin=${HEAP_WITNESSES:-$(build_reader heap_witnesses)}
epoch() {
    monitor=${HEAP_MONITOR:-$(build_reader heap_monitor)}
    "$monitor" epoch "$1" >"$work/epoch.json"
}

if [ "$controls" = yes ]; then
    sh "$here/heap_witnesses/controls.sh" "$bin" "$work"
    if [ -n "${MAKOTO_TEST_EPOCH_RUN:-}" ]; then
        run=$MAKOTO_TEST_EPOCH_RUN
        epoch "$run"
        mkdir "$work/watch"
        "$bin" prepare "$run/heap.bin" 2 "$work/watch" "$run" epoch "$work/epoch.json" >"$work/observed"
        "$bin" epoch "$work/observed" "$run/epoch.bin" "$work/watch/HeapWatchData.lean"
    fi
    exit 0
fi

root=$(dirname -- "$heap")
if [ "$mode" = epoch ]; then epoch "$root"; fi
"$bin" prepare "$heap" "$samples" "$work" "$root" "$mode" "$work/epoch.json" >"$work/inputs"
batch=${BATCH_ADAPTER:-$(build_reader batch_adapter)}
sh "$here/heap_witnesses/qualify.sh" "$bin" "$batch" "$work" "$lean" "$output"
