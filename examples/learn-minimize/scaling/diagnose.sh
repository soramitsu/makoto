#!/bin/sh
# Replay archived Makoto losses and switch decisions without timing them.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
. "$here/trace/build.sh"
archives=$here
if [ -d "$here/archives" ]; then archives=$here/archives; fi
usage() {
    echo 'usage: diagnose.sh --previous|--adaptive|--walsh|--ray|--projected|--recovery|--blended|--retraced SOURCE' >&2
    exit "${1:-2}"
}
case ${1:-} in -h|--help) usage 0 2>&1 ;; esac
[ "$#" = 2 ] || usage
case $1 in
    --previous) mode=21 ;;
    --adaptive) mode=22 ;;
    --walsh) mode=23 ;;
    --ray) mode=24 ;;
    --projected) mode=25 ;;
    --recovery) mode=26 ;;
    --blended) mode=27 ;;
    --retraced) mode=28 ;;
    *) usage ;;
esac
solver=$(CDPATH='' cd "$2" && pwd -P)
trace_build
cd "$tmp"
: > C
if [ "$mode" -le 23 ]; then
    trace_file "$archives/baseline/trials" > A
    trace_file "$archives/blocks/trials" > B
    if [ "$mode" != 21 ]; then
        "$driver" 14 21 > baseline
        echo "$(( $(wc -l < baseline) )) original block losses"
    fi
    if [ "$mode" = 22 ]; then
        trace_file "$archives/adaptive/trials" > C
    elif [ "$mode" = 23 ]; then
        trace_file "$archives/adaptive/trials" > A
        trace_file "$archives/walsh/trials" > B
    fi
elif [ "$mode" = 24 ]; then
    trace_file "$archives/ray/trials" > A
    trace_file "$archives/trials" > B
else
    case $mode in
        25) name=recovery/holdout ;;
        26) name=blended/replay-times ;;
        27) name=retraced/audit ;;
        28) name=audit ;;
    esac
    trace_file "$archives/$name" > A
    cp A B
fi
"$driver" 14 "$mode" > tasks
coco_compile "$here" "$tmp" "$kamotsu"
if [ "$mode" = 21 ]; then
    mkdir baseline
    git -C "$here" show 5d3738a7:crates/makoto-learn/src/minimize.rs > baseline/minimize.rs
    coco_solver "$here" "$tmp" previous "$tmp/baseline" >&2
    capture previous tasks left
elif [ "$mode" -ge 24 ]; then
    coco_solver "$here" "$tmp" previous "$solver" >&2
    capture previous tasks left
    solver=$source_dir
else
    : > left
fi
coco_solver "$here" "$tmp" current "$solver" >&2
capture current tasks right
if ! "$driver" 15 "$mode"; then
    echo "diagnostic replay disagrees with the archive or proposal history for $1" >&2
    exit 1
fi
