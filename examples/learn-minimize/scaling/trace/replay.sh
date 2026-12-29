#!/bin/sh
# Replay only the selected study cases, independently of timed runs.
set -eu
[ "$#" = 4 ] || exit 2
study=$1 folder=$2 previous=$3 pairs=$4
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
. "$here/trace/build.sh"
trace_build
cp "$pairs" "$tmp/rows"
case $study in
    reconsider|range14|horizon5|trough7|bend8|ridge6) trace_file "$folder/paths" > "$tmp/paths" ;;
    twins) trace_file "$folder/pending640" > "$tmp/pending" ;;
    ninth)
        # The ninth study revisits the missed review from the twins holdout.
        archives=$here
        if [ -d "$here/archives" ]; then archives=$here/archives; fi
        trace_file "$archives/twins/pending640" > "$tmp/pending" ;;
esac
(cd "$tmp"; "$driver" 9 > tasks)
coco_compile "$here" "$tmp" "$kamotsu"
coco_solver "$here" "$tmp" previous "$previous"
coco_solver "$here" "$tmp" current "$source_dir"
cd "$tmp"
while read -r pos job; do
    echo "$job" > task
    capture previous task before
    capture current task after
    if ! "$driver" 10 "$study" "$pos"; then
        echo "invalid $study proposal replay for $job" >&2
        exit 1
    fi
done < tasks
if [ -f pending ]; then
    "$driver" 12 > task
    capture previous task before
    "$driver" 13
fi
