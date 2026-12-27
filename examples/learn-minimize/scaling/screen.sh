#!/bin/sh
# Compare early proposals. Only changes trigger a full 2048-call replay.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
. "$here/trace/build.sh"
previous='' candidate=$source_dir workers=2 out=''
usage='usage: screen.sh --previous SOURCE [--candidate SOURCE] --out FILE [--workers N]'
case ${1:-} in -h|--help) echo "$usage"; exit 0 ;; esac
while [ "$#" -gt 1 ]; do
    case $1 in
        --out) out=$2 ;;
        --previous) previous=$2 ;;
        --candidate) candidate=$2 ;;
        --workers) workers=$2 ;;
        *) exit 2 ;;
    esac
    shift 2
done
[ "$#" -eq 0 ] && [ -n "$previous" ] && [ -n "$out" ] && [ "$workers" -gt 0 ] ||
    { echo "$usage" >&2; exit 2; }
trace_build
coco_compile "$here" "$tmp" "$kamotsu"
coco_solver "$here" "$tmp" previous "$previous"
coco_solver "$here" "$tmp" current "$candidate"
reserve "$out"
echo 'instance,cap,first_change,better_prefixes,worse_prefixes,previous_n50,previous_n90,previous_n99,previous_gap,current_n50,current_n90,current_n99,current_gap' > "$out"
{ printf '%s\n' 385 388 400 416; seq 486 1000; } > "$tmp/instances"
xargs -P "$workers" -n 1 "$here/trace/screen-worker.sh" compare "$tmp" "$driver" < "$tmp/instances"
while read -r id; do
    cat "$tmp/$id/row" >> "$out"
done < "$tmp/instances"
