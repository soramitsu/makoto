#!/bin/sh
# Screen independent 640D Weierstrass instances at 128 calls.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
. "$here/trace/build.sh"
previous='' workers=6 out='' selected=''
usage='usage: screen_corner.sh --selected FILE | --previous SOURCE --out FILE [--workers N]'
case ${1:-} in -h|--help) echo "$usage"; exit 0 ;; esac
while [ "$#" -gt 1 ]; do
    case $1 in
        --out) out=$2 ;;
        --previous) previous=$2 ;;
        --workers) workers=$2 ;;
        --selected) selected=$2 ;;
        *) exit 2 ;;
    esac
    shift 2
done
[ "$#" -eq 0 ] || exit 2
if [ -n "$selected" ]; then
    [ -z "$previous$out" ] || exit 2
    trace_build
    unpack "$selected" > "$tmp/data"
    (cd "$tmp"; "$driver" 1)
    exit
fi
[ -n "$previous" ] && [ -n "$out" ] && [ "$workers" -gt 0 ] ||
    { echo "$usage" >&2; exit 2; }
trace_build
coco_compile "$here" "$tmp" "$kamotsu"
coco_solver "$here" "$tmp" previous "$previous"
reserve "$out"
printf '%s\r\n' 'instance,midpoint,initial,spread,probe,peak,joint,early_min,early_max,recent_min,recent_max' > "$out"
seq 10001 250 20000 > "$tmp/batches"
xargs -P "$workers" -n 1 "$here/trace/screen-worker.sh" corner "$tmp" "$driver" < "$tmp/batches"
while read -r start; do
    cat "$tmp/$start/row" >> "$out"
    echo "Screened through $((start + 249))"
done < "$tmp/batches"
cp "$out" "$tmp/data"
ids=$(cd "$tmp"; "$driver" 1)
echo "Candidates $ids"
