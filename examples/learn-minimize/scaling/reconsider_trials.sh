#!/bin/sh
# Build a single scorer for all selected historical study batches.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
study=reconsider workers=4 previous='' out='' kamotsu=${KAMOTSU:-kamotsu}
usage() {
    echo "usage: $0 --previous DIR --out DIR [--study NAME] [--workers N] [--kamotsu PATH] [BATCH ...]"
    exit "$1"
}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/study-trials.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
: > "$tmp/names"
while [ "$#" -gt 0 ]; do
    case $1 in
        -h|--help) usage 0 ;;
        --previous|--out|--study|--workers|--kamotsu)
            [ -n "${2:-}" ] || usage 2 >&2
            case $1 in
                --previous) previous=$2 ;;
                --out) out=$2 ;;
                --study) study=$2 ;;
                --workers) workers=$2 ;;
                --kamotsu) kamotsu=$2 ;;
            esac
            shift ;;
        ''|*[!a-zA-Z0-9_]* ) usage 2 >&2 ;;
        *) printf '%s\n' "$1" >> "$tmp/names" ;;
    esac
    shift
done
case $workers in ''|*[!0-9]*) usage 2 >&2 ;; esac
[ "$workers" -gt 0 ] && [ -n "$out" ] && [ -n "$previous" ] || usage 2 >&2
specs=$here/results/studies.txt
if [ ! -s "$tmp/names" ]; then
    awk -v s="$study" '$1==s {print $2}' "$specs" > "$tmp/names"
fi
[ -s "$tmp/names" ] || usage 2 >&2
"$here/build-results.sh" "$tmp" "$kamotsu"
export MAKOTO_SCALE_RESULTS="$tmp/scale_results"
while read -r name; do
    [ ! -e "$tmp/$name.plan" ] && [ ! -e "$out/$name.csv" ] || exit 1
    awk -v s="$study" -v b="$name" '$1==s && $2==b {print $3,$4,$5,$6,$7,$8}' "$specs" > "$tmp/args"
    read -r repeats scaled cap ds fs ids < "$tmp/args" || usage 2 >&2
    "$MAKOTO_SCALE_RESULTS" 8 "$repeats" "$scaled" "$cap" "$ds" "$fs" "$ids" > "$tmp/$name.plan"
done < "$tmp/names"
mkdir -p "$out"
sh "$here/coco/run.sh" --studies "$tmp" "$previous" normal "$workers" "$out" "$kamotsu"
