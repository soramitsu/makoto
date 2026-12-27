#!/bin/sh
# The same Makoto schedule drives the callback host and validates its
# raw observations, including warmup pairs and the signed stop_at result.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
study=plateau instance=0 budget=1024 pairs=16 previous='' out='' archive=''
current="$here/../../../crates/makoto-learn/src"
kamotsu=${KAMOTSU:-kamotsu}
usage() {
    echo "usage: $0 --previous DIR --out FILE [--current DIR] [--study NAME] [--instance N] [--budget 1-1024] [--pairs EVEN] [--kamotsu PATH]"
    echo "       $0 --archive FILE[.gz] [--study NAME] [--instance N] [--budget 1-1024] [--pairs EVEN] [--kamotsu PATH]"
    exit "$1"
}
while [ "$#" -gt 0 ]; do
    case $1 in --help|-h) usage 0 ;; esac
    [ "$#" -ge 2 ] || usage 2 >&2
    case $1 in
        --study) study=$2 ;;
        --instance) instance=$2; [ "$instance" -gt 0 ] || usage 2 >&2 ;;
        --budget) budget=$2 ;;
        --pairs) pairs=$2 ;;
        --previous) previous=$2 ;;
        --archive) archive=$2 ;;
        --current) current=$2 ;;
        --out) out=$2 ;;
        --kamotsu) kamotsu=$2 ;;
        *) usage 2 >&2 ;;
    esac
    shift 2
done
if [ -n "$archive" ]; then
    [ -z "$out" ] && [ -z "$previous" ] || usage 2 >&2
    folder=$(dirname "$archive")
else
    [ -n "$out" ] && [ -n "$previous" ] || usage 2 >&2
    if [ -e "$out" ] || [ -L "$out" ]; then echo "refusing to overwrite $out" >&2; exit 1; fi
    folder=$(dirname "$out")
fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/target-time.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
for d in 320 640; do
    source=$folder/replay$d.csv
    if [ -f "$source" ]; then cp "$source" "$tmp/$d.csv"
    elif [ -f "$source.gz" ]; then gzip -cd < "$source.gz" > "$tmp/$d.csv"
    else : > "$tmp/$d.csv"; fi
done
KAMOTSU=$kamotsu sh "$here/timing/build.sh" "$tmp"
driver=$tmp/target/debug/target_time
set -- "$study" "$instance" "$budget" "$pairs" "$tmp/320.csv" "$tmp/640.csv"
if [ -n "$archive" ]; then
    case $archive in
        *.gz) gzip -cd < "$archive" > "$tmp/archive"; archive="$tmp/archive" ;;
    esac
    "$driver" 2 "$@" "$archive" > "$tmp/report"
    cat "$tmp/report"
    exit 0
fi
"$driver" 0 "$@" > "$tmp/plan"
. "$here/coco/build.sh"
coco_compile "$here" "$tmp" "$kamotsu"
target_solver() (
    coco_stage "$1" "$2"
    cp "$here/plateau/target.rs" "$2/"
    cd "$2"
    rustc -O --edition=2021 --crate-type=cdylib target.rs -o target.so
)
target_solver "$previous" "$tmp/old"
target_solver "$current" "$tmp/new"
"$tmp/coco-record" target "$tmp/old/target.so" "$tmp/new/target.so" < "$tmp/plan" > "$tmp/observations"
"$driver" 1 "$@" < "$tmp/observations" > "$tmp/verified"
(set -C; cat "$tmp/verified" > "$out")
awk -F, '$3 == 1 {print $1, $2, "complete"}' "$tmp/verified"
