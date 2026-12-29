#!/bin/sh
# Each load order starts in a new process, with independent libraries.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
count=$1
shift
prior='' previous='' out=''
usage() {
    echo "usage: --prior SOURCE --previous SOURCE --out $(if [ "$count" = 1 ]; then echo CSV; else echo DIRECTORY; fi)"
    exit "$1"
}
while [ "$#" -gt 0 ]; do
    case $1 in
        --prior) prior=$2 ;;
        --previous) previous=$2 ;;
        --out) out=$2 ;;
        --help|-h) usage 0 ;;
        *) usage 2 >&2 ;;
    esac
    shift 2
done
[ -n "$prior" ] && [ -n "$previous" ] && [ -n "$out" ] || usage 2 >&2
dest() {
    if [ "$count" = 1 ]; then printf '%s\n' "$out"
    else printf '%s/load-%s.csv\n' "$out" "$1"; fi
}
for i in $(seq 1 "$count"); do
    file=$(dest "$i")
    if [ -e "$file" ] || [ -L "$file" ]; then echo "refusing to overwrite $file" >&2; exit 1; fi
    [ -d "$(dirname "$file")" ] || usage 2 >&2
done
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [ -z "${STUDY_DRIVER:-}" ]; then
    sh "$here/studies/build.sh" "$tmp/build"
    STUDY_DRIVER=$tmp/build/target/debug/study_report
fi
"$here/overhead.sh" --prepare "$tmp" --previous "$previous"
. "$here/coco/build.sh"
coco_stage "$prior" "$tmp/prior"
for name in prior previous current; do
    cp "$here/bend8/isolate.rs" "$tmp/costs.bin" "$tmp/$name/"
    (cd "$tmp/$name" && rustc -O --edition=2021 --crate-type=cdylib isolate.rs -o isolate.so)
done
"${CC:-cc}" -std=c11 -Wall -Wextra "$here/studies/load.c" -ldl -o "$tmp/load"
for i in $(seq 1 "$count"); do
    "$STUDY_DRIVER" 1 "$((i-1))" > "$tmp/plan"
    (cd "$tmp" && ./load < plan) > "$tmp/$i.csv"
    cat "$tmp/$i.csv" >> "$tmp/all"
done
"$STUDY_DRIVER" 2 "$tmp/all" "$count"
for i in $(seq 1 "$count"); do
    (set -C; cat "$tmp/$i.csv" > "$(dest "$i")")
done
