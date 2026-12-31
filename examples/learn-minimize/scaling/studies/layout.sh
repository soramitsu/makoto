#!/bin/sh
# Each load order starts in a new process with the same three libraries.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")/.." && pwd -P)
if [ -d "$here/archives" ]; then here=$(CDPATH='' cd "$here/archives" && pwd -P); fi
root=$(CDPATH='' cd "$here/../../.." && pwd -P)
seed=${MAKOTO_SEED:-$root/target/toolchain/makoto-seed}
count=${1:-}
usage() {
    echo "usage: layout.sh 1|6 --prior horizon5 --previous trough7|bend8 --out $(if [ "$count" = 1 ]; then echo CSV; else echo DIRECTORY; fi)"
    exit "$1"
}
case $count in
    1|6) shift ;;
    --help|-h) usage 0 ;;
    *) usage 2 >&2 ;;
esac
prior='' previous='' out=''
while [ "$#" -gt 0 ]; do
    case $1 in
        --prior) [ -z "$prior" ] && [ -n "${2:-}" ] || usage 2 >&2; prior=$2 ;;
        --previous) [ -z "$previous" ] && [ -n "${2:-}" ] || usage 2 >&2; previous=$2 ;;
        --out) [ -z "$out" ] && [ -n "${2:-}" ] || usage 2 >&2; out=$2 ;;
        --help|-h) usage 0 ;;
        *) usage 2 >&2 ;;
    esac
    shift 2
done
[ -n "$prior" ] && [ -n "$previous" ] && [ -n "$out" ] || usage 2 >&2
# The historical resolver also recognizes archived source directory identities.
older=$(sh "$here/historical.sh" revision "$prior")
before=$(sh "$here/historical.sh" revision "$previous")
case $older:$before in
    3:4) previous=trough7; current=bend8 ;;
    3:5) previous=bend8; current=ridge6 ;;
    *) usage 2 >&2 ;;
esac
dest() {
    if [ "$count" = 1 ]; then printf '%s\n' "$out"
    else printf '%s/load-%s.csv\n' "$out" "$1"; fi
}
for i in $(seq 1 "$count"); do
    file=$(dest "$i")
    if [ -e "$file" ] || [ -L "$file" ]; then echo "refusing to overwrite $file" >&2; exit 1; fi
    [ -d "$(dirname "$file")" ] || usage 2 >&2
done
tmp=$(mktemp -d "${TMPDIR:-/tmp}/makoto-layout.XXXXXXXX")
tmp=$(CDPATH='' cd "$tmp" && pwd -P)
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
if [ -z "${STUDY_DRIVER:-}" ]; then
    sh "$here/historical.sh" layout "$tmp/driver"
    STUDY_DRIVER=$tmp/driver
fi
sh "$here/historical.sh" costs "$previous" "$tmp/costs.bin"
mkdir "$tmp/prior" "$tmp/previous" "$tmp/current"
sh "$here/bend8/isolate.sh" "$seed" "$tmp/prior/isolate.so" horizon5
sh "$here/bend8/isolate.sh" "$seed" "$tmp/previous/isolate.so" "$previous"
sh "$here/bend8/isolate.sh" "$seed" "$tmp/current/isolate.so" "$current"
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
