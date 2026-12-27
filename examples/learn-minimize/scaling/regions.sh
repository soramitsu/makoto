#!/bin/sh
# Join the integer, COCO and timing studies only after all readers accept.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
ranges=$here/regions/ranges.csv.gz
coco=$here/regions/coco.csv.gz
searches=$here/regions/searches.csv.gz
overhead=$here/regions/overhead.csv.gz
kamotsu=${KAMOTSU:-kamotsu}
usage() {
    echo "usage: $0 [--ranges FILE] [--coco FILE] [--searches FILE] [--overhead FILE] [--kamotsu PATH]"
    exit "$1"
}
while [ "$#" -gt 0 ]; do
    case $1 in --help|-h) usage 0 ;; esac
    [ -n "${2:-}" ] || usage 2 >&2
    case $1 in
        --ranges) ranges=$2 ;;
        --coco) coco=$2 ;;
        --searches) searches=$2 ;;
        --overhead) overhead=$2 ;;
        --kamotsu) kamotsu=$2 ;;
        *) usage 2 >&2 ;;
    esac
    shift 2
done
tmp=$(mktemp -d "${TMPDIR:-/tmp}/regions.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
unpack() {
    case $1 in
        *.gz) gzip -dc < "$1" > "$tmp/$2" ;;
        *) cat < "$1" > "$tmp/$2" ;;
    esac
}
build() {
    mkdir "$tmp/$2"
    cp -R "$here/$1/src" "$here/$1/Kamotsu.toml" "$tmp/$2/"
    "$kamotsu" --package "$tmp/$2" build >&2
}
unpack "$ranges" current
unpack "$here/ranges/trials.csv.gz" baseline
unpack "$coco" live
unpack "$here/trials.csv.gz" archive
unpack "$searches" searches
unpack "$overhead" overhead
build ranges integer
"$tmp/integer/target/debug/range_summary" "$tmp/baseline" "$tmp/current" > "$tmp/report"
build regions/coco coco
"$tmp/coco/target/debug/region_coco" "$tmp/live" "$tmp/archive" >> "$tmp/report"
build regions/times times
"$tmp/times/target/debug/region_times" "$tmp/searches" "$tmp/overhead" >> "$tmp/report"
cat "$tmp/report"
