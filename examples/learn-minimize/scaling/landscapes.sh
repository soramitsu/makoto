#!/bin/sh
# Read the archived hit matrix or recompute prefix counts from live curves.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
kamotsu=${KAMOTSU:-kamotsu}
previous=$here/regions/landscapes-previous.csv.gz
current=$here/regions/landscapes.csv.gz
prefixes=$here/regions/prefixes.csv.gz
summary="" losses="" mode=0
usage() {
    echo "usage: $0 [--previous FILE] [--current FILE] [--prefixes FILE] [--by family|space|axes] [--summary FILE] [--losses FILE] [--kamotsu PATH]"
    exit "$1"
}
while [ "$#" -gt 0 ]; do
    case $1 in --help|-h) usage 0 ;; esac
    [ -n "${2:-}" ] || usage 2 >&2
    case $1 in
        --previous) previous=$2 ;;
        --current) current=$2 ;;
        --prefixes) prefixes=$2 ;;
        --summary) summary=$2 ;;
        --losses) losses=$2 ;;
        --kamotsu) kamotsu=$2 ;;
        --by)
            case $2 in
                family) mode=0 ;;
                space) mode=1 ;;
                axes) mode=2 ;;
                *) usage 2 >&2 ;;
            esac ;;
        *) usage 2 >&2 ;;
    esac
    shift 2
done
tmp=$(mktemp -d "${TMPDIR:-/tmp}/landscapes.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
unpack() {
    case $1 in
        *.gz) gzip -dc < "$1" > "$2" ;;
        *) cat < "$1" > "$2" ;;
    esac
}
unpack "$previous" "$tmp/previous"
unpack "$current" "$tmp/current"
cp -R "$here/landscape/src" "$here/landscape/Kamotsu.toml" "$tmp/"
"$kamotsu" --package "$tmp" build >&2
report() {
    "$tmp/target/debug/landscape" "$1" "$tmp/previous" "$tmp/current" "$tmp/prefixes"
}
if report 5 > "$tmp/prefixes"; then
    # Refuse to overwrite an existing archive with a regenerated matrix.
    (set -C; cat "$tmp/prefixes" > "$prefixes")
else
    code=$?
    [ "$code" = 3 ] || exit "$code"
    unpack "$prefixes" "$tmp/prefixes"
fi
report "$mode" > "$tmp/report"
if [ -n "$summary" ]; then report 3 > "$tmp/summary"; cat "$tmp/summary" > "$summary"; fi
if [ -n "$losses" ]; then report 4 > "$tmp/losses"; cat "$tmp/losses" > "$losses"; fi
cat "$tmp/report"
