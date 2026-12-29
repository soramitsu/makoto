#!/bin/sh
# Read archived trial CSVs as data. Never run a program from the archive.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo "usage: $0 --archive DIRECTORY"
}
case "$#" in
    1)
        case "$1" in
            --archive=*) root=${1#*=} ;;
            --help|-h) usage; exit 0 ;;
            *) usage >&2; exit 2 ;;
        esac ;;
    2)
        if [ "$1" != --archive ]; then usage >&2; exit 2; fi
        root=$2 ;;
    *) usage >&2; exit 2 ;;
esac
if [ -z "$root" ]; then usage >&2; exit 2; fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cp -R "$here/caller_consistency/src" "$here/caller_consistency/Kamotsu.toml" "$work/"
"${KAMOTSU:-kamotsu}" --package "$work" build >&2
"$work/target/debug/caller_consistency" --archive "$root"
