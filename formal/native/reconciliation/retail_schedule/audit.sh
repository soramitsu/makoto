#!/bin/sh
# Predict the pinned chain's PC order from its checked control words.
set -eu
usage() { echo "usage: sh $0 --image FILE"; }
case "$#:${1:-}" in
    1:--help|1:-h) usage; exit 0 ;;
    1:--image=*) set -- --image "${1#--image=}" ;;
    2:--image) ;;
    *) usage >&2; exit 2 ;;
esac
if [ -z "$2" ]; then usage >&2; exit 2; fi
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
"${KAMOTSU:-kamotsu}" --package "$work" build >&2
"$work/target/debug/retail_schedule" "$@"
