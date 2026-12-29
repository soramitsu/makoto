#!/bin/sh
# The input is read once by the checker. No inspected code is executed.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
usage() {
    echo "usage: $0 index IMAGE | model EXECUTABLE | layout EXECUTABLE | export IMAGE NAME | entries IMAGE CORE.json | ranges IMAGE CORE.json"
    echo "       $0 linked REFERENCE_IMAGE REFERENCE_CORE IMAGE CORE"
    echo "       $0 code IMAGE SYMBOLS.json"
    echo "       $0 text IMAGE SPANS.json"
    echo "       $0 compare REFERENCE_IMAGE CANDIDATE"
    echo "       $0 loader REFERENCE_IMAGE CANDIDATE REFERENCE_RECEIPT RECEIPT_SHA256"
    exit "$1"
}
case "${1-}:$#" in
    index:2|model:2|layout:2|code:3|text:3|export:3|entries:3|ranges:3|compare:3|linked:5|loader:5) ;;
    -h:1|--help:1) usage 0 ;;
    *) usage 2 >&2 ;;
esac
tmp=$(mktemp -d "${TMPDIR:-/tmp}/read-image.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp -R "$here/image/Kamotsu.toml" "$here/image/src" "$tmp/"
"${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
"$tmp/target/debug/image" "$@"
