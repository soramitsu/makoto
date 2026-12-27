#!/bin/sh
# The input is read once by the checker. No inspected code is executed.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
usage() {
    echo "usage: $0 index IMAGE | layout EXECUTABLE | export IMAGE NAME | entries IMAGE CORE.json"
    echo "       $0 linked REFERENCE_IMAGE REFERENCE_CORE IMAGE CORE"
    exit "$1"
}
case "${1-}:$#" in
    index:2|layout:2|export:3|entries:3|linked:5) ;;
    -h:1|--help:1) usage 0 ;;
    *) usage 2 >&2 ;;
esac
tmp=$(mktemp -d "${TMPDIR:-/tmp}/read-image.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp -R "$here/image/Kamotsu.toml" "$here/image/src" "$tmp/"
"${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
"$tmp/target/debug/image" "$@"
