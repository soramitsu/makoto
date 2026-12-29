#!/bin/sh
# Usage: sh stage.sh SAIL_019_TBZ DESTINATION
# The caller supplies a private destination for the library.
set -eu
test "$#" = 2 || exit 2
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
if [ -z "${SAIL_LIBRARY:-}" ]; then
    cp -R "$here/src" "$here/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    SAIL_LIBRARY=$work/target/debug/sail_library
fi
"$SAIL_LIBRARY" authenticate "$1" "$work/source.tbz"
unset BZIP BZIP2
bzip2 -dc <"$work/source.tbz" >"$work/source.tar"
"$SAIL_LIBRARY" library "$work/source.tar" "$2"
