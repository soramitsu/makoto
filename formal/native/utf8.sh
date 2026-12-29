#!/bin/sh
# Resolve entries, table references and the tail call from a frozen image.
set -eu
usage() { echo 'usage: utf8.sh IMAGE CORE [--release]'; }
case "${1:-}" in -h|--help) usage; exit 0;; esac
case "$#" in
    2) mode=checked ;;
    3) [ "$3" = --release ] || { usage >&2; exit 2; }; mode=release ;;
    *) usage >&2; exit 2 ;;
esac
native=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/utf8.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd "$work" && pwd -P)
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
reader=${MAKOTO_IMAGE_READER:-$(literal_build image)}
tables=${MAKOTO_CORE_TABLES:-$(literal_build core_tables)}
machine=${MAKOTO_UTF8_MACHINE:-$(literal_build utf8_machine)}
cp "$1" "$work/image"
cp "$2" "$work/core"
"$reader" ranges "$work/image" "$work/core" > "$work/ranges"
"$reader" linkage "$work/image" > "$work/links"
"$tables" select "$work/core" "$native/utf8_machine/selection.json" "$work/ranges" "$work/image" > "$work/entries"
"$machine" "$mode-text" "$work/entries" > "$work/requests"
"$reader" text "$work/image" "$work/requests" > "$work/tables"
"$machine" "$mode" "$work/entries" "$work/links" "$work/tables"
