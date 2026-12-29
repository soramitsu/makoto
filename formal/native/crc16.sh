#!/bin/sh
# Use the linked instruction and constant readers on one frozen image.
set -eu
usage() { echo "usage: crc16.sh IMAGE CORE [--release]"; }
case "${1:-}" in -h|--help) usage; exit 0;; esac
case "$#" in
    2) mode=summary ;;
    3) [ "$3" = --release ] || { usage >&2; exit 2; }; mode=release ;;
    *) usage >&2; exit 2 ;;
esac
native=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/ccitt.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd "$work" && pwd -P)
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
ccitt_prepare "$1" "$2"
"$machine" "$mode" "$work/selection" "$work/table"
