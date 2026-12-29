#!/bin/sh
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
root=$(CDPATH='' cd "$here/../../../.." && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/s1-inventory.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
case "$*" in
    ""|--controls) ;;
    *) echo "usage: inventory.sh [--controls]" >&2; exit 2 ;;
esac
"$here/inventory/build.sh" "$tmp"
"$here/inventory/compare.sh" "$tmp/target/debug/s1_inventory" "$root" "$@"
