#!/bin/sh
# Freeze the image, run both native observers, then replay the generated
# vector theorems and their axiom audit before publishing a receipt.
set -eu
usage() {
    echo "usage: crc64_edges.sh --image FILE [--symbol NAME] [--mutations] [--proof-dir NEW_DIR] [--receipt FILE]"
}
bad() { usage >&2; exit 2; }
image=
symbol=_mk_crc64_xz_copy
destination=
receipt=
observation=observe
mode=prove
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --image) [ "$#" -ge 2 ] || bad; image=$2; shift ;;
        --symbol) [ "$#" -ge 2 ] || bad; symbol=$2; shift ;;
        --proof-dir) [ "$#" -ge 2 ] || bad; destination=$2; shift ;;
        --receipt) [ "$#" -ge 2 ] || bad; receipt=$2; shift ;;
        --mutations) observation=mutations; mode=controls ;;
        --image=*) image=${1#*=} ;;
        --symbol=*) symbol=${1#*=} ;;
        --proof-dir=*) destination=${1#*=} ;;
        --receipt=*) receipt=${1#*=} ;;
        *) bad ;;
    esac
    shift
done
[ -n "$image" ] || bad
case "$symbol" in _mk_crc64_update|_mk_crc64_xz_copy) ;; *) bad ;; esac
native=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/crc64-edges.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd "$work" && pwd -P)
# shellcheck source=formal/native/release/literal_tools.sh
. "$native/release/literal_tools.sh"
# shellcheck source=formal/native/crc64_machine/linked.sh
. "$native/crc64_machine/linked.sh"
crc64_collect
crc64_verify
if [ -n "$destination" ]; then
    mkdir -p "$(dirname "$destination")"
    mkdir "$destination"
    cp -R "$out/." "$destination/"
fi
if [ -n "$receipt" ]; then
    cp "$work/receipt" "$receipt"
else
    cat "$work/receipt"
fi
