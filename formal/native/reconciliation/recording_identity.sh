#!/bin/sh
# Unzip supplies only a listing and individual member byte streams.
# Keep a private copy of the authenticated ZIP across those subprocesses.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo "usage: $0 --recordings ZIP [--run DIR ...] (--verify FILE | --output NEW_FILE)"
}
invalid() { usage >&2; exit 2; }
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
archive='' mode='' dest=''
: >"$work/runs"
while [ "$#" -gt 0 ]; do
    case "$1" in
        -h|--help) usage; exit 0 ;;
        --recordings|--run|--output|--verify)
            test "$#" -ge 2 || invalid
            opt=$1 value=$2
            shift 2 ;;
        --recordings=*|--run=*|--output=*|--verify=*)
            opt=${1%%=*} value=${1#*=}
            shift ;;
        *) invalid ;;
    esac
    test -n "$value" || invalid
    case "$opt" in
        --recordings) archive=$value ;;
        --run) printf '%s\000' "$value" >>"$work/runs" ;;
        --output|--verify)
            test -z "$mode" || test "$mode" = "${opt#--}" || invalid
            mode=${opt#--} dest=$value ;;
    esac
done
test -n "$archive" && test -n "$dest" || invalid
test -f "$archive" || { echo "missing recording archive" >&2; exit 1; }
if [ -z "${RECORDING_MANIFEST:-}" ]; then
    cp -R "$here/recording_manifest/src" "$here/recording_manifest/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    RECORDING_MANIFEST=$work/target/debug/recording_manifest
fi
zip=$work/recordings.zip
cp -- "$archive" "$zip"
"$RECORDING_MANIFEST" authenticate "$zip"
unset UNZIP UNZIPOPT ZIPINFO ZIPINFOOPT
unzip -Z1 "$zip" >"$work/index"
"$RECORDING_MANIFEST" plan "$work/index" >"$work/plan"
reference=$work/reference
mkdir "$reference"
while IFS= read -r name; do
    case "$name" in */*) mkdir -p "$reference/${name%/*}" ;; esac
    unzip -p "$zip" "native-recordings/recordings/continuous/run/$name" >"$reference/$name"
done <"$work/plan"
"$RECORDING_MANIFEST" "$mode" "$reference" "$work/runs" "$dest"
