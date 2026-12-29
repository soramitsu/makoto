#!/bin/sh
# Replay untrusted measurements in a private package. The fixture is
# reconstructed from its seed. The measured program is never executed.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd -P)
usage() {
    echo "usage: $0 --archive DIR [--kamotsu PATH] [--mutations]"
    exit "$1"
}
kamotsu=${KAMOTSU:-kamotsu}
archive=
mutations=
while [ "$#" -gt 0 ]; do
    case $1 in
        -h|--help) usage 0 ;;
        --mutations) mutations=--mutations; shift; continue ;;
    esac
    [ -n "${2:-}" ] || usage 2 >&2
    case $1 in
        --archive) archive=$2 ;;
        --kamotsu) kamotsu=$2 ;;
        *) usage 2 >&2 ;;
    esac
    shift 2
done
[ -n "$archive" ] || usage 2 >&2
for file in manifest.json trials.csv measurement.log; do
    if [ ! -f "$archive/$file" ] || [ -L "$archive/$file" ]; then
        echo "missing or indirect $file" >&2
        exit 1
    fi
done
tmp=$(mktemp -d "${TMPDIR:-/tmp}/timing-replay.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp -R "$here/replay/src" "$here/replay/Kamotsu.toml" "$tmp/"
"$kamotsu" --package "$tmp" build >&2
"$tmp/target/debug/timing_replay" "$archive/manifest.json" "$archive/trials.csv" "$archive/measurement.log" $mutations
