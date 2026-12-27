#!/bin/sh
# Check one log in an isolated package. Keep build diagnostics off stdout.
set -eu
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
usage() {
    echo "usage: $0 IMAGE LOG [--sweep standard|short] [--record-all]"
    exit "$1"
}
case "${1:-}" in -h|--help) usage 0 ;; esac
[ "$#" -ge 2 ] && [ "$#" -le 5 ] || usage 2 >&2
tmp=$(mktemp -d "${TMPDIR:-/tmp}/check-timings.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
cp -R "$here/timings/Kamotsu.toml" "$here/timings/src" "$tmp/"
"${KAMOTSU:-kamotsu}" --package "$tmp" build >&2
"$tmp/target/debug/check_timings" "$@"
