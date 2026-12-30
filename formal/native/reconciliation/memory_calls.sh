#!/bin/sh
# The native archive reader owns the profile, pins, mutation plan and
# receipts. Bind the existing symbolic projection and prior Lean observers.
set -eu
# bash clears set -e in command substitutions unless it runs in POSIX mode.
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: memory_calls.sh --controls --archive DIR --memory DIR'
    echo '       memory_calls.sh --archive DIR --out DIR (--sail FILE --snapshot FILE | --extension FILE)'
    echo '                       (--sources-only | --lean-bin DIR [--jobs 1..20 | --objects DIR])'
}
for arg do
    case $arg in --help|-h) usage; exit 0 ;; esac
done
work=$(mktemp -d)
# sh can end with status 0 at an unset variable. Every complete route
# sets the marker.
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
reader=${MEMORY_ARCHIVE:-}
if [ -z "$reader" ]; then
    cp -R "$here/memory_archive/src" "$here/memory_archive/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    reader=$work/target/debug/memory_archive
fi
if ! "$reader" options "$@" >"$work/options"; then usage >&2; exit 2; fi
get() { jq -r --arg key "$1" '.[$key] // empty' "$work/options"; }
observe() { "${PYTHON:-python3.12}" -OB "$here/branch_helpers.py" --observe-memory "$work" "$reader"; }
controls=$(get controls)
if [ -n "$controls" ]; then
    observe
    finished=yes
    exit 0
fi
out=$(get out)
sail=$(get sail)
only=$(get sources-only)
mkdir -- "$out"
if [ -n "$sail" ]; then
    sh "$here/memory_sources.sh" --memory-projection "$work"
    "$reader" source "$here" "$work/modules" >"$work/generated"
    "$reader" metadata "$work/observations" "$work/terms" >"$work/inputs"
    cp "$work/inputs" "$out/inputs.json"
fi
observe
if [ -n "$only" ]; then
    echo 'Skipped kernel replay (--sources-only).'
    finished=yes
    exit 0
fi
"$reader" reports "$work/reports" >/dev/null
"$reader" summary "$work/options" "$(cat "$work/version")" "$(cat "$work/count")" >"$work/summary"
cp "$work/reports" "$out/memory-reports.json"
head -n 1 "$work/summary" >"$out/summary.json"
tail -n +2 "$work/summary"
finished=yes
