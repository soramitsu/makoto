#!/bin/sh
# Makoto selects the live cases, edits both source languages and checks
# every result. The independent symbolic executor sees the requested inputs.
set -eu
# bash clears set -e in command substitutions unless it runs in POSIX mode.
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() { echo 'usage: memory_controls.sh --guards --archive DIR --sail FILE --snapshot FILE'; }
for arg do
    case $arg in --help|-h) usage; exit 0 ;; esac
done
work=$(mktemp -d)
# sh can end with status 0 at an unset variable. Every complete route
# sets the marker.
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
build() {
    mkdir "$work/$1"
    cp -R "$here/$1/src" "$here/$1/Kamotsu.toml" "$work/$1/"
    "${KAMOTSU:-kamotsu}" --package "$work/$1" build >&2
    echo "$work/$1/target/debug/$1"
}
reader=${MEMORY_CHALLENGES:-$(build memory_challenges)}
# Run a reader. An answer without a byte is a failure as well.
ask() {
    "$@" >"$work/reply" || return $?
    if [ ! -s "$work/reply" ]; then
        echo "invalid input of $(basename "$1") $2" >&2
        return 1
    fi
    cat "$work/reply"
}
if ! "$reader" options "$@" >"$work/options" || [ ! -s "$work/options" ]; then usage >&2; exit 2; fi
sh "$here/memory_sources.sh" --guard-inputs "$work"
guard=${MEMORY_GUARDS:-$(build memory_guards)}
ask "$guard" edits "$work/requests" "$work/sources" >"$work/plan"
ask "$guard" alignment >"$work/cases"
sh "$here/memory_sources.sh" --guard-observations "$work"
ask "$guard" check "$work/diagnostics" "$work/partitions"
finished=yes
