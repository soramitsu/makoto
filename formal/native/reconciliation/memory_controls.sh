#!/bin/sh
# Makoto selects the live cases, edits both source languages and checks
# every result. The independent Z3 observer sees the requested inputs.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() { echo 'usage: memory_controls.sh --guards --archive DIR --sail FILE --snapshot FILE'; }
for arg do
    case $arg in --help|-h) usage; exit 0 ;; esac
done
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    mkdir "$work/$1"
    cp -R "$here/$1/src" "$here/$1/Kamotsu.toml" "$work/$1/"
    "${KAMOTSU:-kamotsu}" --package "$work/$1" build >&2
    echo "$work/$1/target/debug/$1"
}
reader=${MEMORY_CHALLENGES:-$(build memory_challenges)}
if ! "$reader" options "$@" >"$work/options"; then usage >&2; exit 2; fi
"${PYTHON:-python3.12}" -OB "$here/memory_sources.py" --guard-inputs "$work"
guard=${MEMORY_GUARDS:-$(build memory_guards)}
"$guard" edits "$work/requests" "$work/sources" >"$work/plan"
"$guard" alignment >"$work/cases"
"${PYTHON:-python3.12}" -OB "$here/memory_sources.py" --guard-observations "$work"
"$guard" check "$work/diagnostics" "$work/partitions"
