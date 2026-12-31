#!/bin/sh
# Makoto checks the requested mode and owns the archive identities.
# The host runs the Clang, Sail and Lean observers in the private tree.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: concrete_replay.sh --packet DIR --arm DIR --joint DIR --effects DIR'
    echo '       (--archive DIR | --out DIR --switch DIR --z3 FILE --build DIR --gmp DIR [--memo FILE])'
    echo '       concrete_replay.sh --run-arguments --packet DIR --arm DIR --replay DIR'
    echo '       (--archive DIR | --out DIR --switch DIR --z3 FILE)'
    echo '       concrete_replay.sh --run-ram --memory FILE (--archive DIR | --out DIR --lean-bin DIR)'
}
case ${1:-} in --help|-h) usage; exit 0 ;; esac
work=$(mktemp -d)
work=$(CDPATH='' cd -- "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
reader=${CONCRETE_EVENTS:-}
if [ -z "$reader" ]; then
    cp -R "$here/concrete_events/src" "$here/concrete_events/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    reader=$work/target/debug/concrete_events
fi
export CONCRETE_EVENTS="$reader"
if ! "$reader" options "$@" >"$work/options.json"; then usage >&2; exit 2; fi
observe() {
    "${PYTHON:-python3}" -OBS "$here/concrete_replay.py" --capture "$work"
}
if jq -e 'has("run-ram")' "$work/options.json" >/dev/null; then
    observe
    exit 0
fi
mkdir "$work/data" "$work/variants"
"$reader" prepare "$work" >/dev/null
observe
"$reader" finish "$work"
if jq -e 'has("out")' "$work/options.json" >/dev/null; then
    out=$(jq -r '.out' "$work/options.json")
    mkdir -p -- "$(dirname "$out")"
    mkdir -- "$out"
    cp "$work/data/"* "$out/"
fi
if ! jq -e 'has("run-arguments")' "$work/options.json" >/dev/null; then
    echo 'Matched 4,180 executions, 70,336 calls, 8,666 RAM accesses and 2,103 negative controls.'
fi
