#!/bin/sh
# The observer binds the generated C, RAM, typed-call and Sail tools. Makoto
# selects the corpus and checks both live and archived observations.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: concrete_supplement.sh --arm DIR --packet DIR --effects DIR --joint DIR'
    echo '       --replay DIR (--archive DIR | --out DIR --build DIR --gmp DIR'
    echo '       --switch DIR --z3 FILE [--memo FILE])'
}
case ${1:-} in --help|-h) usage; exit 0 ;; esac
work=$(mktemp -d)
work=$(CDPATH='' cd -- "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
mkdir "$work/data"
reader=${CONCRETE_RUNS:-}
if [ -z "$reader" ]; then
    cp -R "$here/concrete_runs/src" "$here/concrete_runs/Kamotsu.toml" "$work/"
    "${KAMOTSU:-kamotsu}" --package "$work" build >&2
    reader=$work/target/debug/concrete_runs
fi
if ! "$reader" options "$@" >"$work/options.json"; then usage >&2; exit 2; fi
"$reader" prepare "$work" "$work/options.json" >/dev/null
"${PYTHON:-python3}" -OBS "$here/concrete_replay.py" --observe-supplement "$work"
"$reader" finish "$work" "$work/options.json"
if jq -e 'has("out")' "$work/options.json" >/dev/null; then
    out=$(jq -r '.out' "$work/options.json")
    mkdir -p -- "$(dirname "$out")"
    mkdir -- "$out"
    cp "$work/data/"* "$out/"
fi
