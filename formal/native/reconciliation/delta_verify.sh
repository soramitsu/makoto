#!/bin/sh
# Rebuild the pinned Delta proof from local Lean sources. Archive files
# contribute only data, never executable tools or compiled Lean modules.
set -eu
usage() {
    echo 'usage: delta_verify.sh --archive DIR --output DIR --lean-bin DIR [--induction]'
}
invalid() { usage >&2; exit 2; }
archive='' output='' tools='' induction=0
while test "$#" -gt 0; do
    case $1 in
        --help|-h) usage; exit 0 ;;
        --induction) induction=1; shift; continue ;;
        --archive|--output|--lean-bin)
            test "$#" -gt 1 || invalid
            flag=$1 value=$2; shift 2 ;;
        --archive=*|--output=*|--lean-bin=*)
            flag=${1%%=*} value=${1#*=}; shift ;;
        *) invalid ;;
    esac
    test -n "$value" || invalid
    case $value in /*) path=$value ;; *) path=$PWD/$value ;; esac
    case $flag in
        --archive) archive=$path ;;
        --output) output=$path display=$value ;;
        --lean-bin) tools=$path ;;
    esac
done
test -n "$archive" && test -n "$output" && test -n "$tools" || invalid
if test -e "$output" || test -L "$output"; then echo 'use a fresh output directory' >&2; exit 2; fi
test -x "$tools/lean" && test -x "$tools/leanchecker" || invalid
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
work=$(CDPATH='' cd -- "$work" && pwd)

tool() {
    mkdir "$work/$1"
    cp -R "$here/$1/src" "$here/$1/Kamotsu.toml" "$work/$1/"
    "${KAMOTSU:-kamotsu}" --package "$work/$1" build >&2
    echo "$work/$1/target/debug/$1"
}
rows=${MAKOTO_DELTA_ROWS:-$(tool delta_rows)}
series=${MAKOTO_PROOF_SERIES:-$(tool proof_series)}
catalog=$here/proof_series/derivations.json

# Keep the benchmark's independent source generators in their host.
MAKOTO_DELTA_ROWS="$rows" "${PYTHON:-python3}" -OB "$here/carry_run.py" --delta-source --archive "$archive" >&2
"$rows" delta-project "$here" "$archive" >"$work/projected"
"$rows" delta-sources "$work/projected" >"$work/sources"
mkdir -p "$(dirname "$output")"
mkdir "$output"
output=$(CDPATH='' cd -- "$output" && pwd)

compile() {
    "$rows" delta-stage "$work/sources" "$output" >"$work/modules"
    (
        cd "$output"
        export LEAN_PATH="$output" PATH="$tools:$PATH"
        "$tools/lean" --version >"$work/version"
        while IFS= read -r name; do
            echo "Checking $name.lean" >&2
            {
                "$tools/lean" -j1 -s65536 -o "$name.olean" "$name.lean" </dev/null
                "$tools/leanchecker" "$name" </dev/null
            } >"$name.log" 2>&1
        done <"$work/modules"
    )
}

derive() {
    "$series" derive "$1" "$catalog" "$work/sources" "$work/meta" "$output" >"$work/result"
    "$rows" delta-report "$work/result" >"$work/report"
    cp "$work/report" "$output/$2"
}
compile
"$rows" delta-metadata "$work/projected" "$work/version" "$output/Headroom.log" >"$work/meta"
derive delta report.json
if test "$induction" = 1; then
    "$rows" induction-sources "$here" >"$work/sources"
    compile
    "$rows" induction-metadata "$output/report.json" "$work/version" >"$work/meta"
    derive induction adaptive-induction.json
    "$rows" induction-summary "$work/result" "$display"
else
    "$rows" delta-summary "$work/result"
fi
