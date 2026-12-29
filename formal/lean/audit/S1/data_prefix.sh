#!/bin/sh
# Recheck the 25-module invariant packet or compare its exact saved report.
set -eu
export LC_ALL=C
here=$(CDPATH='' cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fail() { echo "$*" >&2; exit 1; }
usage() {
    echo 'Usage: data_prefix.sh (--work NEW [--checked TRUSTED] | --archive DIR) [--jobs 1|2] [--sources S1_DIR]'
}
work= archive= checked= jobs=2 sources=$here
while [ "$#" -gt 0 ]; do
    case $1 in -h|--help) usage; exit 0;; esac
    [ "$#" -ge 2 ] && [ -n "$2" ] || fail "missing value for $1"
    case $2 in /*) path=$2;; *) path=$PWD/$2;; esac
    case $1 in
        --work) work=$path;;
        --archive) archive=$path;;
        --checked) checked=$path;;
        --jobs) jobs=$2;;
        --sources) sources=$path;;
        *) fail "unknown argument $1";;
    esac
    shift 2
done
case $jobs in 1|2) ;; *) fail 'expected one or two jobs';; esac
if [ -n "$archive" ]; then
    [ -z "$work$checked" ] || fail 'archive comparison takes no checked or work directory'
    work=$tmp/archive
else
    [ -n "$work" ] || fail 'expected --work or --archive'
fi
if [ -n "${S1_DATA_DRIVER:-}" ]; then
    case $S1_DATA_DRIVER in /*) driver=$S1_DATA_DRIVER;; *) driver=$PWD/$S1_DATA_DRIVER;; esac
else
    sh "$here/data_cases/build.sh" "$tmp"
    driver=$tmp/target/debug/s1_data_cases
fi
mkdir "$work"
cd "$work"
plan=$here/data_cases/prefix.plan
audit=$here/data_cases/prefix.lean.in
while read -r level role name path; do
    cp "$sources/$path" "$name.lean"
    echo "$name" >> "$tmp/modules"
    if [ -n "$checked" ] && [ "$role" = prior ]; then
        cmp -s "$name.lean" "$checked/$name.lean" || fail "changed or missing checked parent source $name"
        [ -f "$checked/$name.olean" ] || fail "missing checked parent object $name"
        ln -s "$checked/$name.olean" "$name.olean"
    else
        echo "$level $name" >> "$tmp/jobs"
    fi
done < "$plan"
sort -u "$tmp/modules" > "$tmp/names"
if [ -n "$archive" ]; then
    "$driver" archive "$audit" "$tmp/names" "$archive/report.json"
    exit 0
fi

export LEAN_PATH=$work LEAN_NUM_THREADS=1
export ELAN_TOOLCHAIN=${ELAN_TOOLCHAIN:-$(cat "$here/../../lean-toolchain")}
compile() {
    echo "Checking $1"
    lean -j1 -s131072 -M6800 -DwarningAsError=true -o "$1.olean" "$1.lean" </dev/null
    leanchecker "$1" </dev/null
}
# A level contains only modules whose dependencies are already checked.
pending= previous=
while read -r level name; do
    if [ -n "$pending" ] && [ "$previous" != "$level" ]; then wait "$pending"; pending=; fi
    if [ "$jobs" = 2 ] && [ -z "$pending" ]; then
        compile "$name" &
        pending=$!
    else
        compile "$name"
        if [ -n "$pending" ]; then wait "$pending"; pending=; fi
    fi
    previous=$level
done < "$tmp/jobs"
if [ -n "$pending" ]; then wait "$pending"; fi
lean -j1 -s131072 -M6800 -DwarningAsError=true --stdin < "$audit" > "$tmp/result" 2>&1 ||
    { cat "$tmp/result" >&2; exit 1; }
[ "$(cat "$tmp/result")" = "Audited 105 theorem declarations." ] || fail 'different assumption audit'
cat "$tmp/result"
for label in DoubleDrop ReversedOrder IgnoreFault; do
    src=DataInstance.lean
    if [ "$label" = IgnoreFault ]; then src=DataRelations.lean; fi
    "$driver" prefix "$label" "$src" > "$tmp/candidate"
    read -r lower upper < "$tmp/candidate"
    tail -n +2 "$tmp/candidate" > "$label.lean"
    if lean -j1 -s131072 -M6800 "$label.lean" > "$tmp/log" 2>&1; then
        fail "accepted changed certificate $label"
    fi
    "$driver" errors "$label" "$tmp/log" "$lower" "$upper" || { cat "$tmp/log" >&2; exit 1; }
    echo "Certificate rejected for $label"
done
"$driver" report "$audit" "$tmp/names" > "$tmp/report"
cp "$tmp/report" report.json
