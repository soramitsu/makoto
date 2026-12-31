#!/bin/sh
# Keep model observations outside the Lean build. Only fresh sources reach Lean.
set -eu
[ -z "${BASH_VERSION:-}" ] || set -o posix
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
usage() {
    echo 'usage: retail_seed_audit.sh --evidence DIR --output DIR --lean-bin DIR [--jobs 1..5]'
    echo '       [--snapshot FILE --sail-source FILE --archive DIR]'
    echo '       retail_seed_audit.sh --controls'
}
case ${1:-} in --help|-h) usage; exit 0 ;; esac
work=$(mktemp -d)
work=$(CDPATH='' cd -- "$work" && pwd)
finished=
trap 'status=$?; rm -rf "$work"; [ "$status" = 0 ] || exit "$status"; [ "$finished" = yes ] || exit 1' EXIT
trap 'exit 1' HUP INT TERM
build() {
    mkdir "$work/$1"
    cp -R "$here/$1/src" "$here/$1/Kamotsu.toml" "$work/$1/"
    "${KAMOTSU:-kamotsu}" --package "$work/$1" build >&2 || return 1
    echo "$work/$1/target/debug/$1"
}
reader=${SEED_PROJECT:-$(build seed_project)}
control=0
if [ "$#" = 1 ] && [ "$1" = --controls ]; then
    control=1
else
    if ! "$reader" options "$@" >"$work/options" 2>"$work/error"; then
        cat "$work/error" >&2
        if grep -Fxq 'use --snapshot, --sail-source and --archive together' "$work/error"; then exit 1; fi
        usage >&2
        exit 2
    fi
    evidence=$(jq -r .evidence "$work/options")
    output=$(jq -r .output "$work/options")
    tools=$(jq -r .lean_bin "$work/options")
    jobs=$(jq -r .jobs "$work/options")
    archive=$(jq -r '.archive // empty' "$work/options")
    mkdir "$output"
    output=$(CDPATH='' cd -- "$output" && pwd)
    mkdir "$output/lean"
    "$reader" drivers "$evidence" "$here/seed_project/drivers.json" >/dev/null
fi
checks=${SEED_CHECKS:-$(build seed_checks)}
schedule=${RETAIL_SCHEDULE:-$(build retail_schedule)}
chunks=${SEED_CHUNKS:-$(build seed_chunks)}

draw() {
    "$chunks" "$1" "$2/c0" "$2/c1" "$2/c2" "$2/c3" "$2/c4" "$2/c5" "$2/c6" "$2/c7"
}
render() {
    draw render "$work" >"$work/raw"
    "$reader" unpack "$work" "$work/raw" >/dev/null
    "$checks" table "$work/table" "$work/modules" >"$work/names"
}
trace_report() {
    "$reader" image "$1" "$here/seed_project/images.json" >/dev/null || return 1
    "$schedule" branches "$1" >"$work/calls" || return 1
    set -- "$1" "$work/calls" "$2" "$3"
    i=2
    while [ "$i" -lt 33 ]; do
        set -- "$@" "$work/pc$i"
        i=$((i+1))
    done
    "$trace" report "$@"
}
if [ "$control" = 1 ]; then
    # shellcheck source=seed_project/controls.sh
    . "$here/seed_project/controls.sh"
    finished=yes
    exit 0
fi

# The shared observer talks to Unicorn, the grouped verifier and Sail adapters.
# UNICORN_SDK names the Unicorn folder with include and lib.
observe() {
    sh "$here/vector_segmented.sh" --seed-observe "$@"
}
mode=0
if [ -n "$archive" ]; then
    mode=1
    snapshot=$(jq -r .snapshot "$work/options")
    decoder=$(jq -r .sail_source "$work/options")
    observe "$work" "$evidence" "$output" "$snapshot" "$decoder" "$archive"
else
    observe "$work" "$evidence" "$output"
fi
"$reader" workload "$work" >/dev/null
render
"$schedule" prefixes "$work/table" >"$work/prefixes"
if [ "$mode" = 1 ]; then
    sh "$here/vector_hidden.sh" --dispatch --snapshot "$snapshot" \
        --support "$output/support.json" --output "$work/dispatch" >/dev/null
    trace=${RETAIL_TRACE:-$(build retail_trace)}
    "$reader" recordings "$work" "$archive" >/dev/null
    trace_report "$work/image" "$work/pc0" "$work/pc1" >"$work/fetch"
    "$reader" monitor "$work" "$here" "$archive" >"$work/monitor"
    monitor=${BOOT_MONITOR:-$(build boot_monitor)}
    "$monitor" module "$work/header" "$work/controls" >"$work/boot"
    "$reader" execution "$work" "$here" "$output" >"$work/execution"
fi
"$reader" prepare "$work" "$here" "$mode" >"$work/report"
tools=$(CDPATH='' cd -- "$tools" && pwd)
projection=${MAKOTO_PROJECTION:-$(build projection)}
case "$projection" in /*) ;; *) projection=$PWD/$projection ;; esac
prove() (
    cd "$output/lean" || exit 1
    export LEAN_PATH="$PWD" PATH="$tools:$PATH"
    "$projection" proof-stage "$work/phase$1" "$PWD" >"$work/list$1"
    "$tools/lean" --version >"$work/version$1"
    while IFS= read -r name; do
        echo "Checking $name.lean" >&2
        {
            "$tools/lean" -j1 -s65536 -o "$name.olean" "$name.lean" </dev/null
            "$tools/leanchecker" "$name" </dev/null
        } >"$name.log" 2>&1
    done <"$work/list$1"
    "$projection" proof-check "$work/phase$1" "$work/prints" "$PWD" >"$work/proved$1"
)
prove 0
grep -q '^Lean (version 4\.30\.0,' "$work/version0" || { echo 'requires Lean 4.30.0' >&2; exit 1; }
# Only the sixteen independent batches import the same completed RetailDraw.
index=1
while [ "$index" -le 16 ]; do
    set --
    while [ "$#" -lt "$jobs" ] && [ "$index" -le 16 ]; do
        prove "$index" &
        set -- "$@" "$!"
        index=$((index+1))
    done
    status=0
    for pid do wait "$pid" || status=1; done
    [ "$status" = 0 ] || exit 1
done
prove 17
"$reader" complete "$work" "$output"
finished=yes
