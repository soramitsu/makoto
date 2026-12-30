#!/bin/sh
# Compare the guarded Sail recording with a separately compiled Lean executor.
# The archive supplies data only. All executables are built from local inputs.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd -P)
usage() {
    echo 'usage: step_replay.sh --evidence DIR --output DIR --lean-bin DIR --snapshot FILE --sail-source FILE'
    echo '       (--archive DIR | --runtime DIR --gmp DIR) [--jobs 1..5] [--correspondence]'
    echo '       step_replay.sh --controls'
}
case ${1:-} in --help|-h) usage; exit 0 ;; esac
work=$(mktemp -d)
work=$(CDPATH='' cd -- "$work" && pwd -P)
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
build() {
    mkdir "$work/$1"
    cp -R "$here/$1/src" "$here/$1/Kamotsu.toml" "$work/$1/"
    "${KAMOTSU:-kamotsu}" --package "$work/$1" build >&2
    echo "$work/$1/target/debug/$1"
}
project=${STEP_PROJECT:-$(build step_project)}
control=0
if [ "$#" = 1 ] && [ "$1" = --controls ]; then
    control=1
elif ! "$project" options "$@" >"$work/options" 2>"$work/error"; then
    cat "$work/error" >&2
    if grep -q 'supply either' "$work/error"; then exit 1; fi
    usage >&2
    exit 2
fi
get_boot() {
    image="$1/niuepay-vector/chain/measure"
    caller=${VECTOR_CHECKS:-$(build vector_checks)}
    "$caller" canonical "$image" >/dev/null
    trials=${VECTOR_TRIALS:-$(build vector_trials)}
    packets=${SAIL_PACKETS:-$(build sail_packets)}
    "$trials" retail >"$work/wire"
    "$packets" retail-boot "$image" "$work/wire" >"$work/boot"
    "$project" boot "$work/boot" >/dev/null
}
if [ "$control" = 0 ]; then
    evidence=$(jq -r .evidence "$work/options")
    output=$(jq -r .output "$work/options")
    lean=$(jq -r .lean_bin "$work/options")
    jobs=$(jq -r .jobs "$work/options")
    snapshot=$(jq -r .snapshot "$work/options")
    decoder=$(jq -r .sail_source "$work/options")
    archive=$(jq -r '.archive // empty' "$work/options")
    get_boot "$evidence"
    mkdir -m 700 "$output"
    output=$(CDPATH='' cd -- "$output" && pwd -P)
fi
checks=${STEP_CONTROLS:-$(build step_controls)}
archive_reader=${STEP_ARCHIVE:-$(build step_archive)}
export STEP_PROJECT="$project" STEP_CONTROLS="$checks"
if [ "$control" = 1 ]; then
    entry=${ENTRY_PIECES:-$(build entry_pieces)}
    # shellcheck source=step_project/controls.sh
    . "$here/step_project/controls.sh"
    exit 0
fi

# Live replay stages a pinned model, instruments its authenticated sources,
# then records exactly one execution. Archive replay skips this block.
if [ -z "$archive" ]; then
    runtime=$(jq -r .runtime "$work/options")
    gmp=$(jq -r .gmp "$work/options")
    model=$output/model
    mkdir "$model" "$work/compressed"
    stage=${SAIL_SNAPSHOT:-$(build sail_snapshot)}
    "$stage" snapshot "$snapshot" "$work/compressed"
    gzip -dc "$work/compressed/armv9.c.gz" >"$work/raw"
    "$stage" model "$work/raw" "$model"
    "$stage" runtime "$runtime" "$model"
    cp "$here/vector_sail.c" "$here/vector_trace.h" "$here/step_stream.h" "$model/"
    "$checks" segmented "$model/rts.c" >"$work/segmented"
    "$checks" instrument "$here/vector_continuous.h" "$model/vector_sail.c" \
        "$model/vector_trace.h" "$work/segmented" >"$work/edits"
    "$project" instrument "$work" "$work/edits" >/dev/null
    cp "$work/header" "$model/vector_continuous.h"
    cp "$work/runtime" "$model/rts.c"
    sh "$here/heap_sources/build.sh" "$model" "$gmp"
    "$project" model "$model" >"$work/model"
    archive=$output/run
    mkdir "$archive"
    i=0
    while [ "$i" -lt 33 ]; do mkdir "$archive/$i"; i=$((i+1)); done
    (cd "$archive" && "$model/sail-steps" <"$work/boot" >control.bin 2>steps.log)
fi

# Preserve the final component for the no-follow directory open.
parent=$(CDPATH='' cd -- "$(dirname "$archive")" && pwd -P)
run=$work/run
"$archive_reader" freeze "$parent/$(basename "$archive")" "$run" >"$work/files"
monitor=${HEAP_MONITOR:-$(build heap_monitor)}
heap=${HEAP_WITNESSES:-$(build heap_witnesses)}
"$project" samples >"$work/samples"
"$monitor" decode "$run/heap.bin" "$run/heap-counts.bin" "$work/samples" >"$work/counts"
"$heap" prepare "$run/heap.bin" 20069980 "$work" "$run" first >"$work/heap-plan"
"$project" sources "$work" "$here" >"$work/sources"
retail=$output/retail
sh "$here/retail_seed_audit.sh" --evidence "$evidence" --output "$retail" --lean-bin "$lean" \
    --jobs "$jobs" --snapshot "$snapshot" --sail-source "$decoder" --archive "$run"
"$project" expected "$retail/checked.json" >"$work/expected"
cp "$retail/report.json" "$work/seed"
tools=$(CDPATH='' cd -- "$lean" && pwd -P)
projection=${MAKOTO_PROJECTION:-$(build projection)}
case "$projection" in /*) ;; *) projection=$PWD/$projection ;; esac
prove() (
    cd "$retail/lean" || exit 1
    export LEAN_PATH="$PWD" PATH="$tools:$PATH"
    "$projection" proof-stage "$work/${1}sources" "$PWD" >"$work/list"
    "$tools/lean" --version >"$work/${1}version"
    while IFS= read -r name; do
        echo "Checking $name.lean" >&2
        {
            "$tools/lean" -j1 -s65536 -o "$name.olean" "$name.lean" </dev/null
            "$tools/leanchecker" "$name" </dev/null
        } >"$name.log" 2>&1
    done <"$work/list"
    "$projection" proof-check "$work/${1}sources" "$work/${1}prints" "$PWD" >"$work/${1}proved"
)
prove ''
"$project" verified "$work" >"$work/verified"
sh "$here/step_project/runner.sh" compile "$tools" "$retail/lean" "$work/sources"
sh "$here/step_project/runner.sh" execute "$retail/lean/check-steps" "$run" "$work"

if jq -e .correspondence "$work/options" >/dev/null; then
    entry=${ENTRY_PIECES:-$(build entry_pieces)}
    "$project" sites "$retail/support.json" >"$work/sites"
    sh "$here/sail_correspondence.sh" --proof-inputs "$decoder" "$snapshot" "$work/sites" >"$work/branch"
    "$project" sizes "$run" >"$work/sizes"
    "$entry" slices "$work/sizes" "$run/instructions.bin" >"$work/slices"
    "$project" pieces "$work" "$run" >"$work/positions"
    head -c 5416 "$work/boot" >"$work/pointer"
    i=0
    while [ "$i" -le 32 ]; do
        dir="$work/$i"
        set -- "$i" "$(cat "$dir/index")" "$work/pointer" "$dir/closing" "$run/$i/pc.bin" "$dir/packet"
        if [ "$i" != 0 ]; then set -- "$@" "$dir/opening"; fi
        "$entry" piece "$@" >"$dir/observed"
        i=$((i+2))
    done
    "$project" entries "$work" "$here" >"$work/observations"
    "$entry" summary "$work/observations" >"$work/entry"
    "$project" branch "$work" >"$work/branch-sources"
    prove branch-
    "$project" correspondence "$work" >"$work/correspondence"
fi
"$project" complete "$work" "$output"
