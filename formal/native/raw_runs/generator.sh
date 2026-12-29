#!/bin/sh
# Build Ukehi and its independent Rust test harness with the production
# preludes. Each changed generator runs only on the directed cases.
set -eu
source=$1 assets=$2 bin=$3 work=$4
tree=$work/source
sh "$assets/prepare_goal.sh" "$source" "$tree"
mkdir "$work/scratch" "$work/changed"
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0 CARGO_TARGET_DIR="$tree/target"
run() {
    mkdir "$1"
    (cd "$tree" && cargo run -q --locked --offline -j2 -p ukehi --example data_goal -- "$@")
}
run "$work/generated"
while read -r label file cases; do
    test -n "$cases"
    output=$work/scratch/$label
    selected=$work/changed/$label
    "$bin" "$source/$file" rust-edit "$assets/goals.controls.json" "$label" >"$tree/$file"
    run "$output" directed </dev/null
    cp "$source/$file" "$tree/$file"
    mkdir "$selected"
    "$bin" "$output" changed-goals "$work/generated" "$selected"
    echo "Ran changed Ukehi $label"
done <"$assets/goals.runs"
