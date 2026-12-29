#!/bin/sh
# Run the independent Rust interpreter and six isolated changes to it.
set -eu
source=$1 assets=$2 bin=$3 work=$4
tree=$work/source
mkdir "$tree" "$work/changed" "$work/scratch"
cp "$source"/Cargo.toml "$source"/Cargo.lock "$tree/"
cp -R "$source/crates" "$source/std" "$tree/"
examples=$tree/crates/makoto-interp/examples
mkdir -p "$examples"
cp "$source/formal/lean/audit/S1/data_full.rs" "$examples/"
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0 CARGO_TARGET_DIR="$tree/target"
run() {
    mkdir "$1"
    (cd "$tree" && cargo run -q --locked --offline -j2 -p makoto-interp --example data_full -- "$1")
}
run "$work/actual"
set -f
while read -r label file cases; do
    output=$work/scratch/$label
    selected=$work/changed/$label
    "$bin" "$source/$file" rust-edit "$assets/full.controls.json" "$label" >"$tree/$file"
    run "$output" </dev/null
    cp "$source/$file" "$tree/$file"
    mkdir "$selected"
    for program in $cases; do
        cp "$output/$program.json" "$output/$program.runs" "$selected/"
        case "$program" in
            int_*) count=$("$bin" "$selected/$program.json" differences "$selected/$program.runs")
                  [ "$count" -gt 0 ] || { echo "Makoto accepted $label" >&2; exit 1; };;
        esac
    done
    echo "Ran changed interpreter $label"
done <"$assets/full.runs"
mkdir "$work/changed/SwappedArms"
"$bin" "$work/actual/option_take.json" swap >"$work/changed/SwappedArms/option_take.json"
cp "$work/actual/option_take.runs" "$work/changed/SwappedArms/"
