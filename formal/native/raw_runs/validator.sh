#!/bin/sh
# Generate the earlier scalar programs and the independent validator batches.
set -eu
source=$1 assets=$2 bin=$3 work=$4
tree=$work/source
mkdir "$tree" "$work/changed" "$work/scratch"
cp "$source"/Cargo.toml "$source"/Cargo.lock "$tree/"
cp -R "$source/crates" "$source/std" "$tree/"
examples=$tree/crates/makoto-interp/examples
mkdir -p "$examples"
s1=$source/formal/lean/audit/S1
cp "$s1/data_full.rs" "$s1/data_static.rs" "$examples/"
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0 CARGO_TARGET_DIR="$tree/target"
run() {
    name=$1
    shift
    mkdir "$1"
    (cd "$tree" && cargo run -q --locked --offline -j2 -p makoto-interp --example "$name" -- "$@")
}
run data_full "$work/earlier"
run data_static "$work/generated"
file=crates/makoto-validate/src/validate.rs
while read -r label cases; do
    output=$work/scratch/$label
    selected=$work/changed/$label
    "$bin" "$source/$file" rust-edit "$assets/static.controls.json" "$label" >"$tree/$file"
    if [ "$label" = SpelledPaths ]; then run data_static "$output" </dev/null
    else run data_static "$output" directed </dev/null; fi
    cp "$source/$file" "$tree/$file"
    mkdir "$selected"
    "$bin" "$output" select "$work/generated" "$selected" "$cases"
    echo "Ran changed validator $label"
done <"$assets/static.runs"
name=case_join_agree.accepted
prefix=$work/generated/$name
for label in Answer Steps LostDrop; do
    dest=$work/changed/$label
    mkdir "$dest"
    if [ "$label" = LostDrop ]; then
        cp "$prefix.seen" "$dest/"
        "$bin" "$prefix.json" altered "$prefix.seen" "$label" >"$dest/$name.json"
    else
        cp "$prefix.json" "$dest/"
        "$bin" "$prefix.json" altered "$prefix.seen" "$label" >"$dest/$name.seen"
    fi
done
