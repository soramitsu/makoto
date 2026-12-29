#!/bin/sh
# Compare the production interpreter and changed validators. The extra
# disjointness harness runs only on the three loan families.
set -eu
family=$1 source=$2 assets=$3 bin=$4 driver=$5 work=$6
case "$family" in
    values) example=data_call batches=100 suffix=;;
    loans) example=data_loan batches=60 suffix=-duty;;
    slices) example=data_slice batches=100 suffix=-duty;;
    vectors) example=data_vec batches=80 suffix=-duty;;
    *) exit 1;;
esac
tree=$work/source
mkdir "$tree" "$work/changed" "$work/scratch"
cp "$source"/Cargo.toml "$source"/Cargo.lock "$tree/"
cp -R "$source/crates" "$source/std" "$tree/"
examples=$tree/crates/makoto-interp/examples
s1=$source/formal/lean/audit/S1
mkdir -p "$examples"
cp "$s1/data_call.rs" "$examples/"
if [ -n "$suffix" ]; then
    mkdir -p "$tree/crates/ukehi/examples" "$tree/formal/lean/Makoto"
    cp "$s1/$example.rs" "$examples/"
    cp "$s1/data_duty.rs" "$tree/crates/ukehi/examples/"
    cp "$source/formal/lean/Makoto/Prelude.lean" "$tree/formal/lean/Makoto/"
fi
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0 CARGO_TARGET_DIR="$tree/target"
run() {
    mkdir "$1"
    (cd "$tree" && cargo run -q -j1 --locked --offline -p makoto-interp --example "$example" -- "$1" "$family" "$2")
}
run "$work/generated" "$batches"
if [ -n "$suffix" ]; then
    (cd "$tree" && cargo run -q -j1 --locked --offline -p ukehi --example data_duty -- "$work/generated")
fi
file=crates/makoto-validate/src/validate.rs
while read -r mode label cases; do
    output=$work/scratch/$label
    selected=$work/changed/$label
    mkdir "$selected"
    case "$mode" in
        validator)
            "$driver" validator "$family" "$assets/plans.json" "$label" "$source/$file" >"$tree/$file"
            run "$output" 0 </dev/null
            cp "$source/$file" "$tree/$file"
            "$bin" "$output" select-cases "$work/generated" "$selected" "$cases"
            echo "Ran changed validator $label";;
        record)
            name=case_$cases.accepted
            "$bin" "$work/generated" "pack$suffix" "$name" >"$output.before"
            "$driver" record "$family" "$assets/plans.json" "$label" "$output.before" >"$output.after"
            "$bin" "$selected" "unpack$suffix" "$name" "$output.after";;
        *) exit 1;;
    esac
done <"$assets/$family.runs"
