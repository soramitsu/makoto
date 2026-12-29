#!/bin/sh
# Cargo builds a private copy of the same Rust workspace for each
# experiment. Keep the independent interpreter and its Rust examples.
set -eu
kind=$1 source=$2 bin=$3 work=$4 prior=$5
s1=$source/formal/lean/audit/S1
exec_rs=crates/makoto-interp/src/exec.rs
example=crates/makoto-interp/examples
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0
stage() {
    mkdir "$1"
    cp "$source"/Cargo.toml "$source"/Cargo.lock "$1/"
    cp -R "$source/crates" "$source/std" "$1/"
    mkdir -p "$1/$example"
    cp "$s1/raw_observe.rs" "$1/$example/control_observer.rs"
}
run() {
    (cd "$1" && CARGO_TARGET_DIR=$1/target cargo run -q --locked --offline --jobs 2 \
        -p makoto-interp --example "$2" -- "$3") >"$1/run.log" 2>&1 ||
        { tail -c 2500 "$1/run.log" >&2; exit 1; }
}
control=$work/source
if [ "$kind" = data ]; then
    for test in previous actual; do
        tree=$work/$test-source
        stage "$tree"
        cp "$s1/raw_data.rs" "$tree/$example/"
        if [ "$test" = previous ]; then cp "$prior" "$tree/$exec_rs"; fi
        mkdir "$work/$test"
        run "$tree" raw_data "$work/$test"
    done
    control=$work/control-source
    prior=$source/$exec_rs
fi
stage "$control"
"$bin" "$prior" instrument >"$control/$exec_rs"
mkdir "$work/observed"
run "$control" control_observer "$work/observed"
cp "$control/run.log" "$work/observed/rust.txt"
"$bin" "$work/observed" materialize >/dev/null
