#!/usr/bin/env bash
# Run after the independent Rust comparison in frame_raw.sh. Capture
# all live frames before each pass in a private diagnostic interpreter.
set -euo pipefail
[[ $# == 4 ]] || { echo "usage: $0 SOURCE LEAN_TREE LOGS NEW_WORK" >&2; exit 2; }
root=$1 tree=$2 logs=$3 work=$4
mkdir "$work"
src=$root/crates/makoto-interp/src
adapter=$root/crates/kamotsu/examples/native_kernel_audit.rs
kernel=$root/crates/kamotsu/src/native_proof/kernel.mkt
mkdir -p "$work/original" "$work/examples" "$work/src/native_proof"
cp -R "$src/." "$work/original/"
cp "$adapter" "$work/examples/"
cp "$kernel" "$work/src/native_proof/"
if [[ -n ${FRAME_PASS_DEPS:-} ]]; then
    deps=$(cd "$FRAME_PASS_DEPS" && pwd -P)
    echo 'Trusting the supplied Rust libraries for the per-pass comparison.'
else
    (cd "$root" && CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0 cargo build \
        --offline --locked -p makoto-front -p makoto-interp --target-dir "$work/target")
    deps=$work/target/debug/deps
fi

shopt -s nullglob
libraries() {
    local name
    local -a files
    args=()
    for name in "$@"; do
        files=("$deps"/lib"$name"-*.rlib)
        [[ ${#files[@]} == 1 ]] || { echo "expected one $name library in $deps" >&2; exit 1; }
        args+=(--extern "$name=${files[0]}")
    done
}

diagnostic() {
    local dst=$1
    libraries makoto_base makoto_core makoto_validate num_bigint num_traits serde_json
    rustc --edition 2024 -D warnings --crate-type lib --crate-name makoto_interp \
        -L "dependency=$deps" "${args[@]}" "$dst/src/lib.rs" -o "$dst/libmakoto_interp.rlib"
    libraries makoto_front makoto_core serde_json serde
    rustc --edition 2024 -D warnings --crate-name observed_kernel \
        -L "dependency=$deps" "${args[@]}" --extern "makoto_interp=$dst/libmakoto_interp.rlib" \
        "$work/examples/native_kernel_audit.rs" -o "$dst/observe"
    "$dst/observe" --core > "$dst/core"
    cmp "$dst/core" "$logs/core/frame"
}

base=$work/baseline
mkdir "$base"
cp -R "$work/original" "$base/src"
[[ $(grep -Fc 'let depth = frames.len() + folds.depth();' "$work/original/exec.rs") == 1 ]]
sed '/let depth = frames.len() + folds.depth();/i\
            assert_eq!(folds.depth(), 0);\
            observe_pass(self.steps, frames);
' "$work/original/exec.rs" > "$base/src/exec.rs"
cat "$logs/core/frame_passes.rs.in" >> "$base/src/exec.rs"
diagnostic "$base"

compare() {
    local inputs=$1 dest=$2
    mkdir "$dest"
    "$base/observe" < "$inputs/requests" > "$dest/output" 2> "$dest/rust"
    cmp "$dest/output" "$inputs/observed"
    LEAN_PATH="$tree" lean -j1 -s131072 -M4200 -DwarningAsError=true --run \
        "$logs/core/frame_passes.lean.inc" "$inputs/requests" "$dest/rust" \
        > "$dest/lean" 2> "$dest/returned" || { tail -n 3 "$dest/returned" >&2; exit 1; }
    cmp "$dest/returned" "$inputs/observed"
    cmp "$dest/rust" "$dest/lean"
    [[ -s $dest/rust ]]
    local rows
    rows=$(wc -l < "$dest/rust")
    echo "Matched $rows pre-pass rows on $(wc -l < "$inputs/requests") calls. Refused $((2 * rows)) edits."
}
compare "$logs" "$work/controls"
if [[ -d $logs/release ]]; then compare "$logs/release" "$work/release"; fi

# A plain clone skips promotion to shared storage. All twelve final
# answers and counters must stay unchanged, but the trace must differ.
edit=$work/changed
mkdir "$edit"
cp -R "$base/src" "$edit/"
[[ $(grep -Fc 'Some(self.snapshot())' "$base/src/value.rs") == 1 ]]
sed 's/Some(self.snapshot())/Some(self.clone())/' "$base/src/value.rs" > "$edit/src/value.rs"
diagnostic "$edit"
"$edit/observe" < "$logs/requests" > "$edit/output" 2> "$edit/rust"
cmp "$edit/output" "$logs/observed"
[[ $(wc -l < "$edit/rust") == "$(wc -l < "$work/controls/rust")" ]]
changed=$(paste "$edit/rust" "$work/controls/rust" | awk -F '\t' '$1 != $2 {n++} END {print n+0}')
(( changed > 0 ))
echo "The changed shared loan preserved the answers but changed $changed pre-pass rows."
if LEAN_PATH="$tree" lean -j1 -s131072 -M4200 -DwarningAsError=true --run \
        "$logs/core/frame_passes.lean.inc" "$logs/requests" "$edit/rust" \
        > "$edit/lean" 2> "$edit/rejection"; then
    echo 'The altered loan unexpectedly passed trace replay.' >&2
    exit 1
fi
grep -Fqx 'uncaught exception: pre-pass replay failed' "$edit/rejection" || {
    tail -n 3 "$edit/rejection" >&2
    exit 1
}
echo "Replay rejected the changed loan."

diff -r "$src" "$work/original"
cmp "$adapter" "$work/examples/native_kernel_audit.rs"
cmp "$kernel" "$work/src/native_proof/kernel.mkt"
