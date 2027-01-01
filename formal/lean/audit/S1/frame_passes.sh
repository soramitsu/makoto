#!/usr/bin/env bash
# Run after the comparison of verdicts in frame_raw.sh. Record all live
# frames before each pass in a private copy of the interpreter.
set -euo pipefail
[[ $# == 5 ]] || { echo "usage: $0 SOURCE OBSERVERS LEAN_TREE LOGS NEW_WORK" >&2; exit 2; }
root=$1 own=$2 tree=$3 logs=$4 work=$5
fail() { echo "$*" >&2; exit 1; }
# The bash of macOS goes on after a false [[ ]], so every one has its own exit.
lines() { awk 'END { print NR }' "$1"; }
mkdir "$work"
work=$(cd "$work" && pwd -P)
audit=$root/formal/lean/audit/NativeProof/production
interp=$root/toolchain/interp
. "$audit/tools.sh"
seed=$(production_seed)
export MAKOTO_SEED=$seed
core=$logs/core/frame
observer() { sh "$audit/build.sh" "$@" >&2; }

# The only change of the interpreter is one inserted call.
sh "$own/interp_change.sh" passes "$interp/int_exec.mkt" > "$work/int_exec.mkt"
[[ $(diff "$interp/int_exec.mkt" "$work/int_exec.mkt" | grep -c '^[<>]') == 1 ]] || fail "more than one line of int_exec.mkt changed"
cp "$own/frame_rows.mkt" "$work/frame_rows.mkt"
traced() { observer "$audit/kernel_runner.mkt" "$@" "int_exec=$work/int_exec" "frame_rows=$work/frame_rows"; }
traced "$work/observe"
if [[ -z ${FRAME_SLOTS:-} ]]; then
    FRAME_SLOTS=$work/slots
    observer "$own/frame_slots.mkt" "$FRAME_SLOTS"
fi
"$FRAME_SLOTS" code "$core" > "$work/code"
[[ $(lines "$work/code") == 4 ]] || fail "expected the code of four functions"

compare() {
    local inputs=$1 dest=$2 rows passes
    mkdir "$dest"
    "$work/observe" "$core" "$inputs/requests" > "$dest/output" 2> "$dest/rows"
    # The unchanged interpreter gave these answers.
    cmp "$dest/output" "$inputs/observed"
    LEAN_PATH="$tree" lean -j1 -s131072 -M4200 -DwarningAsError=true --run \
        "$logs/core/frame_passes.lean.inc" "$inputs/requests" "$dest/rows" "$work/code" "$dest/summary" \
        > "$dest/lean" 2> "$dest/returned" || { tail -n 3 "$dest/returned" >&2; exit 1; }
    cmp "$dest/returned" "$inputs/observed"
    cmp "$dest/rows" "$dest/lean"
    [[ -s $dest/rows ]] || fail "no rows"
    read -r rows passes < "$dest/summary"
    [[ $rows == $(lines "$dest/rows") ]] || fail "Lean compared $rows rows only"
    echo "Matched $rows pre-pass rows on $(lines "$inputs/requests") calls and $passes passes of the driver. Refused $((2 * rows)) edits."
}
compare "$logs" "$work/controls"
if [[ -d $logs/release ]]; then compare "$logs/release" "$work/release"; fi

# A copy or loan of an array in a block of its own leaves all answers and
# counts of statements as they are. The rows have to differ.
edit=$work/changed
mkdir "$edit"
sh "$own/interp_change.sh" separate "$interp/int_state.mkt" > "$edit/int_state.mkt"
traced "$edit/observe" "int_state=$edit/int_state"
"$edit/observe" "$core" "$logs/requests" > "$edit/output" 2> "$edit/rows"
cmp "$edit/output" "$logs/observed"
[[ $(lines "$edit/rows") == $(lines "$work/controls/rows") ]] || fail "the separate copies changed the number of passes"
changed=$(paste "$edit/rows" "$work/controls/rows" | awk -F '\t' '$1 != $2 {n++} END {print n+0}')
(( changed > 0 )) || fail "missed a separate copy of a shared block"
echo "Separate copies preserved the answers but changed $changed pre-pass rows."
if LEAN_PATH="$tree" lean -j1 -s131072 -M4200 -DwarningAsError=true --run \
        "$logs/core/frame_passes.lean.inc" "$logs/requests" "$edit/rows" "$work/code" "$edit/summary" \
        > "$edit/lean" 2> "$edit/rejection"; then
    echo 'The separate copies unexpectedly passed trace replay.' >&2
    exit 1
fi
grep -Fqx 'uncaught exception: pre-pass replay failed' "$edit/rejection" || {
    tail -n 3 "$edit/rejection" >&2
    exit 1
}
echo 'Replay rejected the separate copies.'
