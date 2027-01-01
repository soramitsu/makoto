#!/usr/bin/env bash
# Compare the slot functions of toolchain/interp with checked Lean examples.
# FRAME_SLOTS can name a finished build of observers/frame_slots.mkt.
set -euo pipefail
[[ $# == 4 ]] || { echo "usage: $0 SOURCE OBSERVERS LEAN_TREE NEW_WORK" >&2; exit 2; }
root=$1 own=$2 tree=$3 work=$4
fail() { echo "$*" >&2; exit 1; }
# The bash of macOS goes on after a false [[ ]], so every one has its own exit.
lines() { awk 'END { print NR }' "$1"; }
mkdir "$work"
work=$(cd "$work" && pwd -P)
interp=$root/toolchain/interp
. "$root/formal/lean/audit/NativeProof/production/tools.sh"
seed=$(production_seed)
export MAKOTO_SEED=$seed
observer() {
    sh "$root/formal/lean/audit/NativeProof/production/build.sh" "$own/frame_slots.mkt" "$@" >&2
}
production_kernel_core "$work/core"
if [[ -n ${FRAME_SLOTS:-} ]]; then
    echo 'Trusting the supplied slot observer.'
else
    FRAME_SLOTS=$work/actual
    observer "$FRAME_SLOTS"
fi

LEAN_PATH="$tree" lean -j1 --stdin > "$work/values" <<'LEAN'
import FrameFlatControls
#eval NativeProof.Frames.Flat.Controls.rows.forM fun row => IO.println row
LEAN
[[ $(lines "$work/values") == 94 ]] || fail "Lean did not print 94 slot cases"
"$FRAME_SLOTS" values "$work/core" > "$work/values.actual"
cmp "$work/values" "$work/values.actual"
LEAN_PATH="$tree" lean -j1 --stdin > "$work/owners" <<'LEAN'
import FrameHeapControls
#eval NativeProof.Frames.Storage.Memory.Samples.rows.forM fun row => IO.println row
LEAN
[[ $(lines "$work/owners") == 192 ]] || fail "Lean did not print 192 ownership cases"
"$FRAME_SLOTS" owners "$work/core" > "$work/owners.actual"
cmp "$work/owners" "$work/owners.actual"
echo 'Matched 94 slot cases and 192 ownership cases of the interpreter and the Lean model.'

# changed CHANGE MODULE: build with one changed module.
changed() {
    mkdir "$work/$1"
    sh "$own/interp_change.sh" "$1" "$interp/$2.mkt" > "$work/$1/$2.mkt"
    if cmp -s "$interp/$2.mkt" "$work/$1/$2.mkt"; then fail "the change $1 left $2.mkt as it was"; fi
    observer "$work/$1/slots" "$2=$work/$1/$2"
    "$work/$1/slots" values "$work/core" > "$work/$1/values"
    [[ $(lines "$work/$1/values") == 94 ]] || fail "the change $1 lost slot cases"
}
differs() { paste -d '\t' "$1" "$2" | awk -F '\t' '$1 != $2 {n++} END {print n+0}'; }
# A copy and a loan that add no holder. The next write changes the copy.
changed missing int_state
rows=$(differs "$work/values" "$work/missing/values")
(( rows > 0 )) || fail 'missed a snapshot without a holder'
echo "A missing holder changed $rows of the 94 slot cases."
# A write that ignores the other holders.
changed inplace int_heap
rows=$(differs "$work/values" "$work/inplace/values")
(( rows > 0 )) || fail 'missed a write to a block with other holders'
echo "A write in place in spite of other holders changed $rows of the 94 slot cases."
# A copy in a block of its own has the same values. Only the counts differ.
changed separate int_state
cmp "$work/values" "$work/separate/values"
"$work/separate/slots" owners "$work/core" > "$work/separate/owners"
[[ $(lines "$work/separate/owners") == 192 ]] || fail "the separate copy lost ownership cases"
rows=$(differs "$work/owners" "$work/separate/owners")
(( rows > 0 )) || fail 'missed a separate copy of a shared block'
echo "A separate copy kept all values and changed $rows of the 192 ownership cases."
