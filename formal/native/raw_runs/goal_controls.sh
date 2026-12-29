#!/bin/sh
# Re-run each changed generator's observations against the original Lean
# program and check its stale manifest separately, using the disposable copy.
set -eu
source=$1 assets=$2 bin=$3 work=$4
export LEAN_NUM_THREADS=1 LEAN_PATH="$work/lean"
cd "$work/lean"
ulimit -s "$(ulimit -H -s)"
"$bin" "$source" goal-inputs "$assets" >baseline
check_copy() {
    "$bin" "$source" goal-inputs "$assets" "$work/source" >copy
    cmp baseline copy
}
check_copy
while read -r label file cases; do
    if lean -j1 -s131072 -M6800 --run DataGoalVM.lean "$work/changed/$label" </dev/null >"$label.log" 2>&1; then
        echo "Ukehi change $label was not noticed" >&2
        exit 1
    fi
    "$bin" "$work/changed/$label" contrast "$label.log" "$label" "$cases" >>compared.log ||
        { tail -c 1800 "$label.log" >&2; exit 1; }
    "$bin" "$source/$file" rust-edit "$assets/goals.controls.json" "$label" >"$work/source/$file"
    "$bin" "$source" goal-inputs "$assets" "$work/source" >modified
    if cmp -s baseline modified; then
        echo "Archive accepted changed Ukehi $label" >&2
        exit 1
    else
        test "$?" = 1
    fi
    cp "$source/$file" "$work/source/$file"
    check_copy
    echo "Archive check refused changed Ukehi $label" >>stale.log
done <"$assets/goals.runs"
cat compared.log stale.log
