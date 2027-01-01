#!/bin/sh
# Compare the obligations of each changed generator with the original Lean
# program. Then change every generator module in a private copy: the report
# records their digests, so the measurement has to differ.
set -eu
root=$1 assets=$2 bin=$3 work=$4
export LEAN_NUM_THREADS=1 LEAN_PATH="$work/lean"
cd "$work/lean"
ulimit -s "$(ulimit -H -s)"
while read -r label cases; do
    if lean -j1 -s131072 -M6800 --run DataGoalVM.lean "$work/changed/$label" </dev/null >"$label.log" 2>&1; then
        echo "The change $label of the generator was not noticed" >&2
        exit 1
    fi
    "$bin" "$work/changed/$label" contrast "$label.log" "$label" "$cases" >>compared.log ||
        { tail -c 1800 "$label.log" >&2; exit 1; }
done <"$assets/goals.runs"
own=formal/native/raw_runs/goal_changes
copy=$work/source
mkdir "$copy"
(cd "$root" && { sed '/\.txt$/b
/\.sh$/b
s/$/.mkt/' "$own/modules.txt"; echo "$own"; } | tar -cf "$copy.tar" -T -)
tar -xf "$copy.tar" -C "$copy"
"$bin" "$root" goal-production >baseline
unchanged() { "$bin" "$copy" goal-production >again; cmp baseline again; }
unchanged
sed -n '/^toolchain\/obligations\//p' "$root/$own/modules.txt" >modules
while read -r module; do
    printf '\n' >>"$copy/$module.mkt"
    "$bin" "$copy" goal-production </dev/null >modified
    if cmp -s baseline modified; then
        echo "The measurement misses a change of $module" >&2
        exit 1
    else
        test "$?" = 1
    fi
    cp "$root/$module.mkt" "$copy/$module.mkt"
    unchanged
    echo "The measurement notices a change of $module" >>stale.log
done <modules
cat compared.log stale.log
