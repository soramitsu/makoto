#!/bin/bash
# Activate the Python environment from scaling/requirements.txt first.
set -eu
cd "$(dirname "$0")/.."
unset PYTHONPATH
work=$(mktemp -d)
printf 'Sources and measurements in %s\n' "$work"
src="$work/current/crates/makoto-learn/src"
runner="$work/current/examples/learn-minimize/scaling"
old="$work/previous"
prior="$work/range14"
mkdir -p "$src/minimize" "$runner/plateau"
cp ../../../crates/makoto-learn/src/minimize.rs "$src/"
cp ../../../crates/makoto-learn/src/minimize/block.rs "$src/minimize/"
patch -d "$src" -F0 -p1 < regions/previous.patch
patch -d "$src" -F0 -p1 < ridge6/previous.patch
patch -d "$src" -F0 -p1 < bend8/previous.patch
cp -R "$src" "$old"
patch -d "$old" -F0 -p1 < trough7/previous.patch
cp -R "$old" "$prior"
patch -d "$prior" -F0 -p1 < horizon5/previous.patch
# Keep the new search decisions and restore the previous step conversions.
cp -R "$src" "$work/policy"
patch -d "$work/policy" -F0 -p1 < trough7/policy.patch
cp *.py *.rs "$runner/"
cp -R crossing reconsider range14 horizon5 "$runner/"
cp plateau/target.rs "$runner/plateau/"
# Repeat the rejected decision rules on the first sample of new instances.
cp -R "$work/current" "$work/pilot"
patch -d "$work/pilot/crates/makoto-learn/src" -F0 -p1 < trough7/pilot.patch
python "$work/pilot/examples/learn-minimize/scaling/paired.py" --previous "$old" \
    --workers 4 --scaled --functions 16 --dimensions 320 640 --instances $(seq 3001 3100) \
    --out "$work/pilot.csv"
cd "$runner"
python reconsider_paths.py --study trough7 --previous "$old" --out "$work/paths.csv"
python reconsider_trials.py --study trough7 --previous "$old" --out "$work" --workers 7 \
    replay640 scaled640 extension640 extension320 fresh independent holdout separate \
    extra640 extra320 other family fixed scaled live64 sphere64 short live256
python reconsider_trials.py --study trough7 --previous "$old" --out "$work" --workers 1 \
    serial64 serial128 serial256
python target_time.py --study trough7 --pairs 24 --previous "$old" --out "$work/target.csv"
python overhead.py --previous "$old" --check-inputs
for layout in normal swap
do
    flag=""
    if [ "$layout" = swap ]; then flag="--reverse-layout"; fi
    for kind in overhead prior-overhead vary cold pressure overflow single retry-overhead \
                policy-overhead
    do
        extra=""
        count=2
        source=$old
        case "$kind" in
            overhead) count=3 ;;
            prior-overhead) source=$prior; count=3 ;;
            vary) extra="--vary-dimensions" ;;
            cold) extra="--collide-dimensions" ;;
            pressure) extra="--evict-dimensions" ;;
            overflow) extra="--overflow-dimensions" ;;
            single) extra="--single-unit" ;;
            policy-overhead) source="$work/policy" ;;
        esac
        for i in $(seq 1 "$count")
        do
            python overhead.py --previous "$source" --short-batches $flag $extra \
                --out "$work/$kind-$layout-$i.csv"
        done
    done
done
python trough7.py "$work" --replay "$old"
