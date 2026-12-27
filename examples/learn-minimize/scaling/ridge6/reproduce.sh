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
prior="$work/horizon5"
mkdir -p "$src/minimize" "$runner/plateau"
cp ../../../crates/makoto-learn/src/minimize.rs "$src/"
cp ../../../crates/makoto-learn/src/minimize/block.rs "$src/minimize/"
patch -d "$src" -F0 -p1 < regions/previous.patch
cp -R "$src" "$old"
patch -d "$old" -F0 -p1 < ridge6/previous.patch
cp -R "$old" "$prior"
patch -d "$prior" -F0 -p1 < bend8/previous.patch
patch -d "$prior" -F0 -p1 < trough7/previous.patch
cp -R "$src" "$work/policy"
patch -d "$work/policy" -F0 -p1 < ridge6/policy.patch
# Keep the axis initialization change, without the fitted-step change.
axes="$work/axes/crates/makoto-learn/src"
mkdir -p "$axes" "$work/axes/examples/learn-minimize/scaling"
cp -R "$src/" "$axes/"
patch -d "$axes" -F0 -p1 < ridge6/axes.patch
cp *.rs "$work/axes/examples/learn-minimize/scaling/"
./stage-results.sh "$work/axes/examples/learn-minimize/scaling/"
cp *.rs "$runner/"
./stage-results.sh "$runner/"
cp -R crossing reconsider range14 horizon5 trough7 bend8 "$runner/"
cd "$runner"
./reconsider_paths.sh --study ridge6 --previous "$old" --out "$work/paths.csv"
./reconsider_trials.sh --study ridge6 --previous "$old" --out "$work" --workers 7
sh target_time.sh --study ridge6 --pairs 24 --previous "$old" --out "$work/target.csv"
for budget in 640 768 896
do
    sh target_time.sh --study ridge6 --pairs 12 --previous "$old" --budget "$budget" --out "$work/target$budget.csv"
done
./overhead.sh --previous "$old" --check-inputs
./bend8_isolate.sh --prior "$prior" --previous "$old" --out "$work/isolated.csv"
./ridge6_layout.sh --prior "$prior" --previous "$old" --out "$work"
for layout in normal swap
do
    flag=""
    if [ "$layout" = swap ]; then flag="--reverse-layout"; fi
    for kind in overhead prior-overhead vary cold pressure overflow single retry-overhead policy-overhead axes-overhead
    do
        extra=""
        count=2
        source=$old
        program=./overhead.sh
        case "$kind" in
            overhead) count=3 ;;
            prior-overhead) source=$prior; count=3 ;;
            vary) extra="--vary-dimensions" ;;
            cold) extra="--collide-dimensions" ;;
            pressure) extra="--evict-dimensions" ;;
            overflow) extra="--overflow-dimensions" ;;
            single) extra="--single-unit" ;;
            axes-overhead) count=3; program="$work/axes/examples/learn-minimize/scaling/overhead.sh" ;;
            policy-overhead) source="$work/policy" ;;
        esac
        for i in $(seq 1 "$count")
        do
            "$program" --previous "$source" --short-batches $flag $extra \
                --out "$work/$kind-$layout-$i.csv"
        done
    done
done
./study.sh ridge6 "$work" --replay "$old"
