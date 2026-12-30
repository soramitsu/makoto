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
mkdir -p "$src/minimize" "$runner"
cp ../../../crates/makoto-learn/src/minimize.rs "$src/"
cp ../../../crates/makoto-learn/src/minimize/block.rs "$src/minimize/"
patch -d "$src" -F0 -p1 < regions/previous.patch
cp -R "$src" "$old"
patch -d "$old" -F0 -p1 < ridge6/previous.patch
cp *.rs "$runner/"
./stage-results.sh "$runner/"
cp -R crossing reconsider range14 horizon5 trough7 bend8 "$runner/"
cd "$runner"
./reconsider_paths.sh --study ridge6 --previous bend8 --out "$work/paths.csv"
./reconsider_trials.sh --study ridge6 --previous "$old" --out "$work" --workers 7
sh target_time.sh --study ridge6 --pairs 24 --previous bend8 --current ridge6 --out "$work/target.csv"
for budget in 640 768 896
do
    sh target_time.sh --study ridge6 --pairs 12 --previous bend8 --current ridge6 --budget "$budget" --out "$work/target$budget.csv"
done
./overhead.sh --previous bend8 --check-inputs
./bend8_isolate.sh --prior horizon5 --previous bend8 --out "$work/isolated.csv"
./ridge6_layout.sh --prior horizon5 --previous bend8 --out "$work"
for layout in normal swap
do
    flag=""
    if [ "$layout" = swap ]; then flag="--reverse-layout"; fi
    for kind in overhead prior-overhead vary cold pressure overflow single retry-overhead policy-overhead axes-overhead
    do
        extra=""
        count=2
        previous=bend8
        current=ridge6
        case "$kind" in
            overhead) count=3 ;;
            prior-overhead) previous=horizon5; count=3 ;;
            vary) extra="--vary-dimensions" ;;
            cold) extra="--collide-dimensions" ;;
            pressure) extra="--evict-dimensions" ;;
            overflow) extra="--overflow-dimensions" ;;
            single) extra="--single-unit" ;;
            axes-overhead) count=3; current=ridge6-axes ;;
            policy-overhead) previous=ridge6-policy ;;
        esac
        for i in $(seq 1 "$count")
        do
            ./overhead.sh --previous "$previous" --current "$current" --short-batches $flag $extra \
                --out "$work/$kind-$layout-$i.csv"
        done
    done
done
./study.sh ridge6 "$work" --replay "$old"
