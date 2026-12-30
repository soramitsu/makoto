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
patch -d "$src" -F0 -p1 < ridge6/previous.patch
cp -R "$src" "$old"
patch -d "$old" -F0 -p1 < bend8/previous.patch
cp *.rs "$runner/"
./stage-results.sh "$runner/"
cp -R crossing reconsider range14 horizon5 trough7 "$runner/"
cd "$runner"
./reconsider_paths.sh --study bend8 --previous trough7 --out "$work/paths.csv"
./reconsider_trials.sh --study bend8 --previous "$old" --out "$work" --workers 7
sh target_time.sh --study bend8 --pairs 24 --previous trough7 --current bend8 --out "$work/target.csv"
./overhead.sh --previous trough7 --check-inputs
./bend8_isolate.sh --prior horizon5 --previous trough7 --out "$work/isolated.csv"
for layout in normal swap
do
    flag=""
    if [ "$layout" = swap ]; then flag="--reverse-layout"; fi
    for kind in overhead prior-overhead vary cold pressure overflow single retry-overhead \
                policy-overhead move-overhead eight-overhead four-overhead four-single
    do
        extra=""
        count=2
        previous=trough7
        current=bend8
        case "$kind" in
            overhead) count=3 ;;
            prior-overhead) previous=horizon5; count=3 ;;
            vary) extra="--vary-dimensions" ;;
            cold) extra="--collide-dimensions" ;;
            pressure) extra="--evict-dimensions" ;;
            overflow) extra="--overflow-dimensions" ;;
            single) extra="--single-unit" ;;
            eight-overhead) current=bend8-eight; count=3 ;;
            four-overhead) current=bend8-four; count=3 ;;
            four-single) current=bend8-four; extra="--single-unit" ;;
            move-overhead) current=bend8-move ;;
            policy-overhead) previous=bend8-policy ;;
        esac
        for i in $(seq 1 "$count")
        do
            ./overhead.sh --previous "$previous" --current "$current" --short-batches $flag $extra \
                --out "$work/$kind-$layout-$i.csv"
        done
    done
done
./study.sh bend8 "$work" --replay "$old"
