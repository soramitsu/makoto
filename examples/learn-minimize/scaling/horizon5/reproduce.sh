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
prior="$work/reconsider"
mkdir -p "$src/minimize" "$runner/plateau"
cp ../../../crates/makoto-learn/src/minimize.rs "$src/"
cp ../../../crates/makoto-learn/src/minimize/block.rs "$src/minimize/"
patch -d "$src" -F0 -p1 < regions/previous.patch
patch -d "$src" -F0 -p1 < ridge6/previous.patch
patch -d "$src" -F0 -p1 < bend8/previous.patch
patch -d "$src" -F0 -p1 < trough7/previous.patch
cp -R "$src" "$old"
patch -d "$old" -F0 -p1 < horizon5/previous.patch
cp -R "$old" "$prior"
patch -d "$prior" -F0 -p1 < range14/previous.patch
# Keep the search rules fixed for the duplicate table comparisons.
cp -R "$src" "$work/chains"
cp "$old/minimize.rs" "$work/chains/"
for variant in quarter uncapped
do
    cp -R "$src" "$work/$variant"
    patch -d "$work/$variant" -F0 -p1 < "horizon5/$variant.patch"
done
cp *.py *.rs "$runner/"
cp -R crossing reconsider range14 "$runner/"
cp plateau/target.rs "$runner/plateau/"
cd "$runner"
python reconsider_paths.py --study horizon5 --previous "$old" --out "$work/paths.csv"
python reconsider_trials.py --study horizon5 --previous "$old" --out "$work" --workers 7
python target_time.py --study horizon5 --pairs 24 --previous "$old" --out "$work/target.csv"
python paired.py --previous "$prior" --workers 3 --budget 64 --repeats 24 --functions 16 \
    --dimensions 320 --instances $(seq 2901 3000) --out "$work/prior-live64.csv"
for kind in repeat64 prior-repeat64
do
    source=$old
    if [ "$kind" = prior-repeat64 ]; then source=$prior; fi
    python paired.py --previous "$source" --workers 3 --budget 64 --repeats 24 --functions 16 \
        --dimensions 320 --instances $(seq 2801 2900) --out "$work/$kind.csv"
done
python overhead.py --previous "$old" --check-inputs
for layout in normal swap
do
    flag=""
    if [ "$layout" = swap ]; then flag="--reverse-layout"; fi
    for kind in overhead prior-overhead vary cold pressure overflow single retry-overhead \
                chains-overhead quarter-overhead uncapped-overhead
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
            chains-overhead|quarter-overhead|uncapped-overhead) source="$work/${kind%-overhead}" ;;
        esac
        for i in $(seq 1 "$count")
        do
            python overhead.py --previous "$source" --short-batches $flag $extra \
                --out "$work/$kind-$layout-$i.csv"
        done
    done
done
python horizon5.py "$work" --replay "$old"
