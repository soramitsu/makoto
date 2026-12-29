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
prior="$work/crossing"
mkdir -p "$src/minimize" "$runner/plateau"
cp ../../../crates/makoto-learn/src/minimize.rs "$src/"
cp ../../../crates/makoto-learn/src/minimize/block.rs "$src/minimize/"
patch -d "$src" -F0 -p1 < regions/previous.patch
patch -d "$src" -F0 -p1 < ridge6/previous.patch
patch -d "$src" -F0 -p1 < bend8/previous.patch
patch -d "$src" -F0 -p1 < trough7/previous.patch
patch -d "$src" -F0 -p1 < horizon5/previous.patch
cp -R "$src" "$old"
patch -d "$old" -F0 -p1 < range14/previous.patch
cp -R "$old" "$prior"
patch -d "$prior" -F0 -p1 < reconsider/previous.patch
# Keep the new search decisions while reverting either or both speed changes.
for variant in copy no-groups policy-only
do
    cp -R "$src" "$work/$variant"
    if [ "$variant" != no-groups ]; then
        patch -d "$work/$variant" -F0 -p1 < range14/copy.patch
    fi
    if [ "$variant" != copy ]; then
        patch -d "$work/$variant" -F0 -p1 < range14/no-groups.patch
    fi
done
cp *.rs "$runner/"
./stage-results.sh "$runner/"
cp -R crossing reconsider "$runner/"
cd "$runner"
./reconsider_paths.sh --study range14 --previous "$old" --out "$work/paths.csv"
./reconsider_trials.sh --study range14 --previous "$old" --out "$work" --workers 7
sh target_time.sh --study range14 --pairs 16 --previous "$old" --out "$work/target.csv"
./paired.sh --previous "$old" --workers 3 --budget 128 --repeats 12 --functions 16 \
    --dimensions 320 640 --instances $(seq 2801 2850) --out "$work/short-repeat.csv"
./paired.sh --previous "$prior" --workers 3 --budget 256 --repeats 24 --functions 16 \
    --dimensions 640 --instances $(seq 2801 2850) --out "$work/prior-live256.csv"
for label in repeat256 prior-repeat256
do
    source=$old
    if [ "$label" = prior-repeat256 ]; then source=$prior; fi
    ./paired.sh --previous "$source" --workers 4 --budget 256 --repeats 24 --functions 16 \
        --dimensions 640 --instances $(seq 2701 2750) --out "$work/$label.csv"
done
./overhead.sh --previous "$old" --check-inputs
for layout in normal swap
do
    flag=""
    if [ "$layout" = swap ]; then flag="--reverse-layout"; fi
    for kind in overhead prior-overhead vary cold pressure overflow codegen-overhead retry-overhead \
                copy-overhead no-groups-overhead policy-only-overhead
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
            codegen-overhead) extra="--single-unit" ;;
            copy-overhead|no-groups-overhead|policy-only-overhead) source="$work/${kind%-overhead}" ;;
        esac
        for i in $(seq 1 "$count")
        do
            ./overhead.sh --previous "$source" --short-batches $flag $extra \
                --out "$work/$kind-$layout-$i.csv"
        done
    done
done
./study.sh range14 "$work" --replay "$old"
