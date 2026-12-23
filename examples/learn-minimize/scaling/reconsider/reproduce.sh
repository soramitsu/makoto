#!/bin/bash
# Run with the Python environment from scaling/requirements.txt active.
set -eu
cd "$(dirname "$0")/.."
unset PYTHONPATH
work=$(mktemp -d)
printf 'Frozen sources and results in %s\n' "$work"
src="$work/current/crates/makoto-learn/src"
runner="$work/current/examples/learn-minimize/scaling"
old="$work/previous"
mkdir -p "$src/minimize" "$runner/plateau" "$runner/reconsider"
cp ../../../crates/makoto-learn/src/minimize.rs "$src/"
cp ../../../crates/makoto-learn/src/minimize/block.rs "$src/minimize/"
patch -d "$src" -F0 -p1 < regions/previous.patch
patch -d "$src" -F0 -p1 < ridge6/previous.patch
patch -d "$src" -F0 -p1 < bend8/previous.patch
patch -d "$src" -F0 -p1 < trough7/previous.patch
patch -d "$src" -F0 -p1 < horizon5/previous.patch
patch -d "$src" -F0 -p1 < range14/previous.patch
cp -R "$src" "$old"
patch -d "$old" -F0 -p1 < reconsider/previous.patch
cp *.py *.rs "$runner/"
cp -R crossing "$runner/"
cp plateau/target.rs "$runner/plateau/"
cp reconsider/*.patch reconsider/path.rs "$runner/reconsider/"
cp -R "$work/current" "$work/flat"
patch -d "$work/flat/crates/makoto-learn/src" -F0 -p1 < reconsider/flat.patch
cp -R "$work/current" "$work/broad"
patch -d "$work/broad/crates/makoto-learn/src" -F0 -p1 < reconsider/broad.patch
(cd "$work/broad/examples/learn-minimize/scaling" &&
    python paired.py --previous "$old" --budget 4096 --dimensions 640 --functions 16 \
        --instances 20088 --out "$work/broad.csv")

cd "$runner"
python reconsider_paths.py --previous "$old" --out "$work/paths.csv"
python reconsider_trials.py --previous "$old" --out "$work" --workers 10
python paired.py --previous "$old" --workers 4 --budget 256 --repeats 12 --functions 16 \
    --dimensions 640 --instances $(seq 2701 2750) --out "$work/live256.csv"
for name in target target-repeat
do
    python target_time.py --study reconsider --pairs 12 --previous "$old" --out "$work/$name.csv"
done
for i in 2622 2631
do
    python target_time.py --study reconsider --instance "$i" --pairs 24 --previous "$old" \
        --out "$work/focus$i.csv"
done
python overhead.py --previous "$old" --check-inputs
for layout in normal swap
do
    flag=""
    if [ "$layout" = swap ]; then flag="--reverse-layout"; fi
    (cd "$work/flat/examples/learn-minimize/scaling" &&
        python overhead.py --previous "$old" --short-batches $flag --overflow-dimensions \
            --out "$work/flat-$layout.csv")
    python overhead.py --previous "$old" --short-batches $flag --overflow-dimensions \
        --out "$work/serial-$layout.csv"
    python overhead.py --previous "$old" --short-batches $flag --out "$work/fixed-$layout.csv"
    for i in 1 2
    do
        for kind in overhead vary cold pressure overflow
        do
            sizes=""
            case "$kind" in
                vary) sizes="--vary-dimensions" ;;
                cold) sizes="--collide-dimensions" ;;
                pressure) sizes="--evict-dimensions" ;;
                overflow) sizes="--overflow-dimensions" ;;
            esac
            python overhead.py --previous "$old" --short-batches $flag $sizes \
                --out "$work/$kind-$layout-$i.csv"
        done
    done
done
python reconsider.py "$work" --replay "$old"
