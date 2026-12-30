#!/bin/bash
# Run with the Python environment from scaling/requirements.txt active.
set -eu
cd "$(dirname "$0")/.."
unset PYTHONPATH
work=$(mktemp -d)
printf 'Results in %s\n' "$work"

./paired.sh --previous crossing --current reconsider-broad --budget 4096 --dimensions 640 --functions 16 \
    --instances 20088 --out "$work/broad.csv"

./reconsider_paths.sh --study reconsider --previous crossing --out "$work/paths.csv"
./reconsider_trials.sh --study reconsider --previous crossing --out "$work" --workers 10
./paired.sh --previous crossing --current reconsider --workers 4 --budget 256 --repeats 12 --functions 16 \
    --dimensions 640 --instances $(seq 2701 2750) --out "$work/live256.csv"
for name in target target-repeat
do
    sh target_time.sh --study reconsider --pairs 12 --previous crossing --current reconsider --out "$work/$name.csv"
done
for i in 2622 2631
do
    sh target_time.sh --study reconsider --instance "$i" --pairs 24 --previous crossing --current reconsider \
        --out "$work/focus$i.csv"
done
./overhead.sh --previous crossing --check-inputs
for layout in normal swap
do
    flag=""
    if [ "$layout" = swap ]; then flag="--reverse-layout"; fi
    ./overhead.sh --previous crossing --current reconsider-flat --short-batches $flag --overflow-dimensions \
        --out "$work/flat-$layout.csv"
    ./overhead.sh --previous crossing --current reconsider --short-batches $flag --overflow-dimensions \
        --out "$work/serial-$layout.csv"
    ./overhead.sh --previous crossing --current reconsider --short-batches $flag --out "$work/fixed-$layout.csv"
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
            ./overhead.sh --previous crossing --current reconsider --short-batches $flag $sizes \
                --out "$work/$kind-$layout-$i.csv"
        done
    done
done
./study.sh reconsider "$work" --replay crossing
