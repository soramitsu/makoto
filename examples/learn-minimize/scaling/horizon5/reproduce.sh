#!/bin/bash
# Activate the Python environment from scaling/requirements.txt first.
set -eu
cd "$(dirname "$0")/.."
unset PYTHONPATH
work=$(mktemp -d)
printf 'Results in %s\n' "$work"

./reconsider_paths.sh --study horizon5 --previous range14 --out "$work/paths.csv"
./reconsider_trials.sh --study horizon5 --previous range14 --out "$work" --workers 7
sh target_time.sh --study horizon5 --pairs 24 --previous range14 --current horizon5 --out "$work/target.csv"
./paired.sh --previous reconsider --current horizon5 --workers 3 --budget 64 --repeats 24 --functions 16 \
    --dimensions 320 --instances $(seq 2901 3000) --out "$work/prior-live64.csv"
for kind in repeat64 prior-repeat64
do
    previous=range14
    if [ "$kind" = prior-repeat64 ]; then previous=reconsider; fi
    ./paired.sh --previous "$previous" --current horizon5 --workers 3 --budget 64 --repeats 24 --functions 16 \
        --dimensions 320 --instances $(seq 2801 2900) --out "$work/$kind.csv"
done
./overhead.sh --previous range14 --check-inputs
for layout in normal swap
do
    flag=""
    if [ "$layout" = swap ]; then flag="--reverse-layout"; fi
    for kind in overhead prior-overhead vary cold pressure overflow single retry-overhead \
                chains-overhead quarter-overhead uncapped-overhead
    do
        extra=""
        count=2
        previous=range14
        case "$kind" in
            overhead) count=3 ;;
            prior-overhead) previous=reconsider; count=3 ;;
            vary) extra="--vary-dimensions" ;;
            cold) extra="--collide-dimensions" ;;
            pressure) extra="--evict-dimensions" ;;
            overflow) extra="--overflow-dimensions" ;;
            single) extra="--single-unit" ;;
            chains-overhead|quarter-overhead|uncapped-overhead) previous="horizon5-${kind%-overhead}" ;;
        esac
        for i in $(seq 1 "$count")
        do
            ./overhead.sh --previous "$previous" --current horizon5 --short-batches $flag $extra \
                --out "$work/$kind-$layout-$i.csv"
        done
    done
done
./study.sh horizon5 "$work" --replay range14
