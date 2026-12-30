#!/bin/bash
# Activate the Python environment from scaling/requirements.txt first.
set -eu
cd "$(dirname "$0")/.."
unset PYTHONPATH
work=$(mktemp -d)
printf 'Results in %s\n' "$work"

./reconsider_paths.sh --study range14 --previous reconsider --out "$work/paths.csv"
./reconsider_trials.sh --study range14 --previous reconsider --out "$work" --workers 7
sh target_time.sh --study range14 --pairs 16 --previous reconsider --current range14 --out "$work/target.csv"
./paired.sh --previous reconsider --current range14 --workers 3 --budget 128 --repeats 12 --functions 16 \
    --dimensions 320 640 --instances $(seq 2801 2850) --out "$work/short-repeat.csv"
./paired.sh --previous crossing --current range14 --workers 3 --budget 256 --repeats 24 --functions 16 \
    --dimensions 640 --instances $(seq 2801 2850) --out "$work/prior-live256.csv"
for label in repeat256 prior-repeat256
do
    previous=reconsider
    if [ "$label" = prior-repeat256 ]; then previous=crossing; fi
    ./paired.sh --previous "$previous" --current range14 --workers 4 --budget 256 --repeats 24 --functions 16 \
        --dimensions 640 --instances $(seq 2701 2750) --out "$work/$label.csv"
done
./overhead.sh --previous reconsider --check-inputs
for layout in normal swap
do
    flag=""
    if [ "$layout" = swap ]; then flag="--reverse-layout"; fi
    for kind in overhead prior-overhead vary cold pressure overflow codegen-overhead retry-overhead \
                copy-overhead no-groups-overhead policy-only-overhead
    do
        extra=""
        count=2
        previous=reconsider
        case "$kind" in
            overhead) count=3 ;;
            prior-overhead) previous=crossing; count=3 ;;
            vary) extra="--vary-dimensions" ;;
            cold) extra="--collide-dimensions" ;;
            pressure) extra="--evict-dimensions" ;;
            overflow) extra="--overflow-dimensions" ;;
            codegen-overhead) extra="--single-unit" ;;
            copy-overhead|no-groups-overhead|policy-only-overhead) previous="range14-${kind%-overhead}" ;;
        esac
        for i in $(seq 1 "$count")
        do
            ./overhead.sh --previous "$previous" --current range14 --short-batches $flag $extra \
                --out "$work/$kind-$layout-$i.csv"
        done
    done
done
./study.sh range14 "$work" --replay reconsider
