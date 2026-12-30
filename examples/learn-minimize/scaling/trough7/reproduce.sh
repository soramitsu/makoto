#!/bin/bash
# Activate the Python environment from scaling/requirements.txt first.
set -eu
cd "$(dirname "$0")/.."
unset PYTHONPATH
work=$(mktemp -d)
printf 'Results in %s\n' "$work"

./paired.sh --previous horizon5 --current trough7-pilot \
    --workers 4 --scaled --functions 16 --dimensions 320 640 --instances $(seq 3001 3100) \
    --out "$work/pilot.csv"

./reconsider_paths.sh --study trough7 --previous horizon5 --out "$work/paths.csv"
./reconsider_trials.sh --study trough7 --previous horizon5 --out "$work" --workers 7 \
    replay640 scaled640 extension640 extension320 fresh independent holdout separate \
    extra640 extra320 other family fixed scaled live64 sphere64 short live256
./reconsider_trials.sh --study trough7 --previous horizon5 --out "$work" --workers 1 \
    serial64 serial128 serial256
sh target_time.sh --study trough7 --pairs 24 --previous horizon5 --current trough7 --out "$work/target.csv"
./overhead.sh --previous horizon5 --check-inputs
for layout in normal swap
do
    flag=""
    if [ "$layout" = swap ]; then flag="--reverse-layout"; fi
    for kind in overhead prior-overhead vary cold pressure overflow single retry-overhead \
                policy-overhead
    do
        extra=""
        count=2
        previous=horizon5
        case "$kind" in
            overhead) count=3 ;;
            prior-overhead) previous=range14; count=3 ;;
            vary) extra="--vary-dimensions" ;;
            cold) extra="--collide-dimensions" ;;
            pressure) extra="--evict-dimensions" ;;
            overflow) extra="--overflow-dimensions" ;;
            single) extra="--single-unit" ;;
            policy-overhead) previous=trough7-policy ;;
        esac
        for i in $(seq 1 "$count")
        do
            ./overhead.sh --previous "$previous" --current trough7 --short-batches $flag $extra \
                --out "$work/$kind-$layout-$i.csv"
        done
    done
done
./study.sh trough7 "$work" --replay horizon5
