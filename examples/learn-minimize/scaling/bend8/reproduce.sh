#!/bin/bash
# Activate the Python environment from scaling/requirements.txt first.
set -eu
cd "$(dirname "$0")/.."
unset PYTHONPATH
work=$(mktemp -d)
printf 'Results in %s\n' "$work"

./reconsider_paths.sh --study bend8 --previous trough7 --out "$work/paths.csv"
./reconsider_trials.sh --study bend8 --previous trough7 --out "$work" --workers 7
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
./study.sh bend8 "$work" --replay trough7
