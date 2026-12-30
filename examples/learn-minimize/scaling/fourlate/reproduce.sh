#!/bin/bash
# Run in a Python environment with ../requirements.txt installed.
set -eu
cd "$(dirname "$0")/.."
unset PYTHONPATH
work=$(mktemp -d)
printf 'Results in %s\n' "$work"

run_pair() {
    local name="$1"
    shift
    ./paired.sh --previous ninth --current fourlate --out "$work/$name.csv" "$@"
}

for pilot in early broad
do
    instances=(2457)
    if [ "$pilot" = broad ]; then
        instances=(23 204 468 1312 1379 1696 2383 2454 2459)
    fi
    ./paired.sh --previous ninth --current "fourlate-$pilot" --out "$work/$pilot.csv" \
        --workers 3 --scaled --dimensions 640 --functions 16 --instances "${instances[@]}"
done

# Include every match from the preceding 10,000-instance screen.
ids=$(./screen_corner.sh --selected ninth/screen.csv.gz)
run_pair follow --workers 3 --scaled --dimensions 640 --functions 16 --instances $ids
run_pair independent --workers 3 --scaled --dimensions 320 640 --functions 16 --instances $(seq 20001 20100)

./benchmark.sh --policy fourlate --workers 4 --out "$work/fixed.csv"
./benchmark.sh --policy fourlate --workers 5 --scaled --out "$work/scaled.csv"
./benchmark.sh --policy fourlate --workers 1 --instances 10 --out "$work/serial.csv"
run_pair main --workers 4 --repeats 4
run_pair multimodal --workers 4 --repeats 4 --dimensions 320 640 --functions $(seq 15 24) --instances 11 12 13 14 15
run_pair focus --workers 1 --repeats 16 --dimensions 320 640 --functions 16 --instances 11 12 13 14 15
run_pair family --workers 3 --scaled --dimensions 320 640 --functions 19 24 --instances $(seq 66 85)
run_pair weier-a --workers 10 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1 1250)
run_pair weier-b --workers 10 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1251 2500)
run_pair fresh --workers 4 --repeats 2 --scaled --dimensions 320 640 --functions 16 --instances $(seq 2501 2550)
run_pair extra --workers 3 --scaled --dimensions 320 640 --functions 16 --instances $(seq 2551 2600)
run_pair extension320 --workers 1 --dimensions 320 --budget 4096 --functions 16 --instances 1916 2000 2068
run_pair extension640 --workers 1 --dimensions 640 --budget 4096 --functions 16 --instances 2126
run_pair previous --workers 1 --dimensions 640 --budget 4096 --functions 16 --instances 2347
run_pair extension --workers 1 --dimensions 640 --budget 4096 --functions 16 --instances 2409 2454 2457 2459
run_pair other --workers 3 --scaled --dimensions 640 --functions $(seq 1 15) $(seq 17 24) --instances $(seq 2401 2410)
run_pair other-new --workers 3 --scaled --dimensions 640 --functions $(seq 1 15) $(seq 17 24) --instances $(seq 2501 2510)
run_pair replay640 --workers 1 --repeats 16 --dimensions 640 --functions 16 --instances 2409 2454 2457 2459
for suffix in "" "-repeat"
do
    sh target_time.sh --study fourlate --pairs 16 --previous ninth --current fourlate --out "$work/target$suffix.csv"
    run_pair "short$suffix" --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 2501 2550)
    run_pair "sphere$suffix" --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 1 --instances $(seq 2501 2550)
done
run_pair short-extra --workers 1 --repeats 24 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 2551 2600)
run_pair sphere-extra --workers 1 --repeats 24 --budget 128 --dimensions 320 640 --functions 1 --instances $(seq 2551 2600)
for layout in "" "-swap"
do
    flag=""
    if [ -n "$layout" ]; then
        flag=--reverse-layout
    fi
    for suffix in "" "-repeat" "-3" "-4" "-5" "-6"
    do
        ./overhead.sh --previous ninth --current fourlate --short-batches $flag --out "$work/overhead$layout$suffix.csv"
    done
    for suffix in "" "-repeat" "-3"
    do
        ./overhead.sh --previous ninth --current fourlate --short-batches $flag --vary-dimensions --out "$work/vary$layout$suffix.csv"
        ./overhead.sh --previous ninth --current fourlate --short-batches $flag --collide-dimensions --out "$work/cold$layout$suffix.csv"
        ./overhead.sh --previous ninth --current fourlate --short-batches $flag --evict-dimensions --out "$work/pressure$layout$suffix.csv"
    done
done

run_pair short-serial --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 2501 2600)

# Repeat the ten-size test and isolate the search and lookup changes.
for trial in 1 2 3
do
    for variant in current search table cache
    do
        policy=fourlate
        if [ "$variant" != current ]; then policy=fourlate-$variant; fi
        ./overhead.sh --previous ninth --current "$policy" --short-batches --evict-dimensions \
            --out "$work/stress-$variant-$trial.csv"
    done
done
./overhead.sh --previous ninth --check-inputs
./study.sh fourlate "$work" --replay ninth
