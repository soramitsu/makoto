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
    ./paired.sh --previous sweep --current twins --out "$work/$name.csv" "$@"
}

for pilot in early broad
do
    ./paired.sh --previous sweep --current "twins-$pilot" --out "$work/$pilot.csv" \
        --workers 2 --scaled --dimensions 640 --functions 16 --instances 2059 2089 2271 2277
done
./benchmark.sh --policy twins --workers 4 --out "$work/fixed.csv"
./benchmark.sh --policy twins --workers 5 --scaled --out "$work/scaled.csv"
./benchmark.sh --policy twins --workers 1 --instances 10 --out "$work/serial.csv"
run_pair main --workers 4 --repeats 4
run_pair family --workers 3 --scaled --dimensions 320 640 --functions 19 24 --instances $(seq 66 85)
run_pair weier-a --workers 10 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1 1150)
run_pair weier-b --workers 10 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1151 2300)
run_pair fresh --workers 4 --repeats 2 --scaled --dimensions 320 640 --functions 16 --instances $(seq 2301 2350)
run_pair extra --workers 3 --scaled --dimensions 320 640 --functions 16 --instances $(seq 2351 2400)
run_pair extension320 --workers 1 --dimensions 320 --budget 4096 --functions 16 --instances 1916 2000 2068
run_pair extension640 --workers 1 --dimensions 640 --budget 4096 --functions 16 --instances 2126
run_pair pending640 --workers 1 --dimensions 640 --budget 4096 --functions 16 --instances 2347
run_pair other --workers 3 --scaled --dimensions 640 --functions $(seq 1 15) $(seq 17 24) --instances $(seq 2301 2310)
run_pair replay640 --workers 1 --repeats 24 --dimensions 640 --functions 16 --instances 2271 2277
for suffix in "" "-repeat"
do
    sh target_time.sh --study twins --previous sweep --current twins --out "$work/target$suffix.csv"
    run_pair "short$suffix" --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 2301 2350)
    run_pair "sphere$suffix" --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 1 --instances $(seq 2301 2350)
done
run_pair short-extra --workers 1 --repeats 24 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 2351 2400)
run_pair sphere-extra --workers 1 --repeats 24 --budget 128 --dimensions 320 640 --functions 1 --instances $(seq 2351 2400)
for suffix in "" "-repeat" "-3" "-4" "-5" "-6"
do
    ./overhead.sh --previous sweep --current twins --short-batches --out "$work/overhead$suffix.csv"
done

for suffix in "" "-repeat" "-3"
do
    ./overhead.sh --previous sweep --current twins --short-batches --vary-dimensions --out "$work/vary$suffix.csv"
    ./overhead.sh --previous sweep --current twins --short-batches --collide-dimensions --out "$work/cold$suffix.csv"
done

run_pair short-serial --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 2301 2400)
./overhead.sh --previous sweep --check-inputs
./study.sh twins "$work" --replay sweep
