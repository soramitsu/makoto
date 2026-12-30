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
    ./paired.sh --previous turns --current recall --out "$work/$name.csv" "$@"
}

./paired.sh --previous turns --current recall-broad --out "$work/pilot.csv" \
    --workers 3 --scaled --dimensions 640 --functions 16 --instances $(cat recall/pilot.txt)
./benchmark.sh --policy recall --workers 4 --out "$work/fixed.csv"
./benchmark.sh --policy recall --workers 5 --scaled --out "$work/scaled.csv"
./benchmark.sh --policy recall --workers 1 --instances 10 --out "$work/serial.csv"
run_pair main --workers 4 --repeats 4
run_pair family --workers 3 --scaled --dimensions 320 640 --functions 19 24 --instances $(seq 66 85)
run_pair weier-a --workers 7 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1 850)
run_pair weier-b --workers 7 --scaled --dimensions 320 640 --functions 16 --instances $(seq 851 1700)
run_pair fresh --workers 4 --repeats 2 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1701 1750)
run_pair extra --workers 3 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1751 1800)
run_pair replay640 --workers 1 --repeats 24 --dimensions 640 --functions 16 --instances 1425 1505 1631 1633 1669 1682 1695 1696
for suffix in "" "-repeat"
do
    sh target_time.sh --study recall --previous turns --current recall --out "$work/target$suffix.csv"
    run_pair "short$suffix" --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 1701 1750)
    run_pair "sphere$suffix" --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 1 --instances $(seq 1701 1750)
done
run_pair short-extra --workers 1 --repeats 24 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 1751 1800)
run_pair sphere-extra --workers 1 --repeats 24 --budget 128 --dimensions 320 640 --functions 1 --instances $(seq 1751 1800)
for suffix in "" "-repeat" "-3" "-4" "-5" "-6"
do
    ./overhead.sh --previous turns --current recall --short-batches --out "$work/overhead$suffix.csv"
done

./study.sh recall "$work" --replay turns
