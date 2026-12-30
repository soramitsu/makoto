#!/bin/bash
# Run from a Python environment with ../requirements.txt installed.
set -eu
cd "$(dirname "$0")/.."
unset PYTHONPATH
work=$(mktemp -d)
printf 'Results in %s\n' "$work"

run_pair() {
    local name="$1"
    shift
    ./paired.sh --previous stalls --current plateau --out "$work/$name.csv" "$@"
}

./benchmark.sh --policy plateau --workers 4 --out "$work/fixed.csv"
./benchmark.sh --policy plateau --workers 4 --scaled --out "$work/scaled.csv"
./benchmark.sh --policy plateau --workers 1 --instances 10 --out "$work/serial.csv"
run_pair main --workers 4 --repeats 4
run_pair family --workers 3 --scaled --dimensions 320 640 --functions 19 24 --instances $(seq 66 85)
run_pair weier-a --workers 4 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1 650)
run_pair weier-b --workers 4 --scaled --dimensions 320 640 --functions 16 --instances $(seq 651 1300)
run_pair fresh --workers 3 --repeats 2 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1301 1350)
run_pair extra --workers 3 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1351 1400)
run_pair replay320 --workers 1 --repeats 24 --dimensions 320 --functions 16 --instances 1297
run_pair replay640 --workers 1 --repeats 24 --dimensions 640 --functions 16 --instances 1202 1203 1209
sh target_time.sh --study plateau --previous stalls --current plateau --out "$work/target.csv"
run_pair extension --workers 1 --budget 4096 --dimensions 320 --functions 16 --instances 1297
for suffix in "" "-repeat"
do
    run_pair "short$suffix" --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 1301 1350)
    run_pair "sphere$suffix" --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 1 --instances $(seq 1301 1350)
done
run_pair short-extra --workers 1 --repeats 24 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 1351 1400)
run_pair sphere-extra --workers 1 --repeats 24 --budget 128 --dimensions 320 640 --functions 1 --instances $(seq 1351 1400)
for suffix in "" "-repeat" "-3" "-4" "-5" "-6"
do
    ./overhead.sh --previous stalls --current plateau --short-batches --out "$work/overhead$suffix.csv"
done

# Repeat the two broader switches.
for d in 320 640
do
    ./paired.sh --previous stalls --current plateau-broad --out "$work/pilot$d.csv" \
        --workers 2 --scaled --dimensions "$d" --functions 16 --instances $(cat "plateau/pilot$d.txt")
done

./study.sh plateau "$work" --replay stalls
