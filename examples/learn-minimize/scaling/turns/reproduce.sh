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
    ./paired.sh --previous plateau --current turns --out "$work/$name.csv" "$@"
}

./paired.sh --previous plateau --current turns-broad --out "$work/pilot.csv" \
    --workers 2 --scaled --dimensions 640 --functions 16 --instances $(cat turns/pilot.txt)
./paired.sh --previous plateau --current turns-first --out "$work/first.csv" \
    --workers 1 --scaled --dimensions 640 --functions 16 --instances 1446 1493
./paired.sh --previous plateau --current turns-delayed --out "$work/delayed.csv" \
    --workers 1 --scaled --dimensions 640 --functions 16 --instances 1535
./benchmark.sh --policy turns --workers 4 --out "$work/fixed.csv"
./benchmark.sh --policy turns --workers 5 --scaled --out "$work/scaled.csv"
./benchmark.sh --policy turns --workers 1 --instances 10 --out "$work/serial.csv"
run_pair main --workers 4 --repeats 4
run_pair family --workers 3 --scaled --dimensions 320 640 --functions 19 24 --instances $(seq 66 85)
run_pair weier-a --workers 7 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1 700)
run_pair weier-b --workers 7 --scaled --dimensions 320 640 --functions 16 --instances $(seq 701 1400)
run_pair review --workers 4 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1401 1600)
run_pair fresh --workers 4 --repeats 2 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1601 1650)
run_pair extra --workers 3 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1651 1700)
run_pair replay640 --workers 1 --repeats 24 --dimensions 640 --functions 16 --instances 1312 1370 1372 1379 1398
for suffix in "" "-repeat"
do
    sh target_time.sh --study turns --previous plateau --current turns --out "$work/target$suffix.csv"
    run_pair "short$suffix" --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 1601 1650)
    run_pair "sphere$suffix" --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 1 --instances $(seq 1601 1650)
done
run_pair short-extra --workers 1 --repeats 24 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 1651 1700)
run_pair sphere-extra --workers 1 --repeats 24 --budget 128 --dimensions 320 640 --functions 1 --instances $(seq 1651 1700)
for suffix in "" "-repeat" "-3" "-4" "-5" "-6"
do
    ./overhead.sh --previous plateau --current turns --short-batches --out "$work/overhead$suffix.csv"
done

./study.sh turns "$work" --replay plateau
