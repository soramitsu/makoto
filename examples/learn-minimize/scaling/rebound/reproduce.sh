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
    ./paired.sh --previous recall --current rebound --out "$work/$name.csv" "$@"
}

./paired.sh --previous recall --current rebound-broad --out "$work/pilot.csv" \
    --workers 2 --scaled --dimensions 640 --functions 16 --instances 87 230 242 943 975 1154 1707 1708 1781 1792
./benchmark.sh --policy rebound --workers 4 --out "$work/fixed.csv"
./benchmark.sh --policy rebound --workers 5 --scaled --out "$work/scaled.csv"
./benchmark.sh --policy rebound --workers 1 --instances 10 --out "$work/serial.csv"
run_pair main --workers 4 --repeats 4 --dimensions 320 640
run_pair smaller --workers 3 --repeats 4 --dimensions 20 40 80 160
tail -n +2 "$work/smaller.csv" >> "$work/main.csv"
run_pair family --workers 3 --scaled --dimensions 320 640 --functions 19 24 --instances $(seq 66 85)
run_pair weier-a --workers 7 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1 900)
run_pair weier-b --workers 7 --scaled --dimensions 320 640 --functions 16 --instances $(seq 901 1800)
run_pair fresh --workers 4 --repeats 2 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1801 1850)
run_pair extra --workers 3 --scaled --dimensions 320 640 --functions 16 --instances $(seq 1851 1900)
run_pair extended --workers 1 --dimensions 320 --budget 4096 --functions 16 --instances 1822 1845
run_pair replay640 --workers 1 --repeats 24 --dimensions 640 --functions 16 --instances 1707 1708 1781 1792
for suffix in "" "-repeat"
do
    sh target_time.sh --study rebound --previous recall --current rebound --out "$work/target$suffix.csv"
    run_pair "short$suffix" --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 1801 1850)
    run_pair "sphere$suffix" --workers 1 --repeats 12 --budget 128 --dimensions 320 640 --functions 1 --instances $(seq 1801 1850)
done
run_pair short-extra --workers 1 --repeats 24 --budget 128 --dimensions 320 640 --functions 16 --instances $(seq 1851 1900)
run_pair sphere-extra --workers 1 --repeats 24 --budget 128 --dimensions 320 640 --functions 1 --instances $(seq 1851 1900)
for suffix in "" "-repeat" "-3" "-4" "-5" "-6"
do
    ./overhead.sh --previous recall --current rebound --short-batches --out "$work/overhead$suffix.csv"
done

for suffix in "" "-repeat" "-3"
do
    ./overhead.sh --previous recall --current rebound --short-batches --vary-dimensions --out "$work/vary$suffix.csv"
done

./study.sh rebound "$work" --replay recall
